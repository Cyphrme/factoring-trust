#!/usr/bin/env python3
r"""moves.py — the evidence that a node's moves changed only names (M), and
that every statement it changed is re-derived from its successor (S).

    python3 Checks/moves.py --start REV --tip REV
    python3 Checks/moves.py --start REV --tip worktree

THE DUMP

A Lean metaprogram (`DUMP` below) imports every library the lakefile at a
revision declares and writes one line per project declaration: its name, its
kind, the declaration it was generated from (a constructor's inductive, a
recursor's or projection's type, or the type or constructor a generated
name such as `casesOn` or `injEq` sits beneath; empty otherwise), its
statement, and
its statement pretty-printed with `pp.fullNames`. The statement is compared
as a term, not as text: constants by full name, bound variables by index,
universe parameters by position, binder names dropped, so renaming a bound
variable or a universe, or a re-wrapped line, is no change, and a changed
binder kind is one. The pretty-printed form is
only shown when a statement differs.

Left out are the names Lean generates for itself and may generate
differently after an unrelated edit: any name with a component that is
internal (`_private` aside, see below), numeric, `match_n`, `proof_n`,
`eq_n` or `omega_n`, and every reserved name Lean realizes on demand
(`eq_def`, `eq_unfold`, functional induction). A private declaration is
dumped under its user name, kind `private <kind>`.

The tip is dumped from the working tree when `--tip worktree` is given, or
when the tip is `HEAD` and no tracked file and no `.lean` file differs from
it; any other revision is exported with `git archive` into
`.lake/moves/`, built there, dumped, and the dump cached by commit and by
this script's text.

THE MAP

The node's rows are the rows of `docs/paper/tools/lean-renames.tsv` at the
tip that are not in it at the start (`apply_renames.py` documents the
format). Only its `rename` rows rename: a name is mapped through them to a
fixed point, the longest `old` winning, and a row moves the names beneath
its `old` too.

M FAILS when, for a declaration at the start:

  - it is not the `old` of a `generalized` or `replaced` row, nor generated
    from one, and its renamed name is missing at the tip, or has another
    kind, or a statement that differs from its own with the renames
    applied; or
  - two start declarations land on one tip name.

A `replaced` row's `old` must be gone at the tip and its `new` present; a
`generalized` row's `new` must be present and, when the names differ, its
`old` gone. Every row's `old` must name something at the start. Tip
declarations no start declaration lands on are additions, listed in the
report.

S FAILS when a `generalized` or `replaced` row's `old` was a theorem and the
tip has no theorem `Checks.Strength.<old>` whose statement is `old`'s
statement at the start, with the renames applied, and whose proof names the
row's `new` (`Checks/Strength.lean`).

Exit 0 when both hold, 1 when either fails, 2 when a revision cannot be
built or dumped or the map cannot be read.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MAP_PATH = "docs/paper/tools/lean-renames.tsv"
sys.path.insert(0, str(ROOT / "docs/paper/tools"))
sys.dont_write_bytecode = True  # leave no __pycache__ in the paper's tools
import apply_renames  # noqa: E402  (the map's one reader)

LEAN_LIB_RE = re.compile(r"\[\[lean_lib\]\][^\[]*?name\s*=\s*\"([^\"]+)\"", re.DOTALL)
CONST_RE = re.compile(r"⟪([^⟫]*)⟫")

DUMP = r"""
open Lean Elab Command Meta

def mvName (n : Name) : String := (privateToUserName n).toString

def mvBinder : BinderInfo → String
  | .default => "" | .implicit => "{}" | .strictImplicit => "⦃⦄" | .instImplicit => "[]"

partial def mvTerm : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar id => s!"(fvar {id.name})"
  | .mvar id => s!"(mvar {id.name})"
  | .sort l => s!"(sort {l})"
  | .const n ls => s!"⟪{mvName n}⟫{ls.map toString}"
  | .app f a => s!"({mvTerm f} {mvTerm a})"
  | .lam _ t b bi => s!"(λ{mvBinder bi} {mvTerm t} {mvTerm b})"
  | .forallE _ t b bi => s!"(Π{mvBinder bi} {mvTerm t} {mvTerm b})"
  | .letE _ t v b _ => s!"(let {mvTerm t} {mvTerm v} {mvTerm b})"
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => (repr s).pretty
  | .mdata _ x => mvTerm x
  | .proj s i x => s!"(proj ⟪{mvName s}⟫ {i} {mvTerm x})"

def mvKind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Whether any prefix of the name is one Lean generates for itself. -/
def mvGenerated : Name → Bool
  | .anonymous => false
  | .num .. => true
  | n@(.str p _) => n.isInternalDetail || mvGenerated p

/-- The names Lean and `deriving` generate beneath an inductive type or a
    constructor. -/
def mvGeneratedSuffixes : List String :=
  ["casesOn", "recOn", "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "ofNat",
   "ofNat_ctorIdx", "ctorElim", "ctorElimType", "elim", "below", "below_1", "brecOn", "brecOn_1",
   "binductionOn", "ibelow", "inj", "injEq", "sizeOf_spec", "decEq", "decEqList"]

def mvParent (env : Environment) (n : Name) : ConstantInfo → String
  | .ctorInfo c => mvName c.induct
  | .recInfo _ => mvName n.getPrefix
  | _ =>
    if let some info := env.getProjectionFnInfo? n then mvName info.ctorName.getPrefix
    else match n with
      | .str p s =>
        let generatedBeneath := match env.find? p with
          | some (.inductInfo _) | some (.ctorInfo _) => mvGeneratedSuffixes.contains s
          | _ => false
        if generatedBeneath then mvName p else ""
      | _ => ""

def mvClean (s : String) : String := (s.replace "\t" " ").replace "\n" " "

run_cmd do
  let env ← getEnv
  let roots : List Name := ROOTS
  let some out ← IO.getEnv "MOVES_DUMP" | throwError "MOVES_DUMP is not set"
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless roots.contains env.header.moduleNames[idx]!.getRoot do continue
    let user := privateToUserName n
    if mvGenerated user || isReservedName env n then continue
    let kind := (if isPrivateName n then "private " else "") ++ mvKind ci
    let pp ← liftTermElabM <| withOptions (fun o => o.setBool `pp.fullNames true) do
      try pure ((← ppExpr ci.type).pretty 1000000) catch _ => pure "<no pretty form>"
    let value := if (`Checks.Strength).isPrefixOf user then
        " ".intercalate (((ci.value?.map (·.getUsedConstants)).getD #[]).toList.map mvName)
      else ""
    -- Universe parameters, like bound variables, are compared by position.
    let us := (List.range ci.levelParams.length).map fun i => Level.param (.mkSimple s!"ᵘ{i}")
    let type := ci.type.instantiateLevelParams ci.levelParams us
    lines := lines.push ("\t".intercalate
      [mvName n, kind, mvParent env n ci, mvTerm type, mvClean pp, value])
  IO.FS.writeFile out ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
"""


class ToolError(Exception):
    """A revision could not be built or dumped."""


@dataclass
class Decl:
    kind: str
    parent: str
    term: str
    pp: str
    uses: set[str]


def run(cmd: list[str], cwd: Path, env: dict | None = None) -> str:
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, env=env)
    if p.returncode != 0:
        tail = "\n".join((p.stdout + p.stderr).strip().split("\n")[-25:])
        raise ToolError(f"{' '.join(cmd[:4])} … in {cwd} exited {p.returncode}:\n{tail}")
    return p.stdout


def git(*args: str) -> str:
    return run(["git", *args], ROOT)


def lake(args: str, cwd: Path, env: dict | None = None) -> None:
    if shutil.which("lake"):
        run(["lake", *args.split()], cwd, env)
    else:
        run(["nix-shell", str(ROOT / "lean.nix"), "--run", f"lake {args}"], cwd, env)


def libraries(src: Path) -> list[str]:
    libs = LEAN_LIB_RE.findall((src / "lakefile.toml").read_text(encoding="utf-8"))
    if not libs:
        raise ToolError(f"{src}/lakefile.toml declares no lean_lib")
    return libs


def dump_at(src: Path, out: Path) -> None:
    """Build the tree at `src` and dump its declarations to `out`."""
    lake("build", src)
    libs = libraries(src)
    script = src / ".lake" / "moves-dump.lean"
    roots = "[" + ", ".join(f"`{lib}" for lib in libs) + "]"
    script.write_text("".join(f"import {lib}\n" for lib in libs) + DUMP.replace("ROOTS", roots),
                      encoding="utf-8")
    lake(f"env lean {script}", src, dict(os.environ, MOVES_DUMP=str(out)))


def clean_head() -> bool:
    tracked = git("status", "--porcelain", "--untracked-files=no").strip()
    lean = git("status", "--porcelain", "--", "*.lean").strip()
    return not tracked and not lean


def dump(rev: str) -> tuple[dict[str, Decl], str]:
    """The declarations at `rev` (or the working tree), and the map's text
    there."""
    cache = ROOT / ".lake" / "moves"
    cache.mkdir(parents=True, exist_ok=True)
    if rev == "worktree" or (git("rev-parse", rev).strip() == git("rev-parse", "HEAD").strip()
                             and clean_head()):
        out = cache / "worktree.tsv"
        dump_at(ROOT, out)
        map_path = ROOT / MAP_PATH
        map_text = map_path.read_text(encoding="utf-8") if map_path.exists() else ""
        return read_dump(out), map_text
    sha = git("rev-parse", f"{rev}^{{commit}}").strip()
    key = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()[:12]
    out = cache / f"{sha}-{key}.tsv"
    if not out.exists():
        src = cache / f"src-{sha}"
        shutil.rmtree(src, ignore_errors=True)
        src.mkdir()
        archive = subprocess.run(["git", "archive", sha], cwd=ROOT, capture_output=True, check=True)
        subprocess.run(["tar", "-x", "-C", str(src)], input=archive.stdout, check=True)
        (src / ".lake").mkdir()
        os.symlink(os.path.realpath(ROOT / ".lake" / "packages"), src / ".lake" / "packages")
        if (ROOT / ".lake" / "build").is_dir():
            # Lake rebuilds by content hash, so a copied build only saves work.
            shutil.copytree(ROOT / ".lake" / "build", src / ".lake" / "build", symlinks=True)
        dump_at(src, out)
        shutil.rmtree(src)
    try:
        map_text = git("show", f"{sha}:{MAP_PATH}")
    except ToolError:
        map_text = ""
    return read_dump(out), map_text


def read_dump(path: Path) -> dict[str, Decl]:
    decls: dict[str, Decl] = {}
    for line in path.read_text(encoding="utf-8").split("\n"):
        if not line:
            continue
        name, kind, parent, term, pp, uses = line.split("\t")
        if name in decls:
            raise ToolError(f"{path}: {name} is dumped twice (two private declarations?)")
        decls[name] = Decl(kind, parent, term, pp, set(uses.split()))
    return decls


def rows_of(text: str) -> list[apply_renames.Row]:
    return apply_renames.parse_map(text, MAP_PATH) if text else []


def compare(start: dict[str, Decl], tip: dict[str, Decl], rows: list[apply_renames.Row]
            ) -> tuple[list[str], list[str], list[str]]:
    renames = [r for r in rows if r.kind == "rename"]
    exact = {r.old: r for r in rows if r.kind != "rename"}

    def rename(name: str) -> str:
        return apply_renames.resolve(name, renames)[0]

    def renamed(term: str) -> str:
        return CONST_RE.sub(lambda m: "⟪" + rename(m.group(1)) + "⟫", term)

    def governing(name: str) -> apply_renames.Row | None:
        """The generalized or replaced row `name` falls under: its own, or
        the one of the declaration it was generated from."""
        seen = set()
        while name and name not in seen:
            if name in exact:
                return exact[name]
            seen.add(name)
            name = start[name].parent if name in start else ""
        return None

    m_fail: list[str] = []
    s_fail: list[str] = []
    for r in rows:
        known = r.old in start or (r.kind == "rename" and any(k.startswith(r.old + ".") for k in start))
        if not known:
            m_fail.append(f"row {r.old} -> {r.new} ({r.kind}): {r.old} names nothing at the start")
        if r.kind != "rename":
            if r.new not in tip:
                m_fail.append(f"row {r.old} -> {r.new} ({r.kind}): {r.new} is missing at the tip")
            if r.old != r.new and r.old in tip:
                m_fail.append(f"row {r.old} -> {r.new} ({r.kind}): {r.old} is still declared")
    image: dict[str, str] = {}
    for name, d in start.items():
        row = governing(name)
        if row is not None:
            target = row.new + name[len(row.old):] if name.startswith(row.old) else name
            if row.kind == "generalized" and target in tip:
                image.setdefault(target, name)
            continue
        target = rename(name)
        if target not in tip:
            m_fail.append(f"{name}: missing at the tip" + (f" as {target}" if target != name else "")
                          + " and listed in no generalized or replaced row")
            continue
        if target in image:
            m_fail.append(f"{name} and {image[target]} both land on {target}")
        image[target] = name
        t = tip[target]
        if t.kind != d.kind:
            m_fail.append(f"{name}: a {d.kind} at the start, a {t.kind} at the tip ({target})")
        elif renamed(d.term) != t.term:
            m_fail.append(f"{name}: its statement changed under the renames\n"
                          f"      start: {d.pp}\n      tip:   {t.pp}")
    for r in rows:
        if r.kind == "rename" or r.old not in start or start[r.old].kind != "theorem":
            continue
        s_name = f"Checks.Strength.{r.old}"
        s = tip.get(s_name)
        if s is None or s.kind != "theorem":
            s_fail.append(f"{r.old} ({r.kind} into {r.new}): no theorem {s_name}")
        elif s.term != renamed(start[r.old].term):
            s_fail.append(f"{s_name} does not state {r.old}'s statement at the start\n"
                          f"      start:    {start[r.old].pp}\n      Strength: {s.pp}")
        elif r.new not in s.uses:
            s_fail.append(f"{s_name}'s proof does not name {r.new}")
    additions = sorted(set(tip) - set(image))
    return m_fail, s_fail, additions


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--start", required=True, metavar="REV")
    ap.add_argument("--tip", required=True, metavar="REV|worktree")
    args = ap.parse_args()
    try:
        start, start_map = dump(args.start)
        tip, tip_map = dump(args.tip)
        before = {(r.old, r.new, r.kind) for r in rows_of(start_map)}
        rows = [r for r in rows_of(tip_map) if (r.old, r.new, r.kind) not in before]
    except (ToolError, apply_renames.MapError) as e:
        print(f"moves: {e}", file=sys.stderr)
        return 2
    m_fail, s_fail, additions = compare(start, tip, rows)
    print(f"start {args.start}: {len(start)} declarations; tip {args.tip}: {len(tip)}; "
          f"node rows: {len(rows)}")
    for r in rows:
        print(f"  row {r.old} -> {r.new} ({r.kind}, {r.node})")
    print(f"additions ({len(additions)}):")
    for a in additions:
        print(f"  {a}")
    for label, fails in (("M", m_fail), ("S", s_fail)):
        if fails:
            print(f"{label} FAILS ({len(fails)}):", file=sys.stderr)
            for f in fails:
                print(f"  {f}", file=sys.stderr)
        else:
            print(f"{label} holds")
    return 1 if m_fail or s_fail else 0


if __name__ == "__main__":
    sys.exit(main())
