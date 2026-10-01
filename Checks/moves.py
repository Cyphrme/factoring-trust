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
statement, its statement pretty-printed with `pp.fullNames`, and, for a
definition, its value. Statements and values are compared as terms, not as
text: constants by full name, bound variables by index, universe parameters
by position, binder names dropped, so renaming a bound variable or a
universe, or a re-wrapped line, is no change, and a changed binder kind is
one. The pretty-printed form is only shown when a statement differs.

Left out are the names Lean generates for itself and may generate
differently after an unrelated edit: any name with a component that is
internal (`_private` aside, see below), numeric, `match_n`, `proof_n`,
`eq_n` or `omega_n`, and every reserved name Lean realizes on demand
(`eq_def`, `eq_unfold`, functional induction). A private declaration is
dumped under its user name, kind `private <kind>`. Where a dumped term
mentions a matcher, the matcher is written as its own type, the shape of
its patterns, and not by its number, which is only its order of
elaboration; an auxiliary proof (`_proof_n`) is written as the proposition
it proves, since Lean shares one among identical proofs.

The tip is dumped from the working tree when `--tip worktree` is given, or
when the tip is `HEAD` and no tracked file and no `.lean` file differs from
it; any other revision is exported with `git archive` into
`.lake/moves/`, built there, dumped, and the dump cached by commit and by
this script's text.

THE MAP

The node's rows are the rows of `docs/paper/tools/lean-renames.tsv` at the
tip that are not in it at the start, except those of a node the start's map
already holds: such a row corrects an earlier node's record, and is listed
and checked by a run from that node's start (`apply_renames.py` documents the
format). Only its `rename` rows rename: a name is mapped through them to a
fixed point, the longest `old` winning, and a row moves the names beneath
its `old` too.

Two kinds of row mark a definition the node re-types or removes
(`Checks/Strength.lean` states the rule):

  - a `frozen` row names the base declaration and its verbatim copy,
    `Checks.Strength.Base.<ck>.<old>`, `<ck>` the node. THE [SR3] MAPPING
    sends every name the node's own rows freeze, and every name generated
    from one, to the node's copy, and every other name through the `rename`
    rows. Copies an earlier node declared are start declarations like any
    other: M compares them under the mapping, so they stay what they were,
    and the evidence of successive nodes composes;
  - a `retyped` row names a declaration whose statement changed only
    because a definition it mentions was frozen, and which owes no strength
    theorem. It covers the names generated from that declaration too (an
    inductive's constructors and recursors).

A declaration OWES a strength theorem when it is registered (a name in
`Checks/Laws.lean`), guarded (a `#print axioms` line of `Checks.lean`),
cited by the hand-written paper (a `\decl{…}` token or a `via:` name), at
the start or at the tip, or the `old` of a `generalized` or `replaced` row.

M FAILS when, for a declaration at the start:

  - it is frozen and its copy is missing at the tip, or its copy's kind,
    statement or value differs from its own under the [SR3] mapping;
  - it is not the `old` of a `generalized` or `replaced` row, nor generated
    from one, and its renamed name is missing at the tip or has another
    kind; or its statement differs from its own with the renames applied,
    and neither a `retyped` row names it or the declaration it was
    generated from, nor a theorem
    `Checks.Strength.<name>` states its start statement under the [SR3]
    mapping with a proof that names its tip declaration. Where an earlier
    node's theorem already holds that name, this node's is
    `Checks.Strength.<ck>.<name>`, `<ck>` the node as in the copies;
  - it is evidence (a name beneath `Checks.Strength`) and its statement or
    value at the tip is not its own under the [SR3] mapping, or it mentions
    a definition, structure or inductive whose statement changed and which
    is not frozen: a copy or a strength theorem goes on stating the base
    only if everything it mentions that the node re-types is frozen too. A
    theorem is not re-typed: its change is carried by its own row or
    strength theorem. Evidence counts as changed only when it differs
    under the mapping, so an earlier node's evidence that states what it
    stated composes with this node's;
  - two start declarations land on one tip name.

A `replaced` row's `old` must be gone at the tip and its `new` present; a
`generalized` row's `new` must be present and, when the names differ, its
`old` gone. A `restated` row's successor `new` carries `old`'s content
without entailing it: `new` must be present, and `old` gone when the names
differ, or, when they do not, its statement or that of a name generated
from it changed. A `lost` row has `new` =
`old`, gone at the tip: nothing carries it. `restated` and `lost` rows
govern like `generalized` and `replaced` ones, and owe no strength theorem;
for a declaration that owes one, their reason must cite the signed
disposition, an `[RA<n>]` entry. A `lost` row for a strength theorem
(`Checks.Strength.[<ck>.]<name>`) is admitted only when `<name>` has a
`restated` or `lost` row at the node: the evidence then witnesses a
statement nothing in the artifact makes. An earlier strength theorem that
used a declaration the node removes, and does not freeze, must use that
declaration's row's `new` at the tip. A `frozen` row's copy must be present with a bridge,
`<copy>.bridge`, whose statement mentions the copy and, when the base name
survives, the successor. A `retyped` row's name must be present, with a
changed statement. Every row's `old` must name something at the start. Tip
declarations no start declaration lands on are additions, listed in the
report, beside the frozen rows, the declarations carried by a strength
theorem, and the retyped rows with their statements before and after.

S FAILS when a `generalized` row's `old` was a theorem, or a `replaced`
row's `old` was a theorem that owes one, and the tip has no theorem
`Checks.Strength.<old>` whose statement is `old`'s statement at the start
under the [SR3] mapping and whose proof names the row's `new`
(`Checks/Strength.lean`); when a declaration that owes a strength theorem
has only a `retyped` row; or when it has a `restated` or `lost` row whose
reason cites no `[RA<n>]` entry.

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

/-- Whether `n` is an auxiliary proof Lean abstracted out of a definition
    (`foo._proof_1`). Lean reuses one such lemma for every identical proof it
    meets, so which declaration's name it carries is an accident of
    elaboration order. -/
def mvAuxProof : Name → Bool
  | .str _ s => s.startsWith "_proof_"
  | _ => false

/-- A matcher's number is its order of elaboration in the file, but its type
    is its patterns' shape: each matcher is written as its own type, under
    the marker `matcher`, so the number drops out and the shape is compared.
    An auxiliary proof is likewise written as the proposition it proves,
    under the marker `proof`: proofs are irrelevant, and its name is not part
    of what the definition is. -/
def mvMatchers (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls =>
      if isMatcherCore env n then
        (env.find? n).map fun ci =>
          mkApp (mkConst `matcher) (ci.type.instantiateLevelParams ci.levelParams ls)
      else if mvAuxProof n then
        (env.find? n).map fun ci =>
          mkApp (mkConst `proof) (ci.type.instantiateLevelParams ci.levelParams ls)
      else none
    | _ => none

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
    -- A definition's value, for the verbatim check of frozen copies.
    let body := match ci with
      | .defnInfo d => mvTerm (mvMatchers env (d.value.instantiateLevelParams ci.levelParams us))
      | _ => ""
    lines := lines.push ("\t".intercalate
      [mvName n, kind, mvParent env n ci, mvTerm (mvMatchers env type), mvClean pp, value, body])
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
    body: str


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
        name, kind, parent, term, pp, uses, body = line.split("\t")
        if name in decls:
            raise ToolError(f"{path}: {name} is dumped twice (two private declarations?)")
        decls[name] = Decl(kind, parent, term, pp, set(uses.split()), body)
    return decls


def rows_of(text: str) -> list[apply_renames.Row]:
    return apply_renames.parse_map(text, MAP_PATH) if text else []


GUARD_RE = re.compile(r"^#print axioms\s+(\S+)", re.MULTILINE)
REGISTRY_RE = re.compile(r"``([A-Za-z_][A-Za-z0-9_'!?.]*)")


def is_worktree(rev: str) -> bool:
    return rev == "worktree" or (git("rev-parse", rev).strip() == git("rev-parse", "HEAD").strip()
                                 and clean_head())


def read_at(rev: str, path: str) -> str:
    """The text of `path` at `rev` (or in the working tree), empty if absent."""
    if is_worktree(rev):
        f = ROOT / path
        return f.read_text(encoding="utf-8") if f.exists() else ""
    try:
        return git("show", f"{rev}:{path}")
    except ToolError:
        return ""


def owed_at(rev: str) -> set[str]:
    """The names readers rely on at `rev`: the law registry's names
    (`Checks/Laws.lean`), the guarded names (`Checks.lean`'s
    `#print axioms` lines), and the names the hand-written paper cites (its
    `\\decl{…}` tokens and `via:` names)."""
    names = set(GUARD_RE.findall(read_at(rev, "Checks.lean")))
    names |= set(REGISTRY_RE.findall(read_at(rev, "Checks/Laws.lean")))
    paper = "docs/paper"
    if is_worktree(rev):
        files = [p.name for p in (ROOT / paper).glob("*.qmd")]
    else:
        files = [n for n in git("ls-tree", "--name-only", f"{rev}:{paper}").split("\n")
                 if n.endswith(".qmd")]
    for f in files:
        text = read_at(rev, f"{paper}/{f}")
        if not text.startswith("<!-- GENERATED"):
            apply_renames.rewrite(text, lambda name, _line: names.add(name) or name)
    return names


@dataclass
class Report:
    m_fail: list[str]
    s_fail: list[str]
    additions: list[str]
    retyped: list[tuple[str, str, str]]
    carried: list[str]
    frozen: list[str]
    unowed: list[tuple[str, str, str, str]]


def compare(start: dict[str, Decl], tip: dict[str, Decl], rows: list[apply_renames.Row],
            owed: set[str]) -> Report:
    renames = [r for r in rows if r.kind == "rename"]
    exact = {r.old: r for r in rows if r.kind in ("generalized", "replaced", "restated", "lost")}
    frozen = {r.old: r for r in rows if r.kind == "frozen"}
    retyped = {r.old for r in rows if r.kind == "retyped"}

    def rename(name: str) -> str:
        return apply_renames.resolve(name, renames)[0]

    def renamed(term: str) -> str:
        return CONST_RE.sub(lambda m: "⟪" + rename(m.group(1)) + "⟫", term)

    def chain(name: str):
        """`name` and the declarations it was generated from, innermost
        first."""
        seen = set()
        while name and name not in seen:
            yield name
            seen.add(name)
            name = start[name].parent if name in start else ""

    def governing(name: str) -> apply_renames.Row | None:
        """The generalized or replaced row `name` falls under: its own, or
        the one of the declaration it was generated from."""
        return next((exact[n] for n in chain(name) if n in exact), None)

    def frozen_copy(name: str) -> str | None:
        """The name `name` has among the frozen copies: a frozen name, a
        name generated from one, or a name beneath one that is no
        declaration of its own at the start (an auxiliary such as a
        matcher) or whose copy the tip declares (an auxiliary the dump
        cannot tell from a declaration, such as `brecOn.go`)."""
        for old, r in frozen.items():
            copy = r.new + name[len(old):]
            if name == old or (name.startswith(old + ".")
                               and (name not in start or old in chain(name) or copy in tip)):
                return copy
        return None

    def mapped(term: str) -> str:
        """`term` with every frozen name sent to its copy and every other
        name through the rename rows: the [SR3] mapping."""
        return CONST_RE.sub(lambda m: "⟪" + (frozen_copy(m.group(1)) or rename(m.group(1))) + "⟫",
                            term)

    def mentions(term: str) -> set[str]:
        return set(CONST_RE.findall(term))

    nodes = sorted({apply_renames.checkpoint_id(r.node) for r in rows})

    def strength(name: str) -> str:
        """The strength theorem's name for `name`: `Checks.Strength.<name>`,
        or, where an earlier node's theorem already holds that name, the
        node's own `Checks.Strength.<ck>.<name>`."""
        plain = f"Checks.Strength.{name}"
        if plain not in start:
            return plain
        return next((f"Checks.Strength.{ck}.{name}" for ck in nodes
                     if f"Checks.Strength.{ck}.{name}" in tip),
                    f"Checks.Strength.{nodes[-1]}.{name}" if nodes else plain)

    rep = Report([], [], [], [], [], [], [])
    m_fail, s_fail = rep.m_fail, rep.s_fail
    for r in rows:
        known = r.old in start or (r.kind == "rename" and any(k.startswith(r.old + ".") for k in start))
        if not known:
            m_fail.append(f"row {r.old} -> {r.new} ({r.kind}): {r.old} names nothing at the start")
        if r.kind in ("generalized", "replaced"):
            if r.new not in tip:
                m_fail.append(f"row {r.old} -> {r.new} ({r.kind}): {r.new} is missing at the tip")
            if r.old != r.new and r.old in tip:
                m_fail.append(f"row {r.old} -> {r.new} ({r.kind}): {r.old} is still declared")
        if r.kind == "retyped" and r.old not in tip:
            m_fail.append(f"row {r.old} (retyped): missing at the tip")
        if r.kind == "restated":
            if r.new not in tip:
                m_fail.append(f"row {r.old} -> {r.new} (restated): {r.new} is missing at the tip")
            elif r.old != r.new and r.old in tip:
                m_fail.append(f"row {r.old} -> {r.new} (restated): {r.old} is still declared")
            elif r.old == r.new and r.old in start and start[r.old].term == tip[r.old].term \
                    and not any(n != r.old and r.old in chain(n) and n in tip
                                and renamed(d.term) != tip[n].term
                                for n, d in start.items()):
                m_fail.append(f"row {r.old} (restated in place): neither its statement nor that "
                              f"of a name generated from it changed")
        if r.kind == "lost":
            if r.old != r.new:
                m_fail.append(f"row {r.old} -> {r.new} (lost): new must be old")
            if r.old in tip:
                m_fail.append(f"row {r.old} (lost): still declared at the tip")
        if r.kind == "frozen":
            bridge = r.new + ".bridge"
            if bridge not in tip:
                m_fail.append(f"row {r.old} (frozen): no bridge {bridge} at the tip")
            else:
                said = mentions(tip[bridge].term)
                beneath = lambda n: any(c == n or c.startswith(n + ".") for c in said)  # noqa: E731
                if not beneath(r.new):
                    m_fail.append(f"{bridge} does not mention the copy {r.new}")
                if rename(r.old) in tip and not beneath(rename(r.old)):
                    m_fail.append(f"{bridge} does not mention the successor {rename(r.old)}")
            rep.frozen.append(f"{r.old} -> {r.new}, bridged by {bridge}")

    # Statements that changed under the renames alone. Evidence is read
    # under the [SR3] mapping instead: an earlier node's copy or strength
    # theorem that states what it stated, with this node's frozen names sent
    # to their copies, has not changed, which is how the evidence of
    # successive nodes composes.
    def is_evidence(n: str) -> bool:
        return n.startswith("Checks.Strength.")

    changed = {n for n, d in start.items()
               if rename(n) in tip
               and (mapped(d.term) if is_evidence(n) else renamed(d.term)) != tip[rename(n)].term}

    image: dict[str, str] = {}
    for name, d in start.items():
        copy = frozen_copy(name)
        if copy is not None and name in start:
            # The verbatim check: the copy states, and for a definition is,
            # what the base declaration did, under the [SR3] mapping.
            if copy not in tip:
                m_fail.append(f"{name}: frozen, but its copy {copy} is missing at the tip")
            else:
                t = tip[copy]
                if t.kind != d.kind:
                    m_fail.append(f"{copy}: a {t.kind}, where {name} was a {d.kind}")
                elif t.term != mapped(d.term):
                    m_fail.append(f"{copy} does not state what {name} did\n"
                                  f"      start: {d.pp}\n      copy:  {t.pp}")
                elif t.body != mapped(d.body):
                    m_fail.append(f"{copy} is not {name}'s value: the copy is not verbatim")
                image[copy] = name
        row = governing(name)
        if row is not None:
            target = row.new + name[len(row.old):] if name.startswith(row.old) else name
            if (row.kind == "generalized" or (row.kind == "restated" and row.old == row.new)) \
                    and target in tip:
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
        evidence = is_evidence(name)
        if t.kind != d.kind:
            m_fail.append(f"{name}: a {d.kind} at the start, a {t.kind} at the tip ({target})")
            continue
        if evidence:
            # Evidence keeps stating the base: a frozen copy or a strength
            # theorem whose statement mentions a declaration re-typed at this
            # node, without that declaration being frozen too, no longer
            # states what it stated.
            if t.term != mapped(d.term) or t.body != mapped(d.body):
                m_fail.append(f"{name}: evidence changed\n      start: {d.pp}\n      tip:   {t.pp}")
            # Only a definition, structure or inductive is re-typed; a
            # theorem whose statement changed is carried by its own row or
            # strength theorem, and evidence naming it states what it did.
            stale = sorted(c for c in mentions(d.term) | mentions(d.body)
                           if c in changed and frozen_copy(c) is None
                           and start[c].kind not in ("theorem", "private theorem"))
            for c in stale:
                m_fail.append(f"{name} mentions {c}, whose statement changed: freeze {c}")
            continue
        typed = next((n for n in chain(name) if n in retyped), None)
        if renamed(d.term) == t.term:
            if name in retyped and not any(name in chain(c) for c in changed):
                m_fail.append(f"{name}: a retyped row, but neither its statement nor that of "
                              f"a name generated from it changed")
            continue
        s_name = strength(name)
        s = tip.get(s_name)
        if s is not None and s.kind == "theorem" and s.term == mapped(d.term) and target in s.uses:
            rep.carried.append(f"{name} (by {s_name})")
            if name in retyped:
                m_fail.append(f"{name}: both a retyped row and {s_name}; drop the row")
        elif typed is not None:
            if typed == name:
                rep.retyped.append((name, d.pp, t.pp))
            if name in owed or target in owed:
                s_fail.append(f"{name} is registered, guarded or cited, so it owes {s_name}; "
                              f"a retyped row does not carry it")
        else:
            why = (f"owes {s_name}" if name in owed or target in owed
                   else f"needs {s_name} or a retyped row")
            m_fail.append(f"{name}: its statement changed; it {why}\n"
                          f"      start: {d.pp}\n      tip:   {t.pp}")
    cites = re.compile(r"\[RA\d+\]")
    signed = {r.old for r in rows if r.kind in ("restated", "lost")}

    def subject(name: str) -> str:
        """The declaration a strength theorem is evidence for."""
        rest = name[len("Checks.Strength."):]
        head, _, tail = rest.partition(".")
        return tail if head in nodes or re.fullmatch(r"ck\w+", head) else rest

    for r in rows:
        if r.kind not in ("restated", "lost") or r.old not in start:
            continue
        if is_evidence(r.old):
            if r.kind != "lost" or subject(r.old) not in signed:
                s_fail.append(f"{r.old} ({r.kind}): evidence takes a lost row only when "
                              f"{subject(r.old)} has a restated or lost row at this node")
            continue
        if (r.old in owed or r.new in owed) and not cites.search(r.reason):
            s_fail.append(f"{r.old} ({r.kind}): owes a strength theorem, so the row must cite "
                          f"the signed disposition ([RA<n>]); its reason is {r.reason!r}")
        new_pp = tip[r.new].pp if r.new in tip else ""
        rep.unowed.append((r.kind + (", owed" if r.old in owed else ""), r.old,
                           start[r.old].pp, new_pp))
    removed = {r.old: r for r in rows if r.kind in ("generalized", "replaced", "restated")
               and r.old not in tip}
    for name, d in start.items():
        if not is_evidence(name) or rename(name) not in tip or name in exact:
            continue
        t = tip[rename(name)]
        for c in sorted(d.uses):
            # A frozen definition is carried by its copy, under the mapping.
            if c in removed and frozen_copy(c) is None and removed[c].new not in t.uses:
                m_fail.append(f"{name} used {c}, which this node removes: at the tip it must "
                              f"use {removed[c].new}")
    for r in rows:
        if r.kind not in ("generalized", "replaced") or r.old not in start \
                or start[r.old].kind != "theorem":
            continue
        if r.kind == "replaced" and r.old not in owed:
            new_pp = tip[r.new].pp if r.new in tip else ""
            rep.unowed.append(("replaced", r.old, start[r.old].pp, new_pp))
            continue
        s_name = strength(r.old)
        s = tip.get(s_name)
        if s is None or s.kind != "theorem":
            s_fail.append(f"{r.old} ({r.kind} into {r.new}): no theorem {s_name}")
        elif s.term != mapped(start[r.old].term):
            s_fail.append(f"{s_name} does not state {r.old}'s statement at the start\n"
                          f"      start:    {start[r.old].pp}\n      Strength: {s.pp}")
        elif r.new not in s.uses:
            s_fail.append(f"{s_name}'s proof does not name {r.new}")
    rep.additions = sorted(set(tip) - set(image))
    return rep


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--start", required=True, metavar="REV")
    ap.add_argument("--tip", required=True, metavar="REV|worktree")
    args = ap.parse_args()
    try:
        start, start_map = dump(args.start)
        tip, tip_map = dump(args.tip)
        start_rows = rows_of(start_map)
        before = {(r.old, r.new, r.kind, r.node) for r in start_rows}
        changed = [r for r in rows_of(tip_map) if (r.old, r.new, r.kind, r.node) not in before]
        # A row of a node the start already closed corrects that node's
        # record: it is checked by a run from that node's start, and only
        # listed here.
        closed = {r.node for r in start_rows}
        corrections = [r for r in changed if r.node in closed]
        rows = [r for r in changed if r.node not in closed]
        owed = owed_at(args.start) | owed_at(args.tip)
    except (ToolError, apply_renames.MapError) as e:
        print(f"moves: {e}", file=sys.stderr)
        return 2
    rep = compare(start, tip, rows, owed)
    m_fail, s_fail, additions = rep.m_fail, rep.s_fail, rep.additions
    print(f"start {args.start}: {len(start)} declarations; tip {args.tip}: {len(tip)}; "
          f"node rows: {len(rows)}")
    for r in rows:
        print(f"  row {r.old} -> {r.new} ({r.kind}, {r.node})")
    print(f"corrections to the rows of earlier nodes, checked from that node's start "
          f"({len(corrections)}):")
    for r in corrections:
        print(f"  row {r.old} -> {r.new} ({r.kind}, {r.node}): {r.reason}")
    print(f"additions ({len(additions)}):")
    for a in additions:
        print(f"  {a}")
    print(f"frozen ({len(rep.frozen)}):")
    for f in rep.frozen:
        print(f"  {f}")
    print(f"carried by a strength theorem ({len(rep.carried)}):")
    for c in rep.carried:
        print(f"  {c}")
    print(f"retyped ({len(rep.retyped)}):")
    for name, before_pp, after_pp in rep.retyped:
        print(f"  {name}\n      before: {before_pp}\n      after:  {after_pp}")
    for owed_label in ("owed", "not owed"):
        rows_ = [u for u in rep.unowed if (", owed" in u[0]) == (owed_label == "owed")]
        print(f"restated, lost and unowed replaced, {owed_label} ({len(rows_)}):")
        for kind, name, before_pp, after_pp in rows_:
            print(f"  {name} ({kind})\n      before: {before_pp}"
                  + (f"\n      after:  {after_pp}" if after_pp else ""))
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
