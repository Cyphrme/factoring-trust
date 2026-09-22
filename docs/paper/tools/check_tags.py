#!/usr/bin/env python3
r"""check_tags.py — acceptance checks for the paper's derived tag numbering.

The body writes `$\decl{<Lean name>}$` and `$\claim{<obligation id>}$`; the
render assigns the printed `[Dn]` and letter from position alone. Seven
checks hold that machinery to its promise, each runnable on its own:

    python3 tools/check_tags.py order       # numbering follows first use
    python3 tools/check_tags.py links       # no superscript points at nothing
    python3 tools/check_tags.py move        # moving a paragraph renumbers it
    python3 tools/check_tags.py break       # a name that does not exist fails
    python3 tools/check_tags.py unbacked    # a grade with no backing fails
    python3 tools/check_tags.py filebacked  # a whole-file backing resolves
    python3 tools/check_tags.py pdf         # the PDF renders what the HTML renders

`order` and `links` read an already-rendered `index.html`. `move` and
`break` edit a section file, re-render, assert, and put the file back
byte-for-byte — they are the expensive pair and each costs two renders.
`unbacked` and `filebacked` edit a section file, run
`make_appendices.py --check` (no render needed — the FATALs they target
fire before rendering is relevant), assert, and restore the file,
verifying the restore against a hash of the original. `pdf` renders the
PDF (keep-tex), extracts its visible text with `pdftotext -layout`, and
separately re-runs `pdflatex`/`bibtex` directly on the kept `.tex` for a
real `.log` (Quarto's own render discards it) — needs `FT_LEAN_DIR` set.

Every check exits 0 when it holds and 1 when it does not, printing the
evidence either way.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SUP_RE = re.compile(r'<sup class="(claim|decl)"[^>]*>\s*<a href="#([^"]+)"')
ID_RE = re.compile(r'id="((?:decl-|rg-|p-)[^"]+)"')
HREF_RE = re.compile(r'href="#((?:decl-|rg-|p-)[^"]+)"')
DECL_TAG_RE = re.compile(r"\\decl\{([^}]*)\}")
CLAIM_TAG_RE = re.compile(r"\\claim\{([^}]*)\}")
HTML_COMMENT_RE = re.compile(r"<!--.*?-->", re.DOTALL)

SECTIONS = ("_01-introduction.qmd", "_02-model.qmd", "_03-grammar.qmd")


# ---------------------------------------------------------------------------
# Reading the rendered page
# ---------------------------------------------------------------------------

def read_site(site: Path) -> str:
    if not site.is_file():
        sys.exit(f"FATAL: {site} not found — render first "
                 f"(quarto render . --to html --output-dir {site.parent.name})")
    return site.read_text(encoding="utf-8", errors="replace")


def superscripts(html: str) -> tuple[list[str], list[str]]:
    """(decl targets, claim targets) in document order, one entry per
    rendered superscript."""
    decls, claims = [], []
    for kind, target in SUP_RE.findall(html):
        (decls if kind == "decl" else claims).append(target)
    return decls, claims


def first_uses(seq: list[str]) -> list[str]:
    seen, out = set(), []
    for x in seq:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def anchor_order(html: str, prefix: str) -> list[str]:
    """The appendix's own row order, read off its anchors."""
    out = []
    for ident in ID_RE.findall(html):
        if ident.startswith(prefix) and ident not in out:
            out.append(ident)
    return out


# ---------------------------------------------------------------------------
# order
# ---------------------------------------------------------------------------

def check_order(site: Path) -> int:
    html = read_site(site)
    decls, claims = superscripts(html)
    failures = []

    decl_first = first_uses(decls)
    decl_rows = anchor_order(html, "decl-")
    print(f"declaration superscripts: {len(decls)} "
          f"({len(decl_first)} distinct); appendix rows: {len(decl_rows)}")
    print(f"  first use, in document order: {' '.join(t[5:] for t in decl_first)}")
    print(f"  appendix row order:           {' '.join(t[5:] for t in decl_rows)}")
    if decl_first != decl_rows:
        failures.append(
            "declarations: the order of first use is not the appendix's order"
        )
        for i, (a, b) in enumerate(zip(decl_first, decl_rows)):
            if a != b:
                failures.append(f"  first divergence at position {i + 1}: "
                                f"first use {a[5:]}, appendix row {b[5:]}")
                break

    claim_first = first_uses(claims)
    claim_rows = [r for r in anchor_order(html, "rg-") if r in set(claims)]
    print(f"claim superscripts: {len(claims)} "
          f"({len(claim_first)} distinct); guide rows reached: {len(claim_rows)}")
    print(f"  first use, in document order: {' '.join(t[3:] for t in claim_first)}")
    print(f"  guide row order:              {' '.join(t[3:] for t in claim_rows)}")
    if claim_first != claim_rows:
        failures.append(
            "claims: the order of first use is not the guide's order"
        )
        for i, (a, b) in enumerate(zip(claim_first, claim_rows)):
            if a != b:
                failures.append(f"  first divergence at position {i + 1}: "
                                f"first use {a[3:]}, guide row {b[3:]}")
                break

    if failures:
        print("\nFAIL")
        for f in failures:
            print(f)
        return 1
    print("\nOK: every superscript's first use is the next row of its appendix.")
    return 0


# ---------------------------------------------------------------------------
# links
# ---------------------------------------------------------------------------

def check_links(site: Path) -> int:
    html = read_site(site)
    targets = set(HREF_RE.findall(html))
    anchors = set(ID_RE.findall(html))
    dangling = sorted(targets - anchors)
    print(f"tag links: {len(targets)} distinct targets, "
          f"{len(anchors)} anchors")
    for prefix, label in (("decl-", "declaration"), ("rg-", "guide row"),
                          ("p-", "paragraph")):
        missing = sorted(t for t in dangling if t.startswith(prefix))
        print(f"  {label} links with no anchor: {missing}")
    if dangling:
        print("\nFAIL: dangling")
        return 1
    print("\nOK: every superscript and every guide row points at something.")
    return 0


# ---------------------------------------------------------------------------
# move / break — the two that edit the source
# ---------------------------------------------------------------------------

def run(cmd: list[str], cwd: Path) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)


def regenerate(paper: Path) -> subprocess.CompletedProcess:
    return run([sys.executable, "tools/make_appendices.py"], paper)


def render(paper: Path, site_dir: str) -> subprocess.CompletedProcess:
    return run(["quarto", "render", ".", "--to", "html",
                "--output-dir", site_dir], paper)


def tag_arguments(paper: Path) -> list[str]:
    """Every \\decl / \\claim argument written in the section sources, as a
    sorted list — what a move must leave untouched."""
    out = []
    for name in SECTIONS:
        text = HTML_COMMENT_RE.sub("", (paper / name).read_text(encoding="utf-8"))
        out += DECL_TAG_RE.findall(text) + CLAIM_TAG_RE.findall(text)
    return sorted(out)


def split_blocks(text: str) -> list[tuple[str, str]]:
    """(block, the blank lines that followed it) pairs. The separators are
    kept and stay put, so swapping two blocks moves the paragraphs and
    leaves the file's own spacing alone — glue two paragraphs together and
    the move test would be measuring its own damage."""
    parts = re.split(r"(\n\n+)", text)
    return [(parts[i], parts[i + 1] if i + 1 < len(parts) else "")
            for i in range(0, len(parts), 2)]


def join_blocks(blocks: list[tuple[str, str]]) -> str:
    return "".join(block + sep for block, sep in blocks)


def pick_swap(blocks: list[tuple[str, str]]) -> tuple[int, int] | None:
    """The first adjacent pair of plain tagged paragraphs."""
    def plain_tagged(pair: tuple[str, str]) -> bool:
        body = HTML_COMMENT_RE.sub("", pair[0])
        if not CLAIM_TAG_RE.search(body):
            return False
        first = body.lstrip().split("\n", 1)[0]
        return not first.startswith(("#", "|", ":", ">", "$$", "!", "-"))

    for i in range(len(blocks) - 1):
        if plain_tagged(blocks[i]) and plain_tagged(blocks[i + 1]):
            return i, i + 1
    return None


def assignment_from(paper: Path) -> dict[str, str]:
    """What the pre-render step assigned: which printed tag each
    obligation and each declaration name was given."""
    out: dict[str, str] = {}
    for line in (paper / "_tag-map.txt").read_text(encoding="utf-8").splitlines():
        if line.startswith("#") or not line.strip():
            continue
        kind, key, tag = line.split("\t")
        out[f"{kind} {key}"] = tag
    return out


def ordering_from(site: Path) -> tuple[list[str], list[str]]:
    html = read_site(site)
    decls, claims = superscripts(html)
    return first_uses(decls), first_uses(claims)


def check_move(paper: Path, section: str, site_dir: str) -> int:
    src = paper / section
    original = src.read_text(encoding="utf-8")
    site = paper / site_dir / "index.html"
    rc = 1
    try:
        r = regenerate(paper)
        if r.returncode != 0:
            print(f"FATAL: baseline regeneration failed\n{r.stderr}")
            return 1
        r = render(paper, site_dir)
        if r.returncode != 0:
            print(f"FATAL: baseline render failed\n{r.stdout}\n{r.stderr}")
            return 1
        before_decl, before_claim = ordering_from(site)
        before_tags = tag_arguments(paper)
        before_map = assignment_from(paper)

        blocks = split_blocks(original)
        pair = pick_swap(blocks)
        if pair is None:
            print(f"FATAL: no adjacent pair of tagged paragraphs in {section}")
            return 1
        i, j = pair
        print(f"moving {section} block {j} above block {i}")
        print(f"  moved paragraph opens: "
              f"{HTML_COMMENT_RE.sub('', blocks[j][0]).strip()[:70]}...")
        blocks[i], blocks[j] = (blocks[j][0], blocks[i][1]), (blocks[i][0], blocks[j][1])
        src.write_text(join_blocks(blocks), encoding="utf-8")

        r = regenerate(paper)
        if r.returncode != 0:
            print(f"FAIL: regeneration after the move failed\n{r.stderr}")
            return 1
        r = render(paper, site_dir)
        if r.returncode != 0:
            print(f"FAIL: render after the move failed\n{r.stdout}\n{r.stderr}")
            return 1
        after_decl, after_claim = ordering_from(site)
        after_tags = tag_arguments(paper)
        after_map = assignment_from(paper)

        print("\nBEFORE the move")
        print(f"  declarations: {' '.join(t[5:] for t in before_decl)}")
        print(f"  claims:       {' '.join(t[3:] for t in before_claim)}")
        print("AFTER the move")
        print(f"  declarations: {' '.join(t[5:] for t in after_decl)}")
        print(f"  claims:       {' '.join(t[3:] for t in after_claim)}")

        # Both orderings read the same, and that is the property: with the
        # tags derived, first use IS the numbering, so no move can put the
        # sequence out of step. What a move changes is which paragraph
        # answers to which tag.
        reassigned = {k: (before_map[k], after_map[k]) for k in before_map
                      if k in after_map and before_map[k] != after_map[k]}
        print(f"reassigned by the move: {len(reassigned)}")
        for k, (was, now) in list(reassigned.items())[:8]:
            print(f"  {k}: {was} -> {now}")

        problems = []
        if after_tags != before_tags:
            problems.append("the move changed a tag written in the source; "
                            "the numbering is not derived")
        if set(after_map) != set(before_map):
            problems.append("the move lost or invented an assignment")
        if not reassigned:
            problems.append("moving a paragraph reassigned nothing; either "
                            "the move was a no-op or the tags are fixed")
        order_rc = check_order(site)
        if order_rc != 0:
            problems.append("after the move the numbering no longer follows "
                            "first use")
        if problems:
            print("\nFAIL")
            for p in problems:
                print(f"  {p}")
        else:
            print("\nOK: the paragraph moved, the numbers followed it, and no "
                  "tag in the source was touched.")
            rc = 0
    finally:
        src.write_text(original, encoding="utf-8")
        regenerate(paper)
        render(paper, site_dir)
    return rc


def check_break(paper: Path, section: str, site_dir: str) -> int:
    src = paper / section
    original = src.read_text(encoding="utf-8")
    bogus = "Ceiling.no_such_declaration_exists"
    m = DECL_TAG_RE.search(HTML_COMMENT_RE.sub("", original))
    if not m:
        print(f"FATAL: no \\decl tag in {section} to break")
        return 1
    broken = original.replace(m.group(0), f"\\decl{{{bogus}}}", 1)
    rc = 1
    try:
        src.write_text(broken, encoding="utf-8")
        print(f"pointed one \\decl at {bogus} in {section}")
        r = render(paper, site_dir)
        output = r.stdout + r.stderr
        print(f"render EXIT={r.returncode}")
        problems = []
        if r.returncode == 0:
            problems.append("the render succeeded with a tag naming nothing")
        if bogus not in output:
            problems.append(f"the failure never named {bogus}")
        if not re.search(rf"{re.escape(section)}:\d+", output):
            problems.append(f"the failure never gave {section}:<line>")
        for line in output.splitlines():
            if bogus in line or section in line:
                print(f"  | {line.strip()}")
        if problems:
            print("\nFAIL")
            for p in problems:
                print(f"  {p}")
        else:
            print("\nOK: a tag that resolves to nothing fails the render by name.")
            rc = 0
    finally:
        src.write_text(original, encoding="utf-8")
        regenerate(paper)
        render(paper, site_dir)
    return rc


def check_unbacked(paper: Path, section: str) -> int:
    """A machine-graded marker with no via: and a cited marker with no
    citation key each name a grade the guide cannot back — the defect
    `make_appendices.py --check` must refuse before writing anything (see
    its module docstring, REQUIRED BEHAVIOUR). Neither marker is reached
    by any `\\claim` tag in the body, so this never trips the dangling- or
    unresolved-name FATALs; it isolates the one FATAL under test."""
    src = paper / section
    original = src.read_text(encoding="utf-8")
    original_hash = hashlib.sha256(original.encode("utf-8")).hexdigest()
    machine_id = "zzz-unbacked-check-machine"
    cited_id = "zzz-unbacked-check-cited"
    addition = (
        f"\n<!-- obl:{machine_id} final:proved/machine -->\n"
        f"<!-- obl:{cited_id} final:cited -->\n"
    )
    rc = 1
    try:
        src.write_text(original + addition, encoding="utf-8")
        print(f"added an unbacked machine marker (obl:{machine_id}) and an "
              f"unbacked cited marker (obl:{cited_id}) to {section}")
        r = run([sys.executable, "tools/make_appendices.py", "--check"], paper)
        output = r.stdout + r.stderr
        print(f"make_appendices.py --check EXIT={r.returncode}")
        for line in output.splitlines():
            print(f"  | {line}")
        problems = []
        if r.returncode != 1:
            problems.append(f"expected exit 1, got {r.returncode}")
        if machine_id not in output:
            problems.append(f"stderr never named {machine_id}")
        if cited_id not in output:
            problems.append(f"stderr never named {cited_id}")
        if problems:
            print("\nFAIL")
            for p in problems:
                print(f"  {p}")
        else:
            print("\nOK: an unbacked grade fails make_appendices.py --check "
                  "by name, before anything is written.")
            rc = 0
    finally:
        src.write_text(original, encoding="utf-8")
        restored_hash = hashlib.sha256(
            src.read_text(encoding="utf-8").encode("utf-8")).hexdigest()
        if restored_hash != original_hash:
            print(f"FATAL: {section} was not restored byte-for-byte")
            rc = 1
    return rc


def check_filebacked(paper: Path, section: str) -> int:
    """A `.lean` FILE path in via: can back a machine grade as a whole —
    see FILE BACKING in make_appendices.py's docstring: Checks.lean's
    build-time footprint guards are the motivating case, no single
    declaration carries that claim. Three scenarios, each a temporary
    marker added to a section file and restored byte-for-byte (verified
    by hash):

      (a) via:Checks.lean — a real file in a defaultTargets library —
          must NOT be reported as unbacked or unresolved.
      (b) via: names a `.lean` file that does not exist — FATAL.
      (c) via: names a real `.lean` file OUTSIDE every defaultTargets
          library — FATAL. Every `.lean` file tracked by this project is
          in a defaultTargets library (see lakefile.toml), so no such
          file can be created inside the checkout; the vendored
          `.lake/packages/mathlib/Mathlib.lean` — a real file, but never
          named in any `[[lean_lib]]` here — plays that role. If it is
          not present (Mathlib not yet fetched), (c) is skipped and
          says so, rather than failing on an environment gap this check
          does not exist to catch.

    (a) runs in its own pass so its signal is not blurred by (b)/(c),
    which are combined into one pass since both are expected to fail and
    both land in the same unresolved-file FATAL list.
    """
    src = paper / section
    original = src.read_text(encoding="utf-8")
    original_hash = hashlib.sha256(original.encode("utf-8")).hexdigest()

    def restored() -> bool:
        src.write_text(original, encoding="utf-8")
        return hashlib.sha256(
            src.read_text(encoding="utf-8").encode("utf-8")).hexdigest() == original_hash

    problems: list[str] = []

    # (a)
    ok_id = "zzz-filebacked-check-ok"
    src.write_text(original + f"\n<!-- obl:{ok_id} final:proved/machine "
                   "via:Checks.lean -->\n", encoding="utf-8")
    print(f"added a machine marker citing via:Checks.lean (obl:{ok_id})")
    r = run([sys.executable, "tools/make_appendices.py", "--check"], paper)
    output = r.stdout + r.stderr
    print(f"(a) make_appendices.py --check EXIT={r.returncode}")
    for line in output.splitlines():
        print(f"  | {line}")
    # The real paper independently carries pre-existing unbacked rows
    # (the retroactive pass this branch is waiting on), so a bare "FATAL"
    # in output proves nothing about OUR marker — check that neither its
    # own obligation id nor the file it cites appears in any diagnostic.
    if ok_id in output or "Checks.lean" in output:
        problems.append("(a) via:Checks.lean was reported as unbacked or unresolved")
    if not restored():
        print(f"FATAL: {section} was not restored byte-for-byte after (a)")
        return 1

    # (b) + (c)
    missing_id, missing_path = "zzz-filebacked-check-missing", "zzz-filebacked-check-missing.lean"
    offtarget_id, offtarget_path = "zzz-filebacked-check-offtarget", ".lake/packages/mathlib/Mathlib.lean"
    lean_dir = Path(os.environ.get("FT_LEAN_DIR", paper.parent.parent))
    have_offtarget = (lean_dir / offtarget_path).is_file()
    addition = f"\n<!-- obl:{missing_id} final:proved/machine via:{missing_path} -->\n"
    if have_offtarget:
        addition += f"<!-- obl:{offtarget_id} final:proved/machine via:{offtarget_path} -->\n"
    else:
        print(f"(c) skipped: {lean_dir / offtarget_path} not present "
              "(Mathlib not fetched) — this check does not itself require it")
    src.write_text(original + addition, encoding="utf-8")
    print("added machine marker(s) citing a missing/off-target .lean file")
    r = run([sys.executable, "tools/make_appendices.py", "--check"], paper)
    output = r.stdout + r.stderr
    print(f"(b)/(c) make_appendices.py --check EXIT={r.returncode}")
    for line in output.splitlines():
        print(f"  | {line}")
    if r.returncode != 1:
        problems.append(f"(b)/(c) expected exit 1, got {r.returncode}")
    if "no such file" not in output or missing_path not in output:
        problems.append(f"(b) stderr never named the missing file {missing_path} as such")
    if have_offtarget and ("defaultTargets" not in output or offtarget_path not in output):
        problems.append(f"(c) stderr never named the off-target file {offtarget_path} as such")
    if not restored():
        print(f"FATAL: {section} was not restored byte-for-byte after (b)/(c)")
        return 1

    if problems:
        print("\nFAIL")
        for p in problems:
            print(f"  {p}")
        return 1
    print("\nOK: a whole-file backing in a defaultTargets library is "
          "accepted; a missing or off-target file is FATAL by name.")
    return 0


# ---------------------------------------------------------------------------
# pdf
# ---------------------------------------------------------------------------

# A [Dn] declaration tag or a reviewer's-guide claim letter is short and
# plain; only an UNSUBSTITUTED \decl{<Lean name>} leaves a dotted,
# module-qualified name sitting inside brackets in the rendered text — the
# literal `[`/`]` are the \decl macro's OWN rendering
# (`\newcommand{\decl}[1]{{}^{[\mathsf{#1}]}}`), so they bound the match to
# an unsubstituted \decl leak specifically and never a legitimate full name
# elsewhere: `declaration_tags` (paper-type.yaml) keeps the full name inline
# only in a table's declaration column or the Declarations appendix's own
# name column, both plain `\texttt{}`/`\textsf{}` cells with no surrounding
# brackets. When the leaked name reaches pdflatex still inside \mathsf's
# math-mode argument, `_` is TeX's subscript operator, consumed rather than
# drawn as a glyph, and pdftotext's -layout column heuristic then scatters
# stray spaces through the remaining run at points that do not line up with
# word or underscore boundaries — confirmed empirically against the unfixed
# caption: `[Ceiling.trustSurface_length_anti_snapshot]` (a name since
# renamed) extracts as
# `[Ceiling.trustSurfacel engtha ntis napshot]`. The character class below
# tolerates one such stray space after any letter/digit/underscore or the
# name's dot, which a short substituted tag ([D24], no dot) never has.
UNSUBSTITUTED_TAG_RE = re.compile(
    r"\[[A-Za-z](?:\s?[A-Za-z0-9_])*\s?\.(?:\s?[A-Za-z0-9_.])*\]")
RAW_MACRO_RE = re.compile(r"\\(?:claim|decl|mathsf)\{[^}]*\}")
OVERFULL_HBOX_RE = re.compile(
    r"Overfull \\hbox \((\d+(?:\.\d+)?)pt too wide\)[^\n]*? at lines (\d+)--(\d+)")
TABLE_ENV_RE = re.compile(r"\\(begin|end)\{(tabular|longtable)\}")


def table_line_ranges(tex_text: str) -> list[tuple[int, int]]:
    """(first, last) 1-indexed line of every tabular/longtable environment
    in the kept .tex, nesting-aware (a table body can itself contain a
    nested tabular, e.g. a multi-line cell)."""
    ranges: list[tuple[int, int]] = []
    depth = 0
    start = None
    for lineno, line in enumerate(tex_text.splitlines(), start=1):
        for kind, _env in TABLE_ENV_RE.findall(line):
            if kind == "begin":
                if depth == 0:
                    start = lineno
                depth += 1
            else:
                depth -= 1
                if depth == 0 and start is not None:
                    ranges.append((start, lineno))
                    start = None
    return ranges


def render_log(tex_dir: Path) -> str:
    """Quarto's own render discards pdflatex's .log (only the .tex survives
    `keep-tex: true`), so re-run pdflatex/bibtex directly on the kept .tex
    in a scratch copy to get a real one, exactly enough passes for
    cross-references and the bibliography to settle."""
    work = Path(tempfile.mkdtemp(prefix="check-tags-pdf-"))
    try:
        for name in ("index.tex", "references.bib"):
            src = tex_dir / name
            if src.is_file():
                shutil.copy(src, work / name)
        # The figures the model section \input's, alongside index.tex.
        for fig in tex_dir.parent.parent.glob("fig-*.tex"):
            shutil.copy(fig, work / fig.name)

        def pdflatex() -> subprocess.CompletedProcess:
            return subprocess.run(
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "index.tex"],
                cwd=work, capture_output=True, text=True, encoding="utf-8", errors="replace")

        pdflatex()
        subprocess.run(["bibtex", "index"], cwd=work, capture_output=True, text=True, encoding="utf-8", errors="replace")
        pdflatex()
        pdflatex()
        log_path = work / "index.log"
        return log_path.read_text(encoding="utf-8", errors="replace") if log_path.is_file() else ""
    finally:
        shutil.rmtree(work, ignore_errors=True)


def check_pdf(paper: Path) -> int:
    """RED at 392dd5f for reason (a): the PDF build ran `_table-filter.lua`
    before `_claim-filter.lua`, so a table cell's `\\claim`/`\\decl` Math
    node was serialized to raw LaTeX before the claim filter ever saw it,
    leaving the full Lean name (not the short tag) sitting in the cell.
    Fails for (a) unsubstituted tags or raw macro text in the rendered
    PDF's visible text, or (b) an Overfull \\hbox over 5pt whose line range
    falls inside a tabular/longtable in the kept .tex. RED at 0b652cb for
    reason (a) too, on a second defect: a raw-LaTeX figure caption
    (_03-grammar.qmd's fig-interval) sits inside a `{=latex}` block, which
    Pandoc passes straight through as opaque text — never walked as a Math
    AST node — so `_claim-filter.lua`'s substitution never sees its
    `\\decl{<name>}` calls, and they reach pdflatex unsubstituted. There
    the full name sits inside \\mathsf, still in math mode, so `_` is
    consumed as TeX's subscript operator rather than drawn as a glyph,
    and pdftotext's -layout column heuristic scatters stray spaces
    through what remains — `UNSUBSTITUTED_TAG_RE` tolerates exactly that.
    """
    pdf = paper / "_output" / "index.pdf"
    tex_dir = paper / "_output" / "_tex"

    r = subprocess.run(["quarto", "render", ".", "--to", "pdf"],
                        cwd=paper, capture_output=True, text=True, encoding="utf-8", errors="replace")
    print(f"quarto render --to pdf EXIT={r.returncode}")
    if r.returncode != 0:
        print(r.stdout)
        print(r.stderr)
        print("\nFAIL: the render itself failed")
        return 1
    if not pdf.is_file():
        print(f"FAIL: {pdf} was not produced")
        return 1

    pt = subprocess.run(["pdftotext", "-layout", str(pdf), "-"],
                         capture_output=True, text=True, encoding="utf-8", errors="replace")
    if pt.returncode != 0:
        print(f"FATAL: pdftotext failed\n{pt.stderr}")
        return 1
    text = pt.stdout

    unsubstituted = UNSUBSTITUTED_TAG_RE.findall(text)
    raw_macros = RAW_MACRO_RE.findall(text)
    print(f"(a) unsubstituted [Namespace.name] tags in the rendered text: "
          f"{len(unsubstituted)} {unsubstituted[:5]}")
    print(f"(a) raw macro text in the rendered text: "
          f"{len(raw_macros)} {raw_macros[:5]}")

    tex_text = (tex_dir / "index.tex").read_text(encoding="utf-8")
    ranges = table_line_ranges(tex_text)
    log = render_log(tex_dir)
    tall_in_table = []
    for m in OVERFULL_HBOX_RE.finditer(log):
        pts, a, b = float(m.group(1)), int(m.group(2)), int(m.group(3))
        if pts > 5.0 and any(a >= lo and b <= hi for lo, hi in ranges):
            tall_in_table.append((pts, a, b))
    print(f"(b) table/longtable line ranges in the kept .tex: {len(ranges)}")
    print(f"(b) Overfull \\hbox over 5pt inside one of them: "
          f"{len(tall_in_table)} {tall_in_table[:10]}")

    problems = []
    if unsubstituted:
        problems.append(f"(a) unsubstituted tag(s) leaked into the PDF: {unsubstituted}")
    if raw_macros:
        problems.append(f"(a) raw macro text leaked into the PDF: {raw_macros}")
    if tall_in_table:
        problems.append(f"(b) {len(tall_in_table)} Overfull \\hbox(es) over 5pt "
                        f"inside a table, e.g. {tall_in_table[:10]}")

    if problems:
        print("\nFAIL")
        for p in problems:
            print(f"  {p}")
        return 1
    print("\nOK: no unsubstituted tag or raw macro text, and no table "
          "Overfull \\hbox over 5pt.")
    return 0


# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("check", choices=("order", "links", "move", "break", "unbacked",
                                      "filebacked", "pdf"))
    p.add_argument("--paper-dir", default=None,
                   help="default: the directory this script's parent lives in")
    p.add_argument("--site-dir", default="_site",
                   help="render output directory (default: _site)")
    p.add_argument("--section", default="_03-grammar.qmd",
                   help="section file the move and break checks edit")
    args = p.parse_args(argv)

    script_dir = Path(__file__).resolve().parent
    paper = Path(args.paper_dir).resolve() if args.paper_dir else script_dir.parent
    site = paper / args.site_dir / "index.html"

    if args.check == "order":
        return check_order(site)
    if args.check == "links":
        return check_links(site)
    if args.check == "move":
        return check_move(paper, args.section, args.site_dir)
    if args.check == "unbacked":
        return check_unbacked(paper, args.section)
    if args.check == "filebacked":
        return check_filebacked(paper, args.section)
    if args.check == "pdf":
        return check_pdf(paper)
    return check_break(paper, args.section, args.site_dir)


if __name__ == "__main__":
    sys.exit(main())
