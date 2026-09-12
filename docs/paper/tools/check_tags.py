#!/usr/bin/env python3
r"""check_tags.py — acceptance checks for the paper's derived tag numbering.

The body writes `$\decl{<Lean name>}$` and `$\claim{<obligation id>}$`; the
render assigns the printed `[Dn]` and letter from position alone. Four
checks hold that machinery to its promise, each runnable on its own:

    python3 tools/check_tags.py order   # numbering follows first use
    python3 tools/check_tags.py links   # no superscript points at nothing
    python3 tools/check_tags.py move    # moving a paragraph renumbers it
    python3 tools/check_tags.py break   # a name that does not exist fails

`order` and `links` read an already-rendered `index.html`. `move` and
`break` edit a section file, re-render, assert, and put the file back
byte-for-byte — they are the expensive pair and each costs two renders.

Every check exits 0 when it holds and 1 when it does not, printing the
evidence either way.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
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


def split_blocks(text: str) -> list[str]:
    """Blank-line-separated blocks, blank lines kept with the block above."""
    return re.split(r"(?<=\n)\n+", text)


def pick_swap(blocks: list[str]) -> tuple[int, int] | None:
    """The first adjacent pair of plain tagged paragraphs."""
    def plain_tagged(b: str) -> bool:
        body = HTML_COMMENT_RE.sub("", b)
        if not CLAIM_TAG_RE.search(body):
            return False
        first = body.lstrip().split("\n", 1)[0]
        return not first.startswith(("#", "|", ":", ">", "$$", "!", "-"))

    for i in range(len(blocks) - 1):
        if plain_tagged(blocks[i]) and plain_tagged(blocks[i + 1]):
            return i, i + 1
    return None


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

        blocks = split_blocks(original)
        pair = pick_swap(blocks)
        if pair is None:
            print(f"FATAL: no adjacent pair of tagged paragraphs in {section}")
            return 1
        i, j = pair
        print(f"moving {section} block {j} above block {i}")
        print(f"  moved paragraph opens: "
              f"{HTML_COMMENT_RE.sub('', blocks[j]).strip()[:70]}...")
        blocks[i], blocks[j] = blocks[j], blocks[i]
        src.write_text("".join(blocks), encoding="utf-8")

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

        print("\nBEFORE the move")
        print(f"  declarations: {' '.join(t[5:] for t in before_decl)}")
        print(f"  claims:       {' '.join(t[3:] for t in before_claim)}")
        print("AFTER the move")
        print(f"  declarations: {' '.join(t[5:] for t in after_decl)}")
        print(f"  claims:       {' '.join(t[3:] for t in after_claim)}")

        problems = []
        if after_tags != before_tags:
            problems.append("the move changed a tag written in the source; "
                            "the numbering is not derived")
        if (after_decl, after_claim) == (before_decl, before_claim):
            problems.append("moving a paragraph changed no superscript; "
                            "either the move was a no-op or numbering is fixed")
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


# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("check", choices=("order", "links", "move", "break"))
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
    return check_break(paper, args.section, args.site_dir)


if __name__ == "__main__":
    sys.exit(main())
