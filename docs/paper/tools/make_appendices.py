#!/usr/bin/env python3
r"""make_appendices.py — build the reviewer's guide and declarations appendix
from the paper's claim markers.

WHAT THIS GENERATES (two files, both stamped GENERATED — DO NOT EDIT):

  - _18-appendix-reviewers-guide.qmd — one row per CLAIM: one row per
    claim-marker OCCURRENCE (not per distinct obligation id — the
    same id may mark several paragraphs), in document order. Columns:
    claim tag (a, b, c, ... z, aa, ab, ...), obligation id, section,
    the grade in the reader's words, and its backing.

  - _17-appendix-declarations.qmd — one row per DISTINCT Lean declaration
    name named in any marker's `via:` list, in order of first use across
    the whole paper. Columns: D-tag (D1, D2, ...), a one-line statement
    (filled from the declaration's own doc-comment when one exists, left
    empty otherwise — the script reports which), the module-qualified
    name, and its `path:line` (found by grepping the Lean tree). A name
    that does not resolve anywhere in the tree is listed separately under
    "Unresolved" rather than silently dropped.

SOURCE OF TRUTH: the `<!-- obl:... -->` HTML-comment markers already
present in every section file — never hand-edit the two outputs above;
regenerate instead. The four grades below and the D-tag numbering follow
a ruling recorded in the project's own record, which does not ship with
this repository — this script stands on its own and does not read it.

SELF-CONTAINMENT: this script reads nothing outside `docs/paper/` (for
markers and includes) and the Lean source tree (for declaration
locations). It does NOT read the project's own record — that is a
separate repository that does not ship with this one, and a generator
that shipped with the paper but depended on it would silently break for
anyone who clones only this repository.

MARKER GRAMMAR
--------------
Two shapes appear in the section files, one marker per line:

    <!-- obl:<id> status:<s> target:<t> [via:<text>] -->
    <!-- obl:<id> final:<grade> [via:<text>] -->

    MARKER_RE = re.compile(
        r"<!--\s*obl:(?P<id>[A-Za-z0-9_-]+)\s+"
        r"(?:status:(?P<status>\S+)\s+target:(?P<target>\S+)"
        r"(?:\s+via:(?P<via_st>[^>]*?))?"
        r"|final:(?P<final>\S+)(?:\s+via:(?P<via_fin>[^>]*?))?)"
        r"\s*-->"
    )

This EXTENDS a precedent `MARKER_RE` kept in step with this one (read as
precedent, not imported — that regex lives in a sibling location this
script does not depend on) by one alternative: that regex captures a
trailing `via:` only after a `status:`/`target:` pair, never after
`final:`. The marker grammar's own ruling says a `final:` marker MAY
carry `via:`, confirmed at the model's merge to master — and real
markers on this branch use exactly that form, e.g. `_02-model.qmd:62`:
`<!-- obl:model-closure final:proved/machine via:Ceiling.distance,
... -->`. Verified empirically (2026-09-10): the precedent regex fails
to match that line at all (`re.search` returns `None` against it) — so
today it silently drops every `final:...via:...` marker's via list
rather than flagging it. That gap has been reported for fixing where
that regex lives; it is out of this script's surface to fix (that code
is not in this repository at all). This generator's regex does not
touch the status/target branch — only widens the final: branch to admit
the same optional trailing `via:` the status/target branch already had.

ANCHOR CONVENTION (for a later prose-retrofit pass — this script
touches no section file's prose; it only reads the markers already there)
------------------------------------------------------------------------
  - Each marked paragraph is assumed to end with `\claim{tag}` — invoked
    inside math, i.e. literally `...text.$\claim{tag}$`, matching how the
    existing `\lean{...}` macro is used (see MACRO MECHANISM below) — and
    to carry a `{#p-<tag>}` anchor on the paragraph, where `tag` is this
    script's own claim-tag column for that marker occurrence.
  - Wherever a Lean declaration name is itself the content — a displayed
    law, a theorem display, a table's declaration column, a figure
    caption's declaration list — it is followed by `\decl{Dn}`, `Dn`
    being that name's tag in the generated Declarations appendix.

MACRO MECHANISM (see index.qmd for the macro definitions)
----------------------------------------------------------------------
`\claim` and `\decl` are plain `\newcommand` MATH macros, defined bare in
index.qmd beside the existing `\newcommand{\lean}[1]{\textsf{#1}}` —
      \newcommand{\claim}[1]{{}^{\color{gray}\mathsf{#1}}}
      \newcommand{\decl}[1]{{}^{[\mathsf{#1}]}}
and, like `\lean`, invoked only inside `$...$`. Verified empirically
(throwaway render): a bare macro invocation OUTSIDE math is
silently dropped by Pandoc's markdown reader — `\lean{Foo.bar}` written
bare in prose vanishes entirely from every output format, which is why
every existing use in the section files wraps it in `$...$`, and why
`\claim`/`\decl` must be used the same way.

A KaTeX math macro alone cannot produce a real `<a href>` in HTML (KaTeX
has no supported `\href` without an explicit "trust" opt-in this project
does not set), and the ruling's hyperlink requirement is itself HTML-
scoped ("Hyperlinked in HTML..."). So HTML needs a Lua filter
(`_claim-filter.lua`, registered under `format.html.filters` in
`_quarto.yml`) to turn each occurrence into `<sup class="claim">`/
`<sup class="decl">` with a real link. The PDF path needs no filter: the
plain expanded math already compiles correctly in pdflatex (verified
with a throwaway `quarto render --to pdf`) — `\color`, `\mathsf` are
genuine KaTeX- and LaTeX-safe primitives, unlike `\textsuperscript`
(not a KaTeX primitive at all; an earlier attempt using it silently
mis-rendered under KaTeX, which is why the macro body uses `{}^{...}`
instead).

One consequence worth documenting: Pandoc's texmath reader pre-expands a
document's bare `\newcommand` definitions into every math span AT PARSE
TIME, before any Lua filter ever sees the AST — so `_claim-filter.lua`
cannot match the literal text "\claim{tag}"; it has to match what the
macro body expands TO (`{}^{\color{gray}\mathsf{tag}}`). The filter and
this script's `CLAIM_MACRO`/`DECL_MACRO` constants below must therefore
stay in lock-step with `_claim-filter.lua`'s two match patterns; if one
changes, the other breaks silently (no exception, just no HTML link) —
there is no evaluator for that coupling beyond re-running the render
check below after touching either file.

USAGE
-----
    python3 docs/paper/tools/make_appendices.py [--paper-dir DIR] [--lean-dir DIR] [--check]

    --paper-dir  default: the directory this script's parent lives in
                 (docs/paper), robust to being invoked from anywhere.
    --lean-dir   default: two levels up from --paper-dir (the repository
                 root, where Core.lean etc. live).
    --check      exit 1 if regenerating would change either output file
                 on disk, without writing (for use as a pre-merge check);
                 exit 0 and print nothing further otherwise.

Idempotent: no timestamps or other non-deterministic content are
embedded, so running this script twice against unchanged input produces
byte-identical output both times.
"""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path

# ---------------------------------------------------------------------------
# Marker grammar — see the module docstring's "MARKER GRAMMAR" section.
# ---------------------------------------------------------------------------

MARKER_RE = re.compile(
    r"<!--\s*obl:(?P<id>[A-Za-z0-9_-]+)\s+"
    r"(?:status:(?P<status>\S+)\s+target:(?P<target>\S+)"
    r"(?:\s+via:(?P<via_st>[^>]*?))?"
    r"|final:(?P<final>\S+)(?:\s+via:(?P<via_fin>[^>]*?))?)"
    r"\s*-->"
)

INCLUDE_RE = re.compile(r"\{\{<\s*include\s+(\S+)\s*>\}\}")

# Same root-namespace list kept in step with a sibling LEAN_ROOTS
# (read there as precedent; not imported — that code lives in a sibling
# location this script does not depend on).
LEAN_ROOTS = ("EonEalm", "Ceiling", "Instance", "Witness", "Core", "Effective", "TrichotomyComp")
LEAN_NAME_RE = re.compile(
    r"\b(?:" + "|".join(LEAN_ROOTS) + r")(?:\.[A-Za-z_][A-Za-z0-9_']*)*\b"
)

DECL_KEYWORDS = ("theorem", "def", "structure", "abbrev", "inductive", "axiom")
# Declaration modifiers may precede the keyword (`noncomputable def`,
# `protected def`, `private def`); a structure FIELD or a module name is
# not a declaration line and deliberately does not resolve.
DECL_MODIFIERS = ("noncomputable", "protected", "private")
DECL_LINE_RE = re.compile(
    r"^\s*(?:(?:" + "|".join(DECL_MODIFIERS) + r")\s+)*"
    r"(?:" + "|".join(DECL_KEYWORDS) + r")\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
DOC_COMMENT_RE = re.compile(r"/--(.*?)-/", re.DOTALL)
# Any block-comment opener: `/--` (doc comment), `/-!` (module doc), `/-`
# (plain comment). Only the first kind documents the declaration below it.
COMMENT_OPENER_RE = re.compile(r"/-[-!]?")
BIB_KEY_RE = re.compile(r"^@\w+\{\s*([^,\s]+)\s*,", re.MULTILINE)

GENERATED_HEADER = (
    "<!-- GENERATED — DO NOT EDIT.\n"
    "     Regenerate with: python3 docs/paper/tools/make_appendices.py\n"
    "     Source: the claim markers in every section file index.qmd\n"
    "     includes (see that script's docstring for the marker regex and\n"
    "     the anchor convention the prose retrofit follows). -->\n"
)


# ---------------------------------------------------------------------------
# Markers
# ---------------------------------------------------------------------------

@dataclass
class Marker:
    obl_id: str
    file: Path
    line: int
    status: str | None
    target: str | None
    final: str | None
    via: str | None  # via_st or via_fin, whichever matched


def include_order(index_qmd: Path) -> list[Path]:
    """Section files in the order index.qmd includes them, index.qmd first
    (its own abstract carries markers too — see module docstring)."""
    paper_dir = index_qmd.parent
    files = [index_qmd]
    text = index_qmd.read_text(encoding="utf-8")
    for m in INCLUDE_RE.finditer(text):
        files.append(paper_dir / m.group(1))
    return files


def extract_markers(files: list[Path]) -> tuple[list[Marker], dict[Path, int]]:
    """Returns (markers in document order, {file: line-count-of-file})."""
    markers: list[Marker] = []
    per_file_lines: dict[Path, int] = {}
    for f in files:
        if not f.is_file():
            per_file_lines[f] = 0
            continue
        lines = f.read_text(encoding="utf-8").splitlines()
        per_file_lines[f] = len(lines)
        for lineno, line in enumerate(lines, start=1):
            for m in MARKER_RE.finditer(line):
                via = m.group("via_st") if m.group("via_st") is not None else m.group("via_fin")
                markers.append(Marker(
                    m.group("id"), f, lineno,
                    m.group("status"), m.group("target"), m.group("final"),
                    via.strip() if via else None,
                ))
    return markers, per_file_lines


# ---------------------------------------------------------------------------
# Anchor convention check — see _claim-filter.lua and index.qmd: \claim{...}
# and \decl{...} must be the ENTIRE content of their own $...$ span, never
# mixed with other math in the same span. The filter's match pattern is
# anchored (matches only a span whose entire expanded text is one macro
# invocation); a span that mixes the macro with other content renders with
# no error and no link — see MARKER GRAMMAR / MACRO MECHANISM in this
# module's docstring. This is the machine check for that convention.
# ---------------------------------------------------------------------------

MATH_SPAN_RE = re.compile(r"\$([^$\n]*?)\$")
CLAIM_OR_DECL_RE = re.compile(r"\\(?:claim|decl)\{[^}]*\}")
ANCHORED_CLAIM_OR_DECL_RE = re.compile(r"^\\(?:claim|decl)\{[^}]*\}$")
HTML_COMMENT_RE = re.compile(r"<!--.*?-->", re.DOTALL)


def strip_html_comments(text: str) -> str:
    """Blank out HTML comments (never rendered, so an example span inside
    one — such as this script's own docstring illustrations — isn't a
    real anchor violation), preserving line count so line numbers below
    stay accurate."""
    return HTML_COMMENT_RE.sub(lambda m: "\n" * m.group(0).count("\n"), text)


def find_anchor_violations(files: list[Path]) -> list[tuple[Path, int, str]]:
    """Returns (file, line, offending-span) for every $...$ span that
    contains \\claim{...} or \\decl{...} alongside other math content."""
    hits: list[tuple[Path, int, str]] = []
    for f in files:
        if not f.is_file():
            continue
        text = strip_html_comments(f.read_text(encoding="utf-8"))
        for lineno, line in enumerate(text.splitlines(), start=1):
            for m in MATH_SPAN_RE.finditer(line):
                span = m.group(1)
                if CLAIM_OR_DECL_RE.search(span) and not ANCHORED_CLAIM_OR_DECL_RE.match(span):
                    hits.append((f, lineno, m.group(0)))
    return hits


def claim_tags():
    """a, b, c, ... z, aa, ab, ... (spreadsheet-column style, lowercase)."""
    n = 1
    while True:
        s = ""
        k = n
        while k > 0:
            k, r = divmod(k - 1, 26)
            s = chr(97 + r) + s
        yield s
        n += 1


def section_label(f: Path) -> str:
    """A filename-derived label — deliberately not read from the
    project's own record (see SELF-CONTAINMENT in the module docstring):
    'index.qmd' -> 'abstract', '_01-introduction.qmd' -> 'introduction',
    etc."""
    stem = f.stem
    if stem == "index":
        return "abstract"
    m = re.match(r"^_\d+-(.+)$", stem)
    return m.group(1).replace("-", " ") if m else stem


# ---------------------------------------------------------------------------
# Grading — see drafting_methodology.reviewers_guide's four grades.
# ---------------------------------------------------------------------------

@dataclass
class GradeResult:
    words: str
    kind: str  # "machine" | "cited" | "directive" | "reader" | "pending" | "unrecognized"
    problem: str | None = None  # set when the marker's grade needed a judgment call


def grade_marker(m: Marker) -> GradeResult:
    if m.final is not None:
        base, _, sub = m.final.partition("/")
        if base == "proved" and sub == "machine":
            return GradeResult("proved by machine", "machine")
        if base == "proved" and sub == "reader":
            return GradeResult("reasoned in the text", "reader")
        if base == "cited":
            return GradeResult("cited at source", "cited")
        if base == "directive":
            return GradeResult("stated on the authors' authority", "directive")
        return GradeResult(f"UNRECOGNIZED final:{m.final}", "unrecognized",
                            problem=f"final:{m.final} matches none of the four known grades")
    # Not yet final. INTERPRETIVE CALL:
    # a bare `status:cited` is graded as already-cited (the marker's
    # CURRENT state says so); `target:cited` alone (status still
    # dispatchable) is graded "pending" — the target is an aspiration, not
    # yet true, and grading it as resolved would overclaim a backing that
    # is not there yet, which is exactly the kind of claim this appendix
    # exists to prevent.
    if m.status == "cited":
        return GradeResult("cited at source", "cited")
    if m.status == "dispatchable":
        return GradeResult("pending", "pending")
    return GradeResult(f"pending ({m.status}→{m.target})", "pending",
                        problem=f"unrecognized non-final status {m.status!r}")


# ---------------------------------------------------------------------------
# Lean declaration index + resolution
# ---------------------------------------------------------------------------

@dataclass
class DeclHit:
    path: Path  # relative to lean_dir
    line: int


def build_decl_index(lean_dir: Path) -> dict[str, list[DeclHit]]:
    index: dict[str, list[DeclHit]] = {}
    for path in sorted(lean_dir.rglob("*.lean")):
        rel = path.relative_to(lean_dir)
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
        for i, line in enumerate(lines, start=1):
            m = DECL_LINE_RE.match(line)
            if m:
                index.setdefault(m.group(1), []).append(DeclHit(rel, i))
    return index


# Lean doc-comments quote the source's own mathematical unicode (∧, ¬, →,
# σ, ξ, ...) freely. This document's PDF path (pdflatex, no inputenc/
# unicode-math package — see _preamble.tex) cannot typeset most of that:
# verified empirically with `\texttt{gate ∧}` from a real
# extracted docstring, which fails pdflatex with "Unicode character ∧
# (U+2227) not set up for use with LaTeX". The rest of the paper never
# hits this because every such symbol is always spelled through a LaTeX
# math macro (inside $...$), never pasted as a raw code-span character —
# exactly the discipline auto-filled statement text does NOT get, since
# it is copied verbatim from Lean source. So: accept an extracted
# sentence only if it stays inside plain ASCII plus the handful of
# typographic marks (em/en dash, curly quotes, ellipsis) already used
# safely elsewhere in this paper's own prose; otherwise leave the
# statement empty rather than risk a PDF that fails to build.
_PDF_SAFE_EXTRA = set("—–‘’“”…")


def is_pdf_safe_text(text: str) -> bool:
    return all(ord(ch) < 128 or ch in _PDF_SAFE_EXTRA for ch in text)


# A Lean doc-comment is free to reference this project's own record the
# way this script's own comments once did (see the module docstring's
# SOURCE OF TRUTH / SELF-CONTAINMENT paragraphs) — that reference must
# not leak, verbatim, into a reviewer-facing appendix just because the
# sentence around it happened to be otherwise quotable: a record path,
# or a bare id in that record's own numbering scheme. This is the same
# check this repository's own release process runs over this script's
# prose (see the module docstring); the words below are the pattern
# being screened for, not a description of anything — a filter's own
# data, not process vocabulary about how this script was written.
_CONTENT_NET_RE = re.compile(
    r"IBC|dispatch|worktree|seat|composer|deposit|obligation marker|"
    r"reconcile|orchestrat|maintainer|architect|auditor|grammar-syntax|"
    r"\bX\d+\b|\bQ\d+\b|\bG\d+\b|ledger|scratch|campaign|the head",
    re.IGNORECASE,
)


def is_content_safe_text(text: str) -> bool:
    return not _CONTENT_NET_RE.search(text)


def first_sentence(text: str) -> str:
    """Cut at the first sentence-ending punctuation followed by whitespace
    that is NOT inside a backtick span — a Lean name wrapped across a line
    break (`Core.Corollaries. hasChecker_trivial`) would otherwise be cut
    mid-span, leaving an unbalanced backtick in the table cell."""
    for m in re.finditer(r"(?<=[.!?])\s", text):
        if text.count("`", 0, m.start()) % 2 == 0:
            return text[:m.start()]
    return text


def is_table_safe_text(text: str) -> bool:
    """A statement lands in one cell of a pipe table: an unbalanced
    backtick opens a code span that swallows the row's pipes, and a
    literal pipe splits the cell — either ends the table in Pandoc's
    HTML output (observed: every row after it vanished)."""
    return text.count("`") % 2 == 0 and "|" not in text


def extract_docstring_first_sentence(lean_dir: Path, hit: DeclHit) -> tuple[str | None, str]:
    """Look immediately above the declaration line for a /-- ... -/ doc
    comment (skipping blank lines and @[attribute] lines in between);
    return (sentence_or_None, reason), reason one of "docstring" (a safe
    sentence was found), "no-docstring", "unsafe" (found one but it
    isn't PDF-safe — see _PDF_SAFE_EXTRA above — or not table-safe — see
    is_table_safe_text), or "content-unsafe" (safe, but the sentence
    itself carries this project's own record vocabulary — see
    _CONTENT_NET_RE above)."""
    lines = (lean_dir / hit.path).read_text(encoding="utf-8", errors="replace").splitlines()
    i = hit.line - 2  # 0-indexed line just above the declaration
    while i >= 0 and (lines[i].strip() == "" or lines[i].strip().startswith("@[")):
        i -= 1
    if i < 0 or not lines[i].rstrip().endswith("-/"):
        return None, "no-docstring"
    # Walk upward to the opener of THIS block — the nearest opener of any
    # kind, so a `/-!` module block or a plain `/-` comment sitting right
    # above the declaration is recognised as not-a-docstring rather than
    # climbed past to some earlier declaration's `/--` (observed: a
    # theorem below a `/-! ## ... -/` block was given its predecessor's
    # docstring).
    j = i
    while j >= 0 and not COMMENT_OPENER_RE.search(lines[j]):
        j -= 1
    if j < 0:
        return None, "no-docstring"
    openers = COMMENT_OPENER_RE.findall(lines[j])
    if openers[-1] != "/--":
        return None, "no-docstring"
    block = "\n".join(lines[j:i + 1])
    m = DOC_COMMENT_RE.search(block)
    if not m:
        return None, "no-docstring"
    text = " ".join(m.group(1).split())
    if not text:
        return None, "no-docstring"
    sentence = first_sentence(text)
    if not is_pdf_safe_text(sentence) or not is_table_safe_text(sentence):
        return None, "unsafe"
    if not is_content_safe_text(sentence):
        return None, "content-unsafe"
    return sentence, "docstring"


def resolve_name(name: str, decl_index: dict[str, list[DeclHit]]) -> tuple[DeclHit | None, str]:
    """Try the full dotted name, then progressively strip leading
    namespace segments (Lean declares 'distance' inside 'namespace
    Ceiling ... end Ceiling', not as 'Ceiling.distance' on the decl line
    itself). Returns (hit_or_None, diagnostic)."""
    parts = name.split(".")
    root = parts[0] if len(parts) > 1 else None
    for i in range(len(parts)):
        candidate = ".".join(parts[i:])
        hits = decl_index.get(candidate)
        if not hits:
            continue
        if len(hits) == 1:
            return hits[0], candidate
        # Multiple declarations share this tail — disambiguate by whether
        # the hit's file path is consistent with the name's own root
        # namespace (e.g. "Ceiling.distance" should live under Ceiling/
        # or Ceiling.lean).
        if root:
            filtered = [h for h in hits if h.path.parts[0] in (root, f"{root}.lean")]
            if len(filtered) == 1:
                return filtered[0], candidate
        locs = "; ".join(f"{h.path}:{h.line}" for h in hits)
        return None, f"AMBIGUOUS ({len(hits)} declarations named {candidate!r}): {locs}"
    return None, "NOT FOUND in the Lean tree"


# ---------------------------------------------------------------------------
# Backing extraction
# ---------------------------------------------------------------------------

def lean_names_in(via: str) -> list[str]:
    seen: list[str] = []
    for m in LEAN_NAME_RE.finditer(via):
        if m.group(0) not in seen:
            seen.append(m.group(0))
    return seen


def load_bib_keys(bib_path: Path) -> set[str]:
    if not bib_path.is_file():
        return set()
    return set(BIB_KEY_RE.findall(bib_path.read_text(encoding="utf-8")))


def citation_keys_in(via: str, bib_keys: set[str]) -> list[str]:
    """Citation keys are free-form prose in `via:` ("citation register
    (key1, key2, ... read at source DATE)") — extract by intersecting
    comma/space/paren-separated tokens against the known bib key set,
    preserving the order they appear in the via text."""
    seen: list[str] = []
    for tok in re.findall(r"[A-Za-z0-9][A-Za-z0-9_-]*", via):
        if tok in bib_keys and tok not in seen:
            seen.append(tok)
    return seen


# ---------------------------------------------------------------------------
# Row building
# ---------------------------------------------------------------------------

@dataclass
class GuideRow:
    tag: str
    obl_id: str
    section: str
    grade: GradeResult
    backing_cell: str
    backing_problem: str | None = None


@dataclass
class DeclRow:
    tag: str
    name: str
    statement: str
    statement_source: str  # "docstring" | "no-docstring" | "unsafe" | "content-unsafe" | "empty" (unresolved name)
    hit: DeclHit | None


def build_rows(markers: list[Marker], bib_keys: set[str], decl_index: dict[str, list[DeclHit]],
                lean_dir: Path):
    tags = claim_tags()
    guide_rows: list[GuideRow] = []
    decl_order: dict[str, str] = {}  # name -> Dn, in order of first use
    decl_rows: list[DeclRow] = []
    unresolved: list[tuple[str, str]] = []  # (name, diagnostic)
    decl_tag_n = 0

    for m in markers:
        tag = next(tags)
        g = grade_marker(m)
        backing_cell = "—"  # em dash
        backing_problem = None
        if g.kind == "machine":
            names = lean_names_in(m.via) if m.via else []
            if not names:
                backing_problem = "final:proved/machine with no via: (or via: carries no Lean name)"
                backing_cell = ""
            else:
                cell_parts = []
                for name in names:
                    if name not in decl_order:
                        decl_tag_n += 1
                        dtag = f"D{decl_tag_n}"
                        decl_order[name] = dtag
                        hit, diag = resolve_name(name, decl_index)
                        if hit is None:
                            unresolved.append((name, diag))
                            decl_rows.append(DeclRow(dtag, name, "", "empty", None))
                        else:
                            stmt, reason = extract_docstring_first_sentence(lean_dir, hit)
                            decl_rows.append(DeclRow(dtag, name, stmt or "", reason, hit))
                    cell_parts.append(f"$\\decl{{{decl_order[name]}}}$")
                backing_cell = ", ".join(cell_parts)
        elif g.kind == "cited":
            keys = citation_keys_in(m.via, bib_keys) if m.via else []
            if not keys:
                backing_problem = "cited grade with no recognized citation key in via:"
                backing_cell = ""
            else:
                backing_cell = "[" + "; ".join(f"@{k}" for k in keys) + "]"
        # directive / reader / pending / unrecognized: em dash, already set.

        guide_rows.append(GuideRow(tag, m.obl_id, section_label(m.file), g, backing_cell, backing_problem))

    return guide_rows, decl_rows, unresolved


# ---------------------------------------------------------------------------
# Rendering
# ---------------------------------------------------------------------------

def escape_pipe(s: str) -> str:
    return s.replace("|", "\\|")


def render_guide(guide_rows: list[GuideRow]) -> str:
    out = [GENERATED_HEADER]
    out.append(
        "\n# Appendix: Reviewer's Guide {#sec-appendix-reviewers-guide .unnumbered}\n\n"
        "See for yourself. Every claim in the body carries a superscript "
        "tag pointing at its row here: the grade it was given, in the "
        "reader's own words, and what backs it — a declaration in the "
        "Declarations appendix, a citation, or the authors' say-so, named "
        "plainly rather than folded into prose. Check that the grade is "
        "right; that is the one thing this table asks a reviewer to "
        "judge.\n\n"
    )
    out.append("| Claim | Obligation | Section | Grade | Backing |\n")
    out.append("|:---|:---|:---|:---|:---|\n")
    for r in guide_rows:
        tag_cell = f"[{r.tag}](#p-{r.tag}){{#rg-{r.tag}}}"
        out.append(
            f"| {tag_cell} | {escape_pipe(r.obl_id)} | {escape_pipe(r.section)} "
            f"| {r.grade.words} | {r.backing_cell if r.backing_cell else '—'} |\n"
        )
    out.append(
        "\n: One row per claim, in the order it appears in the body. "
        "{#tbl-reviewers-guide}\n"
    )
    return "".join(out)


def render_declarations(decl_rows: list[DeclRow], unresolved: list[tuple[str, str]]) -> str:
    out = [GENERATED_HEADER]
    out.append(
        "\n# Appendix: Declarations {#sec-appendix-declarations .unnumbered}\n\n"
        "Every Lean declaration a `\\decl{Dn}` tag in the body points to, "
        "in order of first use. The statement column is filled from the "
        "declaration's own doc-comment where one exists; where it is "
        "empty, none was found and it is left for the drafter.\n\n"
    )
    out.append("| Tag | Statement | Name | File |\n")
    out.append("|:----|:----------|:-----|:-----|\n")
    for r in decl_rows:
        tag_cell = f"[{r.tag}]{{#decl-{r.tag}}}"
        name_cell = f"`{escape_pipe(r.name)}`"
        if r.hit is None:
            file_cell = "*(unresolved — see below)*"
        else:
            # Two levels up from docs/paper/ (this file's own directory) is
            # the repository root, where the Lean tree lives.
            rel = r.hit.path.as_posix()
            file_cell = f"[`{escape_pipe(rel)}:{r.hit.line}`](../../{rel}#L{r.hit.line})"
        out.append(f"| {tag_cell} | {escape_pipe(r.statement)} | {name_cell} | {file_cell} |\n")
    out.append(
        "\n: Each `\\decl` tag, its declaration, and where it lives. "
        "{#tbl-declarations}\n"
    )
    if unresolved:
        out.append("\n## Unresolved\n\n")
        keywords = ", ".join(f"`{k}`" for k in DECL_KEYWORDS)
        out.append(
            "Named in a marker's `via:` but not found under any of "
            f"{keywords} in the Lean tree — the retrofit or the marker "
            "itself needs a look.\n\n"
        )
        for name, diag in unresolved:
            out.append(f"- `{name}` — {diag}\n")
    return "".join(out)


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

def build_argparser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--paper-dir", default=None)
    p.add_argument("--lean-dir", default=None)
    p.add_argument("--check", action="store_true",
                    help="exit 1 if regenerating would change either output file; write nothing")
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_argparser().parse_args(argv)
    script_dir = Path(__file__).resolve().parent
    paper_dir = Path(args.paper_dir).resolve() if args.paper_dir else script_dir.parent
    lean_dir = Path(args.lean_dir).resolve() if args.lean_dir else paper_dir.parent.parent

    index_qmd = paper_dir / "index.qmd"
    if not index_qmd.is_file():
        print(f"FATAL: {index_qmd} not found", file=sys.stderr)
        return 2

    files = include_order(index_qmd)

    anchor_violations = find_anchor_violations(files)
    if anchor_violations:
        print("ANCHOR VIOLATION: \\claim{...}/\\decl{...} must be the entire "
              "content of its own $...$ span (see MACRO MECHANISM in this "
              "script's docstring and _claim-filter.lua):", file=sys.stderr)
        for f, lineno, span in anchor_violations:
            print(f"  {f.relative_to(paper_dir)}:{lineno}: {span}", file=sys.stderr)
        return 1

    markers, per_file_lines = extract_markers(files)
    bib_keys = load_bib_keys(paper_dir / "references.bib")
    decl_index = build_decl_index(lean_dir)

    guide_rows, decl_rows, unresolved = build_rows(markers, bib_keys, decl_index, lean_dir)

    guide_text = render_guide(guide_rows)
    decl_text = render_declarations(decl_rows, unresolved)

    guide_path = paper_dir / "_18-appendix-reviewers-guide.qmd"
    decl_path = paper_dir / "_17-appendix-declarations.qmd"

    if args.check:
        changed = []
        for path, text in ((guide_path, guide_text), (decl_path, decl_text)):
            existing = path.read_text(encoding="utf-8") if path.is_file() else None
            if existing != text:
                changed.append(str(path))
        if changed:
            print("STALE: regenerating would change: " + ", ".join(changed), file=sys.stderr)
            return 1
        print("OK: both generated files are current.")
        return 0

    guide_path.write_text(guide_text, encoding="utf-8")
    decl_path.write_text(decl_text, encoding="utf-8")

    print(f"markers found: {len(markers)}")
    for f in files:
        n = sum(1 for m in markers if m.file == f)
        print(f"  {f.relative_to(paper_dir)}: {n} marker(s), {per_file_lines.get(f, 0)} line(s)")
    print(f"distinct Lean names: {len(decl_rows)}")
    by_source: dict[str, int] = {}
    for r in decl_rows:
        by_source[r.statement_source] = by_source.get(r.statement_source, 0) + 1
    print(f"  statements: {dict(sorted(by_source.items()))}")
    unsafe = [r.name for r in decl_rows if r.statement_source == "unsafe"]
    if unsafe:
        print(f"  left empty as unsafe (non-ASCII math unicode, a pipe, or an unbalanced backtick): {unsafe}")
    content_unsafe = [r.name for r in decl_rows if r.statement_source == "content-unsafe"]
    if content_unsafe:
        print(f"  left empty as content-unsafe (docstring carries this project's own record vocabulary): {content_unsafe}")
    print(f"unresolved: {len(unresolved)}")
    problems = [r for r in guide_rows if r.backing_problem or r.grade.problem]
    if problems:
        print(f"rows needing a look ({len(problems)}):")
        for r in problems:
            reason = r.grade.problem or r.backing_problem
            print(f"  claim {r.tag} (obl:{r.obl_id}, {r.section}): {reason}")
    print(f"wrote {guide_path}")
    print(f"wrote {decl_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
