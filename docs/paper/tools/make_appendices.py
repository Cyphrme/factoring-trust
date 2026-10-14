#!/usr/bin/env python3
r"""make_appendices.py — build the reviewer's guide from the paper's claim markers.

WHAT THIS GENERATES (four files, each stamped GENERATED — DO NOT EDIT):

  - reviewers-guide.md — the reviewer's guide, a Markdown file read in
    the repository or the unpacked supplementary archive, not in the PDF.
    Its links are relative to docs/paper/, so they open wherever the
    repository is unpacked. Three tables:

    Claims — one row per CLAIM: one row per claim-marker OCCURRENCE (not
    per distinct obligation id — the same id may mark several
    paragraphs), in document order. Columns: claim tag (a, b, c, ... z,
    aa, ab, ...), obligation id, section, the grade in the paper's own
    vocabulary, and its backing.

    Declarations — one row per DISTINCT Lean declaration name OR
    whole-file backing named in any marker's `via:` list, in order of
    first use across the whole paper. Columns: D-tag (D1, D2, ...), a
    one-line statement (filled from the declaration's own doc-comment, or
    a file's own module doc-comment, when one exists, left empty
    otherwise — the script reports which), the module-qualified name or
    file path, and its `path:line`, read from Lean's own index for a
    declaration (see DECLARATION INDEX below) or from the file itself
    (line 1) for a whole-file backing (see FILE BACKING below). A name
    the index does not carry, or a `.lean` path that does not exist or is
    outside every defaultTargets library, stops this script rather than
    reaching the page: a tag that points at something the reader cannot
    open is worse than no tag.

    How the results depend — one row per numbered result, its proof
    mode, what it rests on (a law's from the pinned `#rests_on`), where
    it sits in fig-venn, and whether `#flagship` pins its declarations.
    See DEPENDENCIES.

    Each row carries its tag as an HTML anchor (`claim-a`, `D12`), so a
    reader finds the row from the tag the PDF prints.

  - _tag-map.txt — what the render needs to do the same: which printed
    tag each obligation and each declaration name was given. Read by
    _claim-filter.lua; see NUMBERING below.

  - Evidence/SelfInstance.lean, in the Lean tree — the paper graded by
    its own model, at the artifact instance: one entry per claim, in the guide's
    order, its obligation id and grade, two theorems checked by
    kernel evaluation that each grade is `Evidence.classify`'s verdict
    on the claim, under a machine-only admission policy and under one
    that admits the reader's re-run of an argument (the instantiation
    is `Evidence/Grades.lean`), and the `verdict` theorem: the claims'
    tallies under both policies and whether they meet the provenance
    threshold and stand on their seeds, its literals and negations
    computed here and checked by the kernel. `lake build` checks it; rebuild after
    regenerating, since a stale file fails --check like any output.

  - _variables.yml — the numbers of that `verdict` theorem (the claim
    count, the anonymous count, and both tallies), which the prose reads
    by `{{< var selfverdict.* >}}`, so the sentence reporting the theorem
    cannot drift from it. Quarto's `include` is block-level and cannot
    place a number inside a sentence; `var` can.

SOURCE OF TRUTH: the `<!-- obl:... -->` HTML-comment markers and the
`\claim`/`\decl` tags already present in every section file — never
hand-edit the four outputs above; regenerate instead. The four grades
are fixed by editorial policy, not by this script; do not change them
here.

NUMBERING
---------
Nothing in the body carries a number. A paragraph is tagged
`$\claim{<obligation id>}$` and a declaration is cited
`$\decl{<fully qualified Lean name>}$`; which letter and which `[Dn]`
those print as is decided here, by position, and written to
`_tag-map.txt` for the filter to read. Letters follow the markers in
document order; numbers follow the declarations in order of first use,
the body first and then the guide's own backing column, which is where
a declaration named only in a marker is first shown to a reader. Both
appendices are emitted in those orders, so "in order of first use" holds
because that order is what assigned the tags — and moving a paragraph
renumbers everything it should, with no edit to any tag.

A `\claim` pairs with a marker carrying its id IN ITS OWN FILE: an
obligation can be marked in the abstract and again in the section that
argues it. One that pairs with no marker stops this script, and so does
a `\decl` naming a declaration Lean does not know.

SELF-CONTAINMENT: this script reads nothing outside `docs/paper/` (for
markers and includes), the Lean source tree and the index `lake` builds
beside it (for declaration locations), and writes nothing outside
`docs/paper/` but `Evidence/SelfInstance.lean`. It does NOT read the project's
own record — that is a separate repository that does not ship with this
one, and a generator that shipped with the paper but depended on it
would silently break for anyone who clones only this repository.

DECLARATION INDEX
-----------------
`lake` writes an `.ilean` file beside each module's olean: JSON, whose
`decls` map is keyed by the fully qualified constant name and carries
that declaration's source range. The elaborator writes it AFTER name
resolution, so namespaces, `open`, `protected` and generated names are
Lean's problem rather than this script's, and the lookup is exact: a
name the index does not carry is a name Lean does not know.

Which modules the index covers is scoped by the `[[lean_lib]]` entries
in `lakefile.toml`, so a dependency vendored under `.lake/packages` is
out of scope by construction rather than by blacklist — which matters:
Mathlib declares its own `Monotone` and `Scheme`, and a search of the
whole checkout finds those too.

An index is only as good as its currency, so every row's `path:line` is
re-read against the source before it is written: the declaration's own
name must still be at the position the index gives. Every indexed source is
re-read in full, not only where this paper cites it, and whatever the files'
times say: a checkout or a cache replay moves times without moving content,
so the content is what is compared. A build left behind by an edit cannot
certify a row.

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

What that admits, and why each piece is there:

  - `obl:<id>` — letters, digits, `_` and `-`. This is the id a
    `\claim` tag names, so it has to be writable inside a math macro's
    braces; the character class is that constraint.
  - EITHER `status:<s> target:<t>` — a claim on its way somewhere, whose
    target is an aspiration and not yet a backing (see grade_marker) —
    OR `final:<grade>`, one of the four the guide renders. The two are
    alternatives because a marker is one or the other, never both, and
    an unrecognized `final:` is reported rather than quietly graded.
  - an OPTIONAL trailing `via:<text>` on either branch, running to the
    marker's close. It is free prose on purpose: it carries Lean names,
    `.lean` file paths (see FILE BACKING below), citation keys, and the
    drafter's own notes about where a backing is to come from, and the
    three extractors below (`lean_names_in`, `lean_files_in`,
    `citation_keys_in`) pick out what they recognise and leave the rest.
    Anchoring it to `-->` rather than to a word list is what lets a note
    be written there at all.

FILE BACKING
------------
Some claims are proved by an entire Lean file rather than by one named
declaration — Checks.lean's build-time `#guard_msgs in #print axioms`
footprints and its whole-project axiom scan are the motivating case: no
single declaration carries "this development adds no axiom beyond
Lean's own three," the file as a whole does. A marker's `via:` may
therefore name a `.lean` file by its repository-relative path (e.g.
`via:Checks.lean`) instead of, or alongside, a declaration name. It
counts as machine backing only if BOTH hold:

  - the file exists under `--lean-dir`, and
  - it belongs to a library named in `lakefile.toml`'s top-level
    `defaultTargets` array — the libraries `lake build` actually
    elaborates, which can be a strict subset of `[[lean_lib]]` in
    general even though every declared library happens to be default
    in this project today.

A `.lean` path failing either test is FATAL, in the same style and at
the same point as an unresolved declaration name (see the
Declarations table above): naming the marker's
`file:line`, before any output is written.

A file that resolves gets its own row in the guide's Declarations table,
tagged and numbered by first use exactly like a declaration, with its
statement taken from the file's own module doc comment (`/-! ... -/`,
the same safety filters as a declaration's `/-- ... -/`) and its link
opening the file at line 1.

One marker per line, and `finditer` runs per line, so a line carrying
two markers yields two rows — which is how one paragraph answers for
two obligations.

ANCHOR CONVENTION
-----------------
  - A marked paragraph carries `$\claim{<obligation id>}$`, invoked
    inside math the way the existing `\lean{...}` macro is (see MACRO
    MECHANISM below). The paragraph anchor the guide links back to is
    emitted by the filter, not written here, so there is nothing in the
    prose to keep in step with the row.
  - Wherever a Lean declaration name is itself the content — a displayed
    law, a theorem display, a table's declaration column, a figure
    caption's declaration list — it is followed by
    `$\decl{<fully qualified name>}$`.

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

What the macro expands to is not what prints, because the body names a
declaration and the reader sees `[Dn]`. So every format needs the
substitution, and `_claim-filter.lua` is registered for both HTML and
PDF in `_quarto.yml`. HTML additionally gets a real hyperlink, which a
KaTeX math macro cannot produce on its own (KaTeX has no supported
`\href` without an explicit "trust" opt-in this project does not set),
and the paragraph anchor the guide links back to. LaTeX keeps the
expanded math — `\color` and `\mathsf` are genuine primitives there,
unlike `\textsuperscript` (not a KaTeX primitive at all; an earlier
attempt using it silently mis-rendered under KaTeX, which is why the
macro body uses `{}^{...}` instead) — plus a `\hypertarget` for the
same anchor.

One consequence worth documenting: Pandoc's texmath reader pre-expands a
document's bare `\newcommand` definitions into every math span AT PARSE
TIME, before any Lua filter ever sees the AST — so `_claim-filter.lua`
cannot match the literal text "\claim{tag}"; it has to match what the
macro body expands TO (`{}^{\color{gray}\mathsf{tag}}`). Its two
patterns and the `\newcommand` bodies in index.qmd must therefore stay
in lock-step; if one changes, the other breaks silently (no exception,
just no link) — there is no evaluator for that coupling beyond
re-running the render check below after touching either file.

USAGE
-----
    python3 docs/paper/tools/make_appendices.py [--paper-dir DIR]
        [--lean-dir DIR] [--build-dir DIR] [--check]

    --paper-dir  default: the directory this script's parent lives in
                 (docs/paper), robust to being invoked from anywhere.
    --lean-dir   default: $FT_LEAN_DIR, else two levels up from
                 --paper-dir (the repository root, where Core.lean and
                 lakefile.toml live). The environment variable is the
                 escape for rendering against a Lean tree built
                 somewhere other than this checkout.
    --build-dir  where lake wrote the index; default
                 <lean-dir>/.lake/build/lib/lean.
    --check      exit 1 if regenerating would change any output file on
                 disk, without writing (for use as a pre-merge check);
                 exit 0 and print nothing further otherwise.
    --threshold  exit 1 if any claim is still anonymous, listing them.
                 This is the paper's own provenance threshold, and it is a
                 separate gate from --check on purpose: --check asks
                 whether the generated files are current, which they can
                 be while claims remain open, and this asks whether the
                 paper is ready to be submitted, which it is not until
                 every claim is closed, cited or stipulated.

A row graded "mechanized: closes on the reader's re-run" with no Lean name or `.lean` file in
its via:, one graded "cited" with no recognized citation key, or a
marker whose final: matches none of the four known grades, is FATAL in
every mode above (plain write, --check, and --threshold alike) — printed and
exit 1 before any output file is written. An anonymous row is not this
failure (that is --threshold's own business), and neither is "closed
(reasoning)" or "stipulated": a grade the guide claims to have
machine-checked or cited, with nothing behind it, is a false claim the
venue would reject the paper over, so this never degrades to a warning.

A `.lean` file named in via: that does not exist, or that exists outside
every library in lakefile.toml's defaultTargets, is FATAL alongside an
unresolved declaration name (see FILE BACKING above) — naming the
marker's file:line, before any output is written.

Either way the Lean tree must have been built: without the index this
script cannot say where a declaration is, nor that a name is absent.

Idempotent: no timestamps or other non-deterministic content are
embedded, so running this script twice against unchanged input produces
byte-identical output both times.
"""

from __future__ import annotations

import argparse
import json
import os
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

# Which libraries the declaration index covers is read from the lakefile,
# never from a list kept here and never by excluding `.lake`: a dependency
# vendored under the checkout is outside every declared library and so is
# out of scope by construction rather than by blacklist.
LEAN_LIB_RE = re.compile(r"\[\[lean_lib\]\][^\[]*?name\s*=\s*\"([^\"]+)\"", re.DOTALL)

# The top-level `defaultTargets = [...]` array — see FILE BACKING in this
# module's docstring: a `.lean` file backs a claim only if `lake build`
# actually elaborates it, which is scoped by this array and not by
# `[[lean_lib]]` alone (a declared library need not be a default target).
DEFAULT_TARGETS_RE = re.compile(r"^defaultTargets\s*=\s*\[(.*?)\]",
                                re.MULTILINE | re.DOTALL)

# A declaration name is spotted inside a marker's free-form `via:` prose by
# its root namespace, and the roots are not listed here: they are whatever
# the declared libraries turn out to declare, read off the index. Lean's
# own generated roots (`_private`, `main`) are dropped by the uppercase
# test below — a lowercase root would match ordinary English in a `via:`.
LEAN_NAME_TAIL = r"(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*"

# A `.lean` FILE path in `via:` prose (see FILE BACKING) — spotted by its
# own extension rather than by a root namespace, since a whole-file
# backing has no declaration name to anchor on. Masked out of the via:
# text before `lean_names_in` runs (see there): a path like `Checks.lean`
# would otherwise also match `index.name_re` whenever the file's own
# namespace ("Checks") happens to be a real root, and resolve to nothing.
LEAN_FILE_RE = re.compile(r"[\w./-]+\.lean\b")

DOC_COMMENT_RE = re.compile(r"/--(.*?)-/", re.DOTALL)
MODULE_DOC_RE = re.compile(r"/-!(.*?)-/", re.DOTALL)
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


# The generated guide is an output, not a source. index.qmd does not
# include it, so it never reaches the walk; the guard stays so that an
# include of it could not feed its rows back in as if an author had
# written them.
GENERATED = ("reviewers-guide.md",)

TAG_SPAN_RE = re.compile(r"\$\\(claim|decl)\{([^}]*)\}\$")


@dataclass
class BodyTag:
    kind: str   # "claim" | "decl"
    key: str    # an obligation id, or a fully qualified Lean name
    file: Path
    line: int

    def where(self) -> str:
        return f"{self.file.name}:{self.line}"


def authored(files: list[Path]) -> list[Path]:
    return [f for f in files if f.name not in GENERATED]


def extract_body_tags(files: list[Path]) -> list[BodyTag]:
    r"""Every `$\claim{...}$` and `$\decl{...}$` the author wrote, in
    document order. This order is the whole of the numbering: the tag
    says what it means and position says what it is called."""
    out: list[BodyTag] = []
    for f in authored(files):
        if not f.is_file():
            continue
        text = strip_html_comments(f.read_text(encoding="utf-8"))
        for lineno, line in enumerate(text.splitlines(), start=1):
            for m in TAG_SPAN_RE.finditer(line):
                out.append(BodyTag(m.group(1), m.group(2), f, lineno))
    return out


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


# The appendix files keep the letters they were written under; the paper
# prints them relettered A-D. Both the guide's section column and the
# dependency table print the paper's letter.
APPENDIX_LETTER = {"A": "A", "C": "B", "D": "C", "E": "D"}


def section_label(f: Path) -> str:
    """A filename-derived label — deliberately not read from the
    project's own record (see SELF-CONTAINMENT in the module docstring):
    'index.qmd' -> 'abstract', '_01-introduction.qmd' -> 'introduction',
    etc."""
    stem = f.stem
    if stem == "index":
        return "abstract"
    m = re.match(r"^_\d+-(.+)$", stem)
    if m:
        return m.group(1).replace("-", " ")
    a = re.match(r"^_([A-Z])-", stem)
    return f"appendix {APPENDIX_LETTER.get(a.group(1), a.group(1))}" if a else stem


# ---------------------------------------------------------------------------
# Grading
#
# The grades are the paper's own four, not a paraphrase of them: a CLOSED
# claim is closed in the model's sense, by a machine-checked
# proof or by reasoning the text carries; a CITED one is vouched for at
# its source; a STIPULATED one is given. A claim with none of those is
# ANONYMOUS, which is the model's word for a part nothing has spoken
# for yet, and the provenance threshold is where the last one goes.
#
# These four are fixed by editorial policy, not by this script; do not
# change them here.
# ---------------------------------------------------------------------------

GRADE_WORDS = {
    "machine": "mechanized: closes on the reader's re-run",
    "reader": "reasoned: closes on the reader's check of the argument",
    "cited": "cited",
    "directive": "stipulated",
    "anonymous": "anonymous",
}


@dataclass
class GradeResult:
    kind: str  # a key of GRADE_WORDS, or "unrecognized"
    problem: str | None = None  # set when the marker's grade needed a judgment call

    @property
    def words(self) -> str:
        return GRADE_WORDS.get(self.kind, self.kind)


def grade_marker(m: Marker) -> GradeResult:
    if m.final is not None:
        base, _, sub = m.final.partition("/")
        if base == "proved" and sub in ("machine", "reader"):
            return GradeResult(sub)
        if base in ("cited", "directive"):
            return GradeResult("cited" if base == "cited" else "directive")
        return GradeResult(f"UNRECOGNIZED final:{m.final}",
                            problem=f"final:{m.final} matches none of the four known grades")
    # Not yet final. INTERPRETIVE CALL:
    # a bare `status:cited` is graded as already-cited (the marker's
    # CURRENT state says so); `target:cited` alone (status still
    # dispatchable) is anonymous — the target is an aspiration, not yet
    # true, and grading it as resolved would overclaim a backing that is
    # not there yet, which is exactly the kind of claim this appendix
    # exists to prevent.
    if m.status == "cited":
        return GradeResult("cited")
    if m.status == "dispatchable":
        return GradeResult("anonymous")
    return GradeResult("anonymous",
                        problem=f"unrecognized non-final status {m.status!r}")


# ---------------------------------------------------------------------------
# Lean declaration index + resolution
# ---------------------------------------------------------------------------

@dataclass
class DeclHit:
    path: Path              # source file, relative to lean_dir
    line: int               # 1-based line the declaration's own name sits on
    start: int              # 1-based first line of its whole syntax, doc
                            # comment and attributes included
    name_span: tuple[int, int]  # the name's own columns on `line`


@dataclass
class DeclIndex:
    decls: dict[str, DeclHit]
    roots: tuple[str, ...]
    name_re: re.Pattern[str]
    unindexed: list[Path]   # library sources with no `.ilean` beside them
    default_sources: frozenset[Path]  # every source `lake build` elaborates
                                       # (a defaultTargets library) — see
                                       # FILE BACKING in the module docstring


def declared_libraries(lean_dir: Path) -> list[str]:
    lakefile = lean_dir / "lakefile.toml"
    if not lakefile.is_file():
        raise SystemExit(f"FATAL: {lakefile} not found; the declared "
                         "libraries are what scopes the declaration index")
    libs = LEAN_LIB_RE.findall(lakefile.read_text(encoding="utf-8"))
    if not libs:
        raise SystemExit(f"FATAL: {lakefile} declares no [[lean_lib]]")
    return libs


def default_targets(lean_dir: Path) -> list[str]:
    """The names in lakefile.toml's top-level `defaultTargets` array — see
    FILE BACKING in this module's docstring. A `[[lean_lib]]` not named
    here is still a declaration source for the index (a name inside it
    can still be `\\decl`-cited), but a `.lean` FILE backing needs more:
    proof that `lake build` — no target arguments — actually elaborates
    it, which only `defaultTargets` membership establishes. Missing the
    array entirely is treated as empty (no file backing resolves) rather
    than as "everything is default": silence should never be read as the
    more permissive reading of a build guarantee."""
    lakefile = lean_dir / "lakefile.toml"
    if not lakefile.is_file():
        raise SystemExit(f"FATAL: {lakefile} not found; defaultTargets "
                         "scopes which libraries `lake build` actually "
                         "elaborates")
    m = DEFAULT_TARGETS_RE.search(lakefile.read_text(encoding="utf-8"))
    if not m:
        return []
    return re.findall(r'"([^"]+)"', m.group(1))


def library_sources(lean_dir: Path, libs: list[str]) -> list[Path]:
    """Every `.lean` file belonging to a declared library, relative to
    lean_dir: the library's own root module and everything under its
    directory."""
    out: list[Path] = []
    for lib in libs:
        root = lean_dir / f"{lib}.lean"
        if root.is_file():
            out.append(root.relative_to(lean_dir))
        for path in sorted((lean_dir / lib).rglob("*.lean")):
            out.append(path.relative_to(lean_dir))
    return out


def doc_comment_start(lines: list[str], line: int) -> int:
    """The zero-based line a declaration's doc comment opens on, for the
    declaration whose name sits on `line`: the `/--` block ending on the
    line just above it, if one does, else `line` itself. Only a comment
    that closes immediately above the declaration is taken, so the walk
    never crosses a blank line into another declaration's comment."""
    above = line - 1
    if above < 0 or not lines[above].rstrip().endswith("-/"):
        return line
    for i in range(above, -1, -1):
        if "/--" in lines[i]:
            return i
        if "/-!" in lines[i] or (i < above and lines[i].rstrip().endswith("-/")):
            break
    return line


def build_decl_index(lean_dir: Path, build_dir: Path) -> DeclIndex:
    """Read Lean's own index rather than searching the source text.

    `lake` writes an `.ilean` beside each module's olean: JSON, whose
    `decls` map is keyed by the fully qualified constant name and carries
    that declaration's source range. It is written by the elaborator,
    AFTER name resolution, so namespaces, `open`, `protected` and
    generated names are Lean's problem and never this script's, and a
    name it does not carry is a name Lean does not know.

    Each `decls` value is eight zero-based numbers: the declaration's
    whole range (start line, start column, end line, end column) followed
    by the range of the name itself. The whole range opens at the doc
    comment, which is where the statement column is read from below.
    """
    libs = declared_libraries(lean_dir)
    targets = set(default_targets(lean_dir))
    default_sources = frozenset(
        library_sources(lean_dir, [lib for lib in libs if lib in targets]))
    decls: dict[str, DeclHit] = {}
    unindexed: list[Path] = []
    for src in library_sources(lean_dir, libs):
        ilean = build_dir / src.with_suffix(".ilean")
        if not ilean.is_file():
            unindexed.append(src)
            continue
        data = json.loads(ilean.read_text(encoding="utf-8"))
        for name, r in data.get("decls", {}).items():
            decls[name] = DeclHit(src, r[4] + 1, r[0] + 1, (r[5], r[7]))
        # `decls` lists only the declarations that contain a reference to
        # some constant: Lean collects it from the parents of references.
        # A declaration whose statement and body name no constant (a
        # definition such as `Factoring.Determined`, built from its own
        # variables and notation) is absent from it, though Lean knows it.
        # Its definition is still in `references`, which records the name's
        # own range, so the whole range is opened at the doc comment that
        # immediately precedes the declaration, if there is one.
        module = data.get("module")
        lines: list[str] | None = None
        for key, info in data.get("references", {}).items():
            ident = json.loads(key).get("c")
            where = info.get("definition")
            if not ident or not where or ident["m"] != module or ident["n"] in decls:
                continue
            if lines is None:
                lines = (lean_dir / src).read_text(
                    encoding="utf-8", errors="replace").splitlines()
            decls[ident["n"]] = DeclHit(src, where[0] + 1,
                                        doc_comment_start(lines, where[0]) + 1,
                                        (where[1], where[3]))
    roots = tuple(sorted({n.split(".")[0] for n in decls if n[:1].isupper()}))
    # With no roots there is nothing to spot; `(?!)` never matches, where
    # an empty alternation would match everywhere.
    name_re = re.compile(
        (r"\b(?:" + "|".join(roots) + r")" + LEAN_NAME_TAIL + r"\b") if roots else r"(?!)")
    return DeclIndex(decls, roots, name_re, unindexed, default_sources)


def source_lines(lean_dir: Path, path: Path, cache: dict[Path, list[str]]) -> list[str]:
    if path not in cache:
        cache[path] = (lean_dir / path).read_text(
            encoding="utf-8", errors="replace").splitlines()
    return cache[path]


def name_at(lines: list[str], hit: DeclHit) -> str | None:
    if hit.line > len(lines):
        return None
    return lines[hit.line - 1][hit.name_span[0]:hit.name_span[1]]


def spells(name: str, found: str | None) -> bool:
    """Whether the text at the recorded position spells this declaration.

    Source writes whatever suffix of the qualified name the surrounding
    `namespace` leaves it: `Evidence.distance` is written `distance`, and
    `Monimic.Composition.Claim.and` is written `Claim.and`. A component
    that is a keyword is quoted in guillemets in the source (`«theorem»`)
    and bare in the index (`theorem`), so both are compared unquoted."""
    if found is None:
        return False
    found = unquote_name(found)
    name = unquote_name(name)
    return found == name or name.endswith("." + found)


def unquote_name(name: str) -> str:
    """A Lean name with its guillemet quoting removed: `Role.«theorem»`
    reads `Role.theorem`. Guillemets only quote, so dropping them leaves
    the components as the index records them."""
    return name.replace("«", "").replace("»", "")


def stale_at(lean_dir: Path, name: str, hit: DeclHit,
             cache: dict[Path, list[str]]) -> str | None:
    """Re-read the source where the index says the declaration is and
    require its own name there. A row's `path:line` is a claim about the
    source as it stands now, so an index that has fallen behind the file
    it indexes must not be allowed to certify one."""
    found = name_at(source_lines(lean_dir, hit.path, cache), hit)
    if found is None:
        return (f"the index puts it at {hit.path.as_posix()}:{hit.line}, "
                "past the end of the file")
    if not spells(name, found):
        return (f"the index puts it at {hit.path.as_posix()}:{hit.line}, "
                f"where the source now reads {found!r}")
    return None


# The keywords at which Lean records a name it generated itself: an
# anonymous `instance`, an `example`, a `deriving` clause, a notation or a
# macro. The name carries nothing to compare against the source.
GENERATED_AT = frozenset({"instance", "example", "deriving", "notation", "infix", "infixl",
                          "infixr", "prefix", "postfix", "macro", "macro_rules", "syntax",
                          "elab", "elab_rules"})

# `initialize x : T ← v` compiles to a hidden `initFn` that runs `v` at
# import time, named `<module>.initFn._@.<module>.<hash>._hygCtx._hyg.<n>`.
# Its `.ilean` entry's own name span is not a spelled identifier at all —
# empirically, the first three columns of whatever token opens the
# `initialize` line — so, like `GENERATED_AT`'s keywords, it carries
# nothing to compare against the source and is skipped the same way.
_INIT_FN_RE = re.compile(r"\.initFn\._@\.")


def index_problems(lean_dir: Path, index: DeclIndex,
                   cache: dict[Path, list[str]]) -> list[str]:
    """Every indexed declaration is re-read where the index puts it, not
    only the rows the appendix draws from, since an edit may have moved
    declarations this paper never cites. Lean's own generated names carry
    nothing to compare and are skipped: they point at a keyword, or, for an
    elaborator or a notation, are spelled with guillemets no source
    declaration of this project uses, or, for an `initialize`d environment
    extension's hidden initializer, are not a spelled identifier at all."""
    problems: list[str] = []
    for name, hit in sorted(index.decls.items()):
        if "«" in name or _INIT_FN_RE.search(name):
            continue
        found = name_at(source_lines(lean_dir, hit.path, cache), hit)
        if found in GENERATED_AT:
            continue
        if not spells(name, found):
            problems.append(f"{name}: {stale_at(lean_dir, name, hit, cache)}")
    return problems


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


# Most doc-comments name a claim `φ`, a context `ξ` or the order `⊑`, so
# rejecting every sentence with math unicode empties most of the column.
# Instead each such character is carried out as inline TeX math, which
# both formats typeset (pdflatex natively, KaTeX in HTML). Math cannot sit
# inside a code span, so a code span holding one is split: its ASCII runs
# stay code, the symbols between them become math. A character with no
# entry here still leaves the statement empty.
_UNICODE_MATH = {
    "φ": r"\varphi", "ψ": r"\psi", "ξ": r"\xi", "σ": r"\sigma",
    "μ": r"\mu", "ρ": r"\rho", "Γ": r"\Gamma", "Σ": r"\Sigma",
    "¬": r"\neg", "∧": r"\wedge", "∨": r"\vee", "→": r"\to",
    "↔": r"\leftrightarrow", "⟹": r"\Longrightarrow", "↦": r"\mapsto",
    "∃": r"\exists", "∈": r"\in", "∉": r"\notin", "≠": r"\neq",
    "≤": r"\leq", "≥": r"\geq", "⊑": r"\sqsubseteq", "⊒": r"\sqsupseteq",
    "×": r"\times", "·": r"\cdot", "−": "-", "′": "'", "§": r"\S",
    "⟨": r"\langle", "⟩": r"\rangle", "⟦": r"[\![", "⟧": r"]\!]",
    "₀": "_0", "₁": "_1", "₂": "_2", "ʲ": "^j",
}
_COMBINING_HAT = "̂"


def _math_of(chunk: str) -> str | None:
    """TeX for a run of mapped characters, a combining hat applied to the
    character before it; None if any character is unmapped."""
    parts: list[str] = []
    for ch in chunk:
        if ch == _COMBINING_HAT:
            if not parts:
                return None
            parts[-1] = r"\hat{" + parts[-1] + "}"
            continue
        tex = _UNICODE_MATH.get(ch)
        if tex is None:
            return None
        parts.append(tex)
    return "$" + " ".join(parts) + "$"


def _is_plain(ch: str) -> bool:
    return (ord(ch) < 128 or ch in _PDF_SAFE_EXTRA) and ch != _COMBINING_HAT


def typeset_unicode(text: str) -> str | None:
    """Rewrite a sentence so every non-ASCII math character is inline TeX
    math, splitting code spans around it. Returns None when a character
    has no mapping, which leaves the statement empty as before."""
    if is_pdf_safe_text(text):
        return text
    out: list[str] = []
    pieces = text.split("`")
    if len(pieces) % 2 == 0:        # unbalanced backtick: not ours to repair
        return None
    for i, piece in enumerate(pieces):
        in_code = i % 2 == 1
        # Group into maximal runs of plain and of symbol characters.
        runs: list[tuple[bool, str]] = []
        for ch in piece:
            plain = _is_plain(ch)
            if runs and runs[-1][0] == plain:
                runs[-1] = (plain, runs[-1][1] + ch)
            else:
                runs.append((plain, ch))
        for plain, run in runs:
            if not plain:
                tex = _math_of(run)
                if tex is None:
                    return None
                out.append(tex)
            elif not in_code:
                out.append(run)
            else:
                # Spaces at a run's edge go outside the code span, since a
                # code span trims or keeps them by rules the table does not
                # need to depend on.
                core = run.strip(" ")
                lead = run[:len(run) - len(run.lstrip(" "))]
                trail = run[len(run.rstrip(" ")):]
                out.append(lead + (f"`{core}`" if core else "") + trail)
    # Pandoc will not close inline math followed directly by a digit, so a
    # space goes between (`§2.3` prints as `§ 2.3`). No span this function
    # writes opens with a digit, so every `$` before one is a closing one.
    result = re.sub(r"\$(?=\d)", "$ ", "".join(out))
    if "$$" in result or not is_pdf_safe_text(result):
        return None
    return result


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
# "Reconcile" is left out: it is also plain English, and a statement
# that two views cannot be reconciled is mathematics, not process.
_CONTENT_NET_RE = re.compile(
    r"IBC|dispatch|worktree|seat|composer|deposit|obligation marker|"
    r"orchestrat|maintainer|architect|auditor|grammar-syntax|"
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
        if text[:m.start()].endswith(("i.e.", "e.g.")):
            continue
        if text.count("`", 0, m.start()) % 2 == 0:
            return text[:m.start()]
    return text


def is_table_safe_text(text: str) -> bool:
    """A statement lands in one cell of a pipe table: an unbalanced
    backtick opens a code span that swallows the row's pipes, and a
    literal pipe splits the cell — either ends the table in Pandoc's
    HTML output (observed: every row after it vanished)."""
    return text.count("`") % 2 == 0 and "|" not in text


def extract_docstring_first_sentence(lean_dir: Path, hit: DeclHit,
                                     cache: dict[Path, list[str]]) -> tuple[str | None, str]:
    """Read the doc comment out of the declaration's own syntax range.

    The range Lean records opens at the doc comment and closes after the
    proof, so the comment is taken from inside it rather than guessed at
    by walking upward from the declaration line — a walk that can climb
    past a blank line into the previous declaration's comment, or mistake
    a `/-!` module block for one.

    Returns (sentence_or_None, reason), reason one of "docstring" (a safe
    sentence was found), "no-docstring", "unsafe" (found one but it
    isn't PDF-safe — see _PDF_SAFE_EXTRA above — or not table-safe — see
    is_table_safe_text), or "content-unsafe" (safe, but the sentence
    itself carries this project's own record vocabulary — see
    _CONTENT_NET_RE above)."""
    lines = source_lines(lean_dir, hit.path, cache)
    head = "\n".join(lines[hit.start - 1:hit.line])
    m = DOC_COMMENT_RE.search(head)
    if not m:
        return None, "no-docstring"
    text = " ".join(m.group(1).split())
    if not text:
        return None, "no-docstring"
    sentence = typeset_unicode(first_sentence(text))
    if sentence is None or not is_table_safe_text(sentence):
        return None, "unsafe"
    if not is_content_safe_text(sentence):
        return None, "content-unsafe"
    return sentence, "docstring"


def extract_module_doc_first_sentence(lean_dir: Path, path: Path,
                                      cache: dict[Path, list[str]]) -> tuple[str | None, str]:
    """Read a whole-file backing's statement out of the file's OWN module
    doc comment (`/-! ... -/`), the first one in the file — the
    conventional file header, opened right after the imports (see
    Checks.lean). The same three safety filters as a declaration's
    doc-comment apply (see extract_docstring_first_sentence above): PDF
    ASCII-safety, table-safety, and this project's own record-vocabulary
    screen.

    A module doc conventionally opens with a markdown heading
    (`# Title`) before its prose; that heading is a title, not a
    sentence, so it is dropped before the first-sentence cut rather than
    fused onto whatever prose follows it."""
    lines = source_lines(lean_dir, path, cache)
    m = MODULE_DOC_RE.search("\n".join(lines))
    if not m:
        return None, "no-docstring"
    body = re.sub(r"^\s*#[^\n]*\n", "", m.group(1), count=1)
    text = " ".join(body.split())
    if not text:
        return None, "no-docstring"
    sentence = typeset_unicode(first_sentence(text))
    if sentence is None or not is_table_safe_text(sentence):
        return None, "unsafe"
    if not is_content_safe_text(sentence):
        return None, "content-unsafe"
    return sentence, "docstring"


def resolve_file(via_path: str, lean_dir: Path,
                 index: DeclIndex) -> tuple[Path | None, str]:
    """A `.lean` path in via: names a whole-file backing rather than one
    declaration — see FILE BACKING in the module docstring. It resolves
    only if the file exists AND `lake build` actually elaborates it (its
    library is in lakefile.toml's defaultTargets); either failure is
    FATAL, in the same style as an unresolved declaration name."""
    rel = Path(via_path)
    if not (lean_dir / rel).is_file():
        return None, f"no such file under {lean_dir}"
    if rel not in index.default_sources:
        return None, ("exists, but its library is not in lakefile.toml's "
                      "defaultTargets, so `lake build` never elaborates it")
    return rel, via_path


def resolve_name(name: str, index: DeclIndex,
                 cache: dict[Path, list[str]], lean_dir: Path) -> tuple[DeclHit | None, str]:
    """Lean's index is keyed by the fully qualified constant name, so the
    lookup is exact. Nothing is stripped and nothing is guessed: a name
    the index does not carry is a name Lean does not know, and two
    declarations can no more share a key than they can share a name."""
    hit = index.decls.get(name)
    if hit is None:
        return None, ("no declaration of that name in any index under "
                      f"{', '.join(index.roots)}")
    stale = stale_at(lean_dir, name, hit, cache)
    if stale is not None:
        return None, stale
    return hit, name


# ---------------------------------------------------------------------------
# Backing extraction
# ---------------------------------------------------------------------------

def lean_names_in(via: str, index: DeclIndex) -> list[str]:
    # A `.lean` file path (e.g. `Checks.lean`) is masked out first: its own
    # namespace can be a real root (`Checks` names a real declaration
    # elsewhere in the file), which would otherwise make `index.name_re`
    # spot "Checks.lean" as a bogus declaration name and fail to resolve
    # it. Masking preserves length (and so via's positions) but has no
    # word characters left for `name_re` to catch.
    masked = LEAN_FILE_RE.sub(lambda m: "\0" * len(m.group(0)), via)
    seen: list[str] = []
    for m in index.name_re.finditer(masked):
        if m.group(0) not in seen:
            seen.append(m.group(0))
    return seen


def lean_files_in(via: str) -> list[str]:
    """`.lean` file paths named in a marker's via: — see FILE BACKING in
    this module's docstring: a whole checked file can back a claim no
    single declaration carries."""
    seen: list[str] = []
    for m in LEAN_FILE_RE.finditer(via):
        tok = m.group(0)
        if tok not in seen:
            seen.append(tok)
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
    loc: str = ""  # "<file>:<line>" of the marker, for FATAL reporting
    backing_cell: str = ""
    backing_problem: str | None = None
    # The paragraph that carries this row's tag, as the filter counts its
    # own way to it: "<obligation id>#<n>", n over the whole document.
    # None when no paragraph carries it — the abstract's rows.
    map_key: str | None = None


@dataclass
class DeclRow:
    tag: str
    name: str
    statement: str
    statement_source: str  # "docstring" | "no-docstring" | "unsafe" | "content-unsafe" | "empty" (unresolved name)
    hit: DeclHit | None


def build_rows(markers: list[Marker], body_tags: list[BodyTag], bib_keys: set[str],
               index: DeclIndex, lean_dir: Path):
    """Letter every marker, number every declaration, and say which rows a
    paragraph in the body actually reaches.

    Both numberings come from position and nothing else. A claim's letter
    is its marker's place in the document; a declaration's number is where
    its name is first written — first through the body, then through the
    guide's own backing column, which is where a declaration named only in
    a marker is first shown to the reader. So both appendices are emitted
    in order of first use because that order is what assigned the tags,
    and moving a paragraph moves its tags with it.
    """
    cache: dict[Path, list[str]] = {}
    tags = claim_tags()

    guide_rows: list[GuideRow] = []
    by_file: dict[tuple[Path, str, int], GuideRow] = {}
    in_file: dict[tuple[Path, str], int] = {}
    for m in markers:
        n = in_file.get((m.file, m.obl_id), 0) + 1
        in_file[(m.file, m.obl_id)] = n
        row = GuideRow(next(tags), m.obl_id, section_label(m.file), grade_marker(m),
                       loc=f"{m.file.name}:{m.line}")
        guide_rows.append(row)
        by_file[(m.file, m.obl_id, n)] = row

    # A \claim tag names an obligation, and pairs with a marker carrying
    # that id IN ITS OWN FILE: an id can be marked both in the abstract
    # and in the section that argues it, and a paragraph's tag means the
    # marker beside it. A tag matching no marker is a dangling reference
    # and stops the run.
    #
    # The filter has no such notion of files — it meets one flat stream of
    # math — so each pairing is recorded under the count the filter will
    # reach it by, and the two orders agree because both are this
    # document's own.
    dangling: list[tuple[BodyTag, str]] = []
    here: dict[tuple[Path, str], int] = {}
    anywhere: dict[str, int] = {}
    for tag in body_tags:
        if tag.kind != "claim":
            continue
        n = here.get((tag.file, tag.key), 0) + 1
        here[(tag.file, tag.key)] = n
        overall = anywhere.get(tag.key, 0) + 1
        anywhere[tag.key] = overall
        row = by_file.get((tag.file, tag.key, n))
        if row is None:
            marked = in_file.get((tag.file, tag.key), 0)
            dangling.append((tag, f"no marker <!-- obl:{tag.key} ... --> in this file"
                             if marked == 0 else
                             f"{n} paragraphs here tagged obl:{tag.key}, but only "
                             f"{marked} marker(s) in this file carry that id"))
        else:
            row.map_key = f"{tag.key}#{overall}"

    decl_order: dict[str, str] = {}
    decl_rows: list[DeclRow] = []
    unresolved: list[tuple[str, str, str]] = []

    def number(name: str, where: str) -> str | None:
        """Give a name its D-tag the first time the document writes it."""
        if name in decl_order:
            return decl_order[name]
        hit, diag = resolve_name(name, index, cache, lean_dir)
        if hit is None:
            unresolved.append((name, where, diag))
            return None
        dtag = f"D{len(decl_rows) + 1}"
        decl_order[name] = dtag
        stmt, reason = extract_docstring_first_sentence(lean_dir, hit, cache)
        decl_rows.append(DeclRow(dtag, name, stmt or "", reason, hit))
        return dtag

    def number_file(path_str: str, where: str) -> str | None:
        """Give a `.lean` whole-file backing its own D-tag the first time
        the document cites it — see FILE BACKING in the module docstring.
        A file's "declaration" is the file itself: its statement comes
        from its own module doc comment rather than a declaration's, and
        it opens at line 1 rather than at a resolved name's own line."""
        if path_str in decl_order:
            return decl_order[path_str]
        rel, diag = resolve_file(path_str, lean_dir, index)
        if rel is None:
            unresolved.append((path_str, where, diag))
            return None
        dtag = f"D{len(decl_rows) + 1}"
        decl_order[path_str] = dtag
        hit = DeclHit(path=rel, line=1, start=1, name_span=(0, 0))
        stmt, reason = extract_module_doc_first_sentence(lean_dir, rel, cache)
        decl_rows.append(DeclRow(dtag, path_str, stmt or "", reason, hit))
        return dtag

    for tag in body_tags:
        if tag.kind == "decl":
            number(tag.key, tag.where())

    # Every grade names its backing out of the same `via:` list, so a
    # claim reasoned in the text shows the theorems it reasons from
    # rather than an empty cell. The exception is the anonymous row,
    # where an empty cell is the whole content of the grade: what its
    # `via:` carries is where the backing is meant to come from, not
    # backing the claim already has.
    for row, m in zip(guide_rows, markers):
        if row.grade.kind == "anonymous":
            row.backing_cell = "—"  # em dash
            continue
        names = lean_names_in(m.via, index) if m.via else []
        files = lean_files_in(m.via) if m.via else []
        keys = citation_keys_in(m.via, bib_keys) if m.via else []
        for name in names:
            number(name, f"{m.file.name}:{m.line}")
        for path_str in files:
            number_file(path_str, f"{m.file.name}:{m.line}")
        cells = ([f"$\\decl{{{name}}}$" for name in names]
                 + [f"$\\decl{{{path_str}}}$" for path_str in files])
        if keys:
            cells.append("[" + "; ".join(f"@{k}" for k in keys) + "]")
        row.backing_cell = ", ".join(cells) if cells else "—"
        if row.grade.kind == "machine" and not names and not files:
            row.backing_problem = ("final:proved/machine with no via: "
                                   "(or via: carries no Lean name or file)")
        elif row.grade.kind == "cited" and not keys:
            row.backing_problem = "cited grade with no recognized citation key in via:"

    return guide_rows, decl_rows, unresolved, dangling


# ---------------------------------------------------------------------------
# Rendering
# ---------------------------------------------------------------------------

def escape_pipe(s: str) -> str:
    return s.replace("|", "\\|")


def anonymous_rows(guide_rows: list[GuideRow]) -> list[GuideRow]:
    return [r for r in guide_rows if r.grade.kind == "anonymous"]


def threshold_sentence(guide_rows: list[GuideRow]) -> str:
    """The provenance threshold, reported rather than asserted. The paper's
    own result is that no part past the threshold is anonymous, so this
    table says plainly whether the paper has reached its own."""
    open_rows = anonymous_rows(guide_rows)
    if not open_rows:
        return "No claim in this paper is anonymous."
    n = len(open_rows)
    return (f"{n} {'row' if n == 1 else 'rows'} below {'is' if n == 1 else 'are'} still anonymous, so the paper "
            "has not yet reached its own provenance threshold.")


# ---------------------------------------------------------------------------
# The dependency table (reviewer's guide)
#
# One row per numbered result of the paper (every `::: {#thm-...}`,
# `::: {#prp-...}` and `::: {#cor-...}` block in an included section), in
# document order. The
# result's title, its declarations and its section are read from the block
# itself. What cannot be read from the text is authored here, once per
# label: the proof mode, what the result rests on, where it sits in
# fig-venn, the appendix that carries it, and the law it registers, if any.
# A law's "rests on" is read from the `#rests_on` block Checks.lean pins,
# and "pinned by" from the `#flagship` lines, so neither can drift from the
# build. A block with no entry here, or an entry with no block, is FATAL.
# ---------------------------------------------------------------------------

SPINE, COROLLARY, INSTANCE, FRAMED = ("spine", "corollary by proof",
                                      "instance by statement", "framed")

# label: (mode, rests on (prose; a law's #rests_on is appended), fig-venn, appendix, law)
DEPENDENCIES: dict[str, tuple[str, str, str, str, str | None]] = {
    "thm-collapse": (SPINE, "nothing", "a verified claim reads only the commitment value", "", None),
    "cor-legs": (COROLLARY, "the collapse", "each circle: a verified claim lies inside it", "", "Determination"),
    "cor-write-once": (COROLLARY, "the collapse, at the identity map", "the centre, at the identity map", "", "Write-once"),
    "thm-characterization": (SPINE, "cohesion, which the first grant supplies; (ii) the collapse at the oracle", "the centre region, panel (a)", "A.1, A.2", "Incompressibility"),
    "cor-witnessed": (COROLLARY, "the characterization's verifier and cohesion", "a failure outside M, along growth", "A.1", None),
    "prp-deployed": (COROLLARY, "cohesion; the anchor construction", "not drawn: the deployed commitment", "A.1", None),
    "thm-representation": (SPINE, "the characterization, at each of the eight settings", "inside every asked circle", "", None),
    "cor-locality": (COROLLARY, "the representation", "a setting's verdict is read circle by circle", "", None),
    "cor-forced": (COROLLARY, "the representation, at the three single-condition settings", "no other three circles", "", None),
    "cor-local": (COROLLARY, "the representation, at the instance of all eight", "the three circles cover every failure; no two do", "", None),
    "thm-cube": (SPINE, "the representation, at the computable stratum", "every region inhabited", "", None),
    "thm-complete": (SPINE, "the representation, at the computable stratum", "a claim's region decides its verdicts", "", None),
    "prp-best": (COROLLARY, "", "the nearest claims inside D and M; none for C", "A.3", None),
    "thm-normal-form": (INSTANCE, "", "C and M on the determined claims", "", None),
    "thm-erasure": (COROLLARY, "", "presence claims inside M", "", "Erasure"),
    "thm-width": (FRAMED, "nothing", "not drawn: the log's folds", "C", None),
    "prp-log": (INSTANCE, "", "the log: cohesion binding, nothing erased", "", None),
    "prp-consistency": (INSTANCE, "the boundary", "not drawn: the log's folds", "", None),
    "thm-boundary": (FRAMED, "", "not drawn: the log's folds", "", "Boundary"),
    "prp-formers": (FRAMED, "nothing", "the formers keep a claim's circles, each under its premise", "B.1", None),
    "thm-calc-sound": (COROLLARY, "the conditions under the formers, iterated", "a type is a region holding its meaning", "", None),
    "thm-class-equation": (INSTANCE, "the characterization, for its last clause", "the centre region, typed", "", None),
    "thm-calc-forced": (COROLLARY, "the representation (the domain); the best rule for each former", "the cube, every region inhabited", "", None),
    "thm-calc-exact": (INSTANCE, "", "every region written by some term", "", None),
    "thm-calc-composition": (FRAMED, "", "not drawn", "", "Composition"),
    "prp-images": (FRAMED, "the conditions under the formers, for necessity", "each former's reach between regions", "", None),
    "thm-threshold": (INSTANCE, "", "not drawn: the evidence record", "", None),
    "thm-grounding": (INSTANCE, "", "not drawn: the evidence record", "", "Grounding"),
    "thm-admission": (COROLLARY, "", "not drawn: the evidence record", "", "Write-once"),
    "thm-strikes": (FRAMED, "", "not drawn: the evidence record", "D", None),
    "prp-standing": (COROLLARY, "the characterization at the oracle", "not drawn: the evidence record", "", None),
    "thm-flattening": (FRAMED, "", "not drawn: the evidence record", "", None),
    "cor-closure": (COROLLARY, "the characterization and the calculus's soundness", "lands in the centre", "", None),
    "thm-conservation": (INSTANCE, "", "a conservative map keeps a claim's region", "B", "Conservation"),
    "prp-equivocation": (COROLLARY, "the faces at determination and growth", "agreement across two views", "", "Equivocation"),
    "cor-exactly": (COROLLARY, "the representation (the commitment function drops out); the instance of all eight (each condition moves a verdict)", "each circle moves some claim", "", None),
    "prp-design": (COROLLARY, "", "the witness shrinks as the design records more", "", "Least owed"),
}

RESULT_RE = re.compile(r"^::: \{#((?:thm|prp|cor)-[a-z0-9-]+)\}\n## ([^\n]*)\n([^\n]*)", re.M)
DECL_RE = re.compile(r"\\decl\{([^}]*)\}")


def rests_on_pins(checks: str) -> dict[str, str]:
    """The `#rests_on` output Checks.lean pins: law name -> what it rests on."""
    m = re.search(r"/--\ninfo: (Determination:.*?)\n-/\n#guard_msgs[^\n]*in\n#rests_on", checks, re.S)
    if not m:
        return {}
    out: dict[str, str] = {}
    last = None
    for line in m.group(1).splitlines():
        # A long row wraps (the pin is read with whitespace := lax): an
        # indented line continues the row above it.
        if line[:1].isspace() and last is not None:
            out[last] = (out[last] + " " + line.strip()).strip()
            continue
        law, _, rest = line.partition(": ")
        last = law.strip()
        out[last] = rest.strip()
    return out


def render_dependencies(files: list[Path], lean_dir: Path,
                        decl_tags: dict[str, str]) -> tuple[str, list[str]]:
    checks = (lean_dir / "Checks.lean").read_text(encoding="utf-8")
    pins = rests_on_pins(checks)
    flagships = set(re.findall(r"^#flagship (\S+)", checks, re.M))
    problems: list[str] = []
    rows: list[str] = []
    seen: set[str] = set()
    for f in authored(files):
        if f.name == "index.qmd":
            continue
        text = f.read_text(encoding="utf-8")
        for m in RESULT_RE.finditer(text):
            label, title, body = m.group(1), m.group(2), m.group(3)
            seen.add(label)
            if label not in DEPENDENCIES:
                problems.append(f"{f.name}: {label} has no DEPENDENCIES entry")
                continue
            mode, rests, venn, app, law = DEPENDENCIES[label]
            decls = DECL_RE.findall(body)
            if law is not None:
                if law not in pins:
                    problems.append(f"{label}: law {law} is not in the pinned #rests_on")
                    continue
                pin = pins[law] if pins[law] != "—" else "nothing"
                rests = (rests + "; " if rests else "") + f"{law} (#rests_on): {pin}"
            pinned = [d for d in decls if d in flagships]
            pinned_cell = ("#flagship, all" if decls and len(pinned) == len(decls)
                           else f"#flagship: {', '.join('`' + d + '`' for d in pinned)}" if pinned
                           else "—")
            where = ("Appendix " + (app or APPENDIX_LETTER[f.stem[1]]) if re.match(r"^_[A-Z]-", f.stem) else
                     section_label(f) + (f"; {app}" if app else ""))
            # The result is named by its title, which the PDF prints beside
            # its number; a link to the paper's own label would go nowhere
            # outside the PDF.
            rows.append(
                f"| {escape_pipe(title)} | "
                f"{', '.join(md_decl(d, decl_tags) for d in decls) or '—'} | {mode} | "
                f"{escape_pipe(rests) or '—'} | {escape_pipe(venn)} | {where} | {pinned_cell} |\n")
    for label in DEPENDENCIES:
        if label not in seen:
            problems.append(f"{label}: DEPENDENCIES entry with no result block")
    out = [
        "\n## How the results depend\n\n"
        "One row per numbered result, named by the title the paper prints "
        "beside its number. Its mode says how it stands to the three "
        "theorems: on the *spine*, a *corollary by proof*, an *instance by "
        "statement* (a theorem that rewrites one of the characterization's classes "
        "by a proof that does not use it), or *framed* by them and not proved by "
        "them. A law's dependencies are the build's own `#rests_on`; the last "
        "column names the results whose every declaration the build pins by "
        "`#flagship`.\n\n",
        "| Result | Declarations | Mode | Rests on | In Figure 1 | Section; appendix | Pinned by |\n",
        "|:---|:---|:---|:---|:---|:---|:---|\n",
        *rows,
    ]
    return "".join(out), problems


DECL_SPAN_RE = re.compile(r"\$\\decl\{([^}]*)\}\$")
CITE_GROUP_RE = re.compile(r"\[(@[^\]]*)\]")


def md_decl(name: str, decl_tags: dict[str, str]) -> str:
    """A declaration as the guide shows it: its tag, as the PDF prints it.
    The tag is plain text, not a link to its row: Markdown viewers agree
    on heading anchors only, and a row's HTML anchor is for finding it by
    search, not for linking (the repository's anchor audit holds links to
    headings)."""
    dtag = decl_tags.get(name)
    return dtag if dtag else f"`{escape_pipe(name)}`"


def md_backing(cell: str, decl_tags: dict[str, str]) -> str:
    r"""The backing cell, as Markdown: each `$\decl{name}$` becomes its
    tag, the row it names in the declarations table, and each citation
    group its bibliography keys (references.bib), since the guide is read
    outside the paper's own citation processing."""
    cell = DECL_SPAN_RE.sub(lambda m: md_decl(m.group(1), decl_tags), cell)
    return CITE_GROUP_RE.sub(
        lambda m: "cites " + "; ".join(f"`{k.strip().lstrip('@')}`"
                                       for k in m.group(1).split(";")), cell)


GUIDE_PATH = "reviewers-guide.md"


def render_guide(guide_rows: list[GuideRow], decl_tags: dict[str, str]) -> str:
    out = []
    out.append(
        "\n## Claims\n\n"
        "Every claim in the body carries a grey letter: the grade it was "
        "given, in the paper's own vocabulary, and what backs it — a "
        "declaration below, a citation (its key in `references.bib`), or the "
        "authors' say-so, named plainly rather than folded into prose. A "
        "*closed* claim is closed in the model's sense, mechanized or "
        "reasoned; a *cited* one is attested at its source; a *stipulated* "
        "one is given; and an *anonymous* one is a claim nothing backs yet. "
        + threshold_sentence(guide_rows) +
        " Check that the grade is right; that is the one thing this table "
        "asks a reviewer to judge. The artifact also proves results the "
        "paper does not discuss, corollaries and supporting theorems each "
        "tagged in the build by its rank and its role "
        "([`Checks/Tags.lean`](../../Checks/Tags.lean)), for a reviewer to "
        "explore.\n\n"
    )
    out.append("| Claim | Obligation | Section | Grade | Backing |\n")
    out.append("|:---|:---|:---|:---|:---|\n")
    for r in guide_rows:
        # A row whose obligation no paragraph carries — the abstract's,
        # which has no room for a letter — is listed all the same.
        out.append(
            f"| <a id=\"claim-{r.tag}\"></a>{r.tag} | {escape_pipe(r.obl_id)} "
            f"| {escape_pipe(r.section)} | {r.grade.words} "
            f"| {md_backing(r.backing_cell, decl_tags) if r.backing_cell else '—'} |\n"
        )
    return "".join(out)


def empty_statement_note(decl_rows: list[DeclRow]) -> str:
    """Say why a statement cell is empty, only as far as it is true: the
    preface must not claim "no doc-comment" for a row whose doc-comment
    was found and set aside."""
    set_aside = [r for r in decl_rows
                 if not r.statement and r.statement_source != "no-docstring"]
    if set_aside:
        return ("where it is empty, the declaration has no doc-comment, or "
                f"its first sentence could not be set in the table "
                f"({len(set_aside)} of {len(decl_rows)} rows).")
    return "where it is empty, the declaration has no doc-comment."


def render_declarations(decl_rows: list[DeclRow]) -> str:
    out = []
    out.append(
        "\n## Declarations\n\n"
        "Every Lean declaration a `[Dn]` tag points to, "
        "in order of first use. The statement column is the first "
        "sentence of the declaration's own doc-comment; "
        + empty_statement_note(decl_rows) + "\n\n"
    )
    out.append("| Tag | Statement | Name | File |\n")
    out.append("|:----|:----------|:-----|:-----|\n")
    for r in decl_rows:
        tag_cell = f'<a id="{r.tag}"></a>{r.tag}'
        name_cell = f"`{escape_pipe(r.name)}`"
        # Two levels up from docs/paper/ (this file's own directory) is
        # the repository root, where the Lean tree lives.
        rel = r.hit.path.as_posix()
        file_cell = f"[`{escape_pipe(rel)}:{r.hit.line}`](../../{rel}#L{r.hit.line})"
        out.append(f"| {tag_cell} | {escape_pipe(r.statement)} | {name_cell} | {file_cell} |\n")
    return "".join(out)


def render_reviewers_guide(guide_rows: list[GuideRow], decl_rows: list[DeclRow],
                           dependencies: str) -> str:
    """The reviewer's guide, one Markdown file in the repository beside the
    paper's sources, read in the repository or in the unpacked
    supplementary archive rather than in the PDF: the claims, the
    declarations and the dependencies. Its links are relative to
    docs/paper/, so they open wherever the repository is unpacked."""
    decl_tags = {r.name: r.tag for r in decl_rows}
    head = (
        "# Reviewer's guide\n\n"
        "The supplementary companion to *Factoring Trust: An Exact "
        "Representation of Verification*. The paper prints a grey letter "
        "beside each claim and a `[Dn]` tag beside each Lean declaration it "
        "cites; each is a row below, found by its tag, and a grouped tag "
        "such as [D85–87] or [D37,177] names each number in it, each its own "
        "row. Links to the Lean "
        "sources are relative to this file (`docs/paper/`), so they open in "
        "the repository and in the unpacked archive.\n\n"
        "- [Claims](#claims)\n"
        "- [Declarations](#declarations)\n"
        "- [How the results depend](#how-the-results-depend)\n"
    )
    return (GENERATED_HEADER + "\n" + head + render_guide(guide_rows, decl_tags)
            + render_declarations(decl_rows) + dependencies)


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

def render_map(guide_rows: list[GuideRow], decl_rows: list[DeclRow]) -> str:
    """The mapping from what an author writes to what a reader sees.

    The body names a declaration and an obligation; the printed `[Dn]` and
    the printed letter are assigned here and looked up by
    `_claim-filter.lua` while it renders. Tab-separated so the filter can
    read it with nothing but string operations."""
    out = [
        "# GENERATED — DO NOT EDIT.\n"
        "#   Regenerate with: python3 docs/paper/tools/make_appendices.py\n"
        "#   Read by _claim-filter.lua, which turns each \\claim{obligation}\n"
        "#   and \\decl{name} in the body into the tag named here.\n"
        "# kind\tkey\ttag\n"
    ]
    for r in guide_rows:
        if r.map_key:
            out.append(f"claim\t{r.map_key}\t{r.tag}\n")
    for d in decl_rows:
        out.append(f"decl\t{d.name}\t{d.tag}\n")
    return "".join(out)


# The Lean grade each guide grade is, in `Evidence.Grades.Grade`.
LEAN_GRADE = {
    "machine": "mechanized",
    "reader": "reasoned",
    "cited": "vouched",
    "directive": "given",
    "anonymous": "anonymous",
}


def verdict_tallies(kinds: list[str]) -> tuple[tuple[int, int, int, int], tuple[int, int, int, int]]:
    """Claims by bucket (given, anonymous, vouched, closed) under the
    machine-only and the reader-admitting policy, as `Evidence.Grades.bucket`
    assigns them: a reasoned or mechanized claim is vouched until the
    reader's re-run is admitted, and closed after."""
    given = kinds.count("directive")
    anon = kinds.count("anonymous")
    cited = kinds.count("cited")
    both = kinds.count("reader") + kinds.count("machine")
    return (given, anon, cited + both, 0), (given, anon, cited, both)


def render_verdict(kinds: list[str]) -> str:
    """The paper's verdict as a Lean theorem, its numbers and negations
    computed from the grades and checked by the kernel, so a wrong literal
    fails the build. The provenance threshold fails iff some claim is
    anonymous (`provenanceThreshold_iff_no_anonymous`); standing on the seeds
    fails iff some claim is anonymous or vouched under the policy
    (`standsOnSeeds_iff_no_vouched_no_anonymous`)."""
    machine, reader = verdict_tallies(kinds)
    n = len(kinds)

    def neg(fails: bool) -> str:
        return "¬ " if fails else ""

    def holds(t: tuple[int, int, int, int], seeds: bool) -> bool:
        return not (t[1] > 0 or (seeds and t[2] > 0))

    def ev(pol: str) -> str:
        return f"{pol} (evidence claims) (claimNodes claims)"

    return (
        f"/-- The paper's {n} claims by bucket (given, anonymous, vouched, closed),\n"
        "    admitting only the build. The generator writes the literals; the\n"
        "    kernel checks them in `verdict`. -/\n"
        f"def machineTally : Nat × Nat × Nat × Nat := {machine}\n"
        "\n"
        "/-- The same, admitting the reader's re-run as well. -/\n"
        f"def readerTally : Nat × Nat × Nat × Nat := {reader}\n"
        "\n"
        f"/-- **The verdict on the paper at its commit**, over its {n} claims:\n"
        "    the claims by bucket (given, anonymous, vouched, closed) under the\n"
        "    machine-only and the reader-admitting policy; whether its claims\n"
        "    meet the provenance threshold, and whether they stand on their\n"
        "    seeds, under each policy. The literals and the negations are\n"
        "    computed by the generator from the grades; the kernel checks\n"
        "    them. The tallies are stated by name, so that the statement does\n"
        "    not move with the counts. -/\n"
        "theorem verdict :\n"
        "    tally (verdicts machineOnly claims) = machineTally ∧\n"
        "    tally (verdicts readerAdmitting claims) = readerTally ∧\n"
        f"    {neg(not holds(machine, False))}ProvenanceThreshold (fun _ => true) id\n"
        f"      {ev('machineOnly')} ∧\n"
        f"    {neg(not holds(reader, False))}ProvenanceThreshold (fun _ => true) id\n"
        f"      {ev('readerAdmitting')} ∧\n"
        f"    {neg(not holds(machine, True))}StandsOnSeeds (fun _ => true) id (fun _ => true)\n"
        f"      {ev('machineOnly')} ∧\n"
        f"    {neg(not holds(reader, True))}StandsOnSeeds (fun _ => true) id (fun _ => true)\n"
        f"      {ev('readerAdmitting')} := by\n"
        "  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩\n"
        "  · rw [provenanceThreshold_iff_no_anonymous (closureOk := fun _ => true)]\n"
        "    decide +kernel\n"
        "  · rw [provenanceThreshold_iff_no_anonymous (closureOk := fun _ => true)]\n"
        "    decide +kernel\n"
        "  · rw [standsOnSeeds_iff_no_vouched_no_anonymous]\n"
        "    decide +kernel\n"
        "  · rw [standsOnSeeds_iff_no_vouched_no_anonymous]\n"
        "    decide +kernel\n"
    )


HYPOTHESIS_RE = re.compile(r"^register_hypothesis \S+ (\w+)", re.M)


def render_hypothesis_vars(checks: str) -> str:
    """The count of the hypotheses the build registers, with each class's
    count, as Quarto variables (`{{< var hypotheses.* >}}`), read from the
    `register_hypothesis` lines of `Checks.lean`, the registry
    `#hypothesis_scan` checks, so the prose that reports them cannot drift
    from the build; --check covers this file."""
    classes = HYPOTHESIS_RE.findall(checks)
    counts: dict[str, int] = {}
    for c in classes:
        counts[c] = counts.get(c, 0) + 1
    return ("hypotheses:\n"
            f"  count: {len(classes)}\n" +
            "".join(f"  {k}: {counts[k]}\n" for k in sorted(counts)))


def render_verdict_vars(guide_rows: list[GuideRow]) -> str:
    """The verdict's numbers for the prose, as Quarto variables
    (`_variables.yml`, read by `{{< var selfverdict.* >}}`): the claim
    count, the anonymous count, and both tallies, from the same
    `verdict_tallies` that writes `Evidence.SelfInstance.verdict`, so the
    sentence that reports the theorem cannot drift from it. The theorem
    and its pin remain the authority; --check covers this file."""
    kinds = [r.grade.kind for r in guide_rows]
    machine, reader = verdict_tallies(kinds)
    names = ("given", "anonymous", "vouched", "closed")

    def tally(t: tuple[int, int, int, int]) -> str:
        return "".join(f"    {k}: {v}\n" for k, v in zip(names, t))

    return (
        "# GENERATED — DO NOT EDIT.\n"
        "#   Regenerate with: python3 docs/paper/tools/make_appendices.py\n"
        "#   The numbers of Evidence.SelfInstance.verdict, for the prose.\n"
        "selfverdict:\n"
        f"  claims: {len(kinds)}\n"
        f"  anonymous: {kinds.count('anonymous')}\n"
        "  machine:\n" + tally(machine) +
        "  reader:\n" + tally(reader)
    )


def render_self_instance(guide_rows: list[GuideRow]) -> str:
    """The paper graded by its own model, as a Lean module.

    One entry per guide row, in the guide's order, so entry n is claim
    node n (`Evidence.Grades.claimNodes`) and carries that row's letter
    as a comment. Every row reaching here has one of the five known
    grades: an unrecognized `final:` is FATAL before any output."""
    entries = "\n".join(
        f'  ("{r.obl_id}", .{LEAN_GRADE[r.grade.kind]}){"," if i < len(guide_rows) - 1 else ""}'
        f'  -- {r.tag}'
        for i, r in enumerate(guide_rows))
    verdict = render_verdict([r.grade.kind for r in guide_rows])
    return (
        "-- GENERATED — DO NOT EDIT.\n"
        "--   Regenerate with: python3 docs/paper/tools/make_appendices.py\n"
        "--   Source: the claim markers in every section file index.qmd includes.\n"
        "import Evidence.Grades\n"
        "\n"
        "/-!\n"
        "# Evidence.SelfInstance — the paper, graded by its own model\n"
        "\n"
        "Generated from the paper's claim markers: one entry per claim of the\n"
        "reviewer's guide, in its order, with the claim's obligation id and\n"
        "grade. The first two theorems check by kernel evaluation that every claim's\n"
        "grade is `Evidence.classify`'s verdict on it, under the\n"
        "instantiation of `Evidence.Grades`: once admitting only the build as\n"
        "corroborator, once admitting the reader's re-run of an argument too.\n"
        "The third, `verdict`, states what the paper's claims sum to and whether\n"
        "they meet the provenance threshold and stand on their seeds.\n"
        "-/\n"
        "\n"
        "namespace Evidence.SelfInstance\n"
        "\n"
        "open Evidence Evidence.Grades\n"
        "\n"
        "/-- The paper's claims in the guide's order: obligation id and grade. -/\n"
        "def claims : List (String × Grade) := [\n"
        f"{entries}\n"
        "]\n"
        "\n"
        "/-- **The grades are the classifier's verdicts, admitting only the\n"
        "    build.** Given claims are given, anonymous ones\n"
        "    unestablished, and vouched, reasoned and mechanized ones vouched. -/\n"
        "theorem grades_machineOnly :\n"
        "    verdicts machineOnly claims = claims.map (fun c => c.2.bucket false) := by\n"
        "  decide +kernel\n"
        "\n"
        "/-- **The grades are the classifier's verdicts, admitting the reader's\n"
        "    re-run.** As `grades_machineOnly`, except that reasoned and\n"
        "    mechanized claims are closed. -/\n"
        "theorem grades_readerAdmitting :\n"
        "    verdicts readerAdmitting claims = claims.map (fun c => c.2.bucket true) := by\n"
        "  decide +kernel\n"
        "\n"
        f"{verdict}"
        "\n"
        "end Evidence.SelfInstance\n"
    )


def build_argparser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--paper-dir", default=None)
    p.add_argument("--lean-dir", default=None)
    p.add_argument("--build-dir", default=None,
                    help="where lake wrote the .ilean index; "
                         "default: <lean-dir>/.lake/build/lib/lean")
    p.add_argument("--check", action="store_true",
                    help="exit 1 if regenerating would change any output file; write nothing")
    p.add_argument("--threshold", action="store_true",
                    help="exit 1 if any claim is still anonymous — the paper's "
                         "own provenance threshold, which submission must reach")
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_argparser().parse_args(argv)
    script_dir = Path(__file__).resolve().parent
    paper_dir = Path(args.paper_dir).resolve() if args.paper_dir else script_dir.parent
    lean_dir = Path(args.lean_dir or os.environ.get("FT_LEAN_DIR")
                    or paper_dir.parent.parent).resolve()
    build_dir = Path(args.build_dir).resolve() if args.build_dir \
        else lean_dir / ".lake" / "build" / "lib" / "lean"

    index_qmd = paper_dir / "index.qmd"
    if not index_qmd.is_file():
        print(f"FATAL: {index_qmd} not found", file=sys.stderr)
        return 2

    files = include_order(index_qmd)

    anchor_violations = find_anchor_violations(authored(files))
    if anchor_violations:
        print("ANCHOR VIOLATION: \\claim{...}/\\decl{...} must be the entire "
              "content of its own $...$ span (see MACRO MECHANISM in this "
              "script's docstring and _claim-filter.lua):", file=sys.stderr)
        for f, lineno, span in anchor_violations:
            print(f"  {f.relative_to(paper_dir)}:{lineno}: {span}", file=sys.stderr)
        return 1

    markers, per_file_lines = extract_markers(files)
    bib_keys = load_bib_keys(paper_dir / "references.bib")
    index = build_decl_index(lean_dir, build_dir)
    if index.unindexed:
        print(f"FATAL: {len(index.unindexed)} declared-library source(s) have "
              f"no .ilean under {build_dir} — build the Lean tree before "
              "generating, since an index that does not cover the libraries "
              "cannot say a name is absent:", file=sys.stderr)
        for src in index.unindexed:
            print(f"  {src.as_posix()}", file=sys.stderr)
        return 1

    behind = index_problems(lean_dir, index, {})
    if behind:
        print(f"FATAL: the index has fallen behind its source at "
              f"{len(behind)} declaration(s); build the Lean tree first:", file=sys.stderr)
        for problem in behind:
            print(f"  {problem}", file=sys.stderr)
        return 1

    body_tags = extract_body_tags(files)
    guide_rows, decl_rows, unresolved, dangling = build_rows(
        markers, body_tags, bib_keys, index, lean_dir)
    if dangling:
        print(f"FATAL: {len(dangling)} claim tag(s) name an obligation no "
              "marker carries:", file=sys.stderr)
        for tag, diag in dangling:
            print(f"  {tag.where()}: \\claim{{{tag.key}}} — {diag}", file=sys.stderr)
        return 1
    if unresolved:
        print(f"FATAL: {len(unresolved)} declaration name(s) or file(s) "
              "resolve to nothing; a superscript must never point at "
              "backing the reader cannot open:", file=sys.stderr)
        for name, where, diag in unresolved:
            print(f"  {where}: {name} — {diag}", file=sys.stderr)
        return 1

    # A closed or cited grade the guide cannot back is a false claim: the
    # paper tells reviewers to trust the grade, so this is FATAL in every
    # mode (plain write, --check, --threshold), before anything is written —
    # in the same style as the dangling/unresolved FATALs above. Anonymous
    # rows are excluded on purpose (that is --threshold's own gate: a marker
    # can carry an unrecognized non-final status and still grade
    # "anonymous" with a note — see grade_marker), and "reader"/"directive"
    # rows never reach here at all, since backing_problem and grade.problem
    # are only ever set on a "machine"/"cited" row or an unrecognized
    # final: grade.
    unbacked = [r for r in guide_rows
                if r.grade.kind != "anonymous" and (r.backing_problem or r.grade.problem)]
    if unbacked:
        print(f"FATAL: {len(unbacked)} claim(s) grade lacks the backing it "
              "needs:", file=sys.stderr)
        for r in unbacked:
            reason = r.grade.problem or r.backing_problem
            print(f"  {r.loc}: obl:{r.obl_id} — {reason}", file=sys.stderr)
        return 1

    dependencies, dep_problems = render_dependencies(
        files, lean_dir, {r.name: r.tag for r in decl_rows})
    if dep_problems:
        print(f"FATAL: the dependency table does not match the paper's results:", file=sys.stderr)
        for p in dep_problems:
            print(f"  {p}", file=sys.stderr)
        return 1

    outputs = (
        (paper_dir / GUIDE_PATH, render_reviewers_guide(guide_rows, decl_rows, dependencies)),
        (paper_dir / "_tag-map.txt", render_map(guide_rows, decl_rows)),
        (lean_dir / "Evidence" / "SelfInstance.lean", render_self_instance(guide_rows)),
        (paper_dir / "_variables.yml", render_verdict_vars(guide_rows) +
         render_hypothesis_vars((lean_dir / "Checks.lean").read_text(encoding="utf-8"))),
    )

    if args.threshold:
        open_rows = anonymous_rows(guide_rows)
        if open_rows:
            print(f"BELOW THE THRESHOLD: {len(open_rows)} of {len(guide_rows)} "
                  "claims are anonymous — nothing backs them yet:", file=sys.stderr)
            for r in open_rows:
                print(f"  claim {r.tag} (obl:{r.obl_id}, {r.section})", file=sys.stderr)
            return 1
        print(f"OK: none of the {len(guide_rows)} claims is anonymous.")
        return 0

    if args.check:
        changed = [str(path) for path, text in outputs
                   if (path.read_text(encoding="utf-8") if path.is_file() else None) != text]
        if changed:
            print("STALE: regenerating would change: " + ", ".join(changed), file=sys.stderr)
            return 1
        print("OK: every generated file is current.")
        return 0

    for path, text in outputs:
        path.write_text(text, encoding="utf-8")

    print(f"markers found: {len(markers)}; "
          f"body tags: {sum(1 for b in body_tags if b.kind == 'claim')} claim, "
          f"{sum(1 for b in body_tags if b.kind == 'decl')} decl")
    for f in files:
        n = sum(1 for m in markers if m.file == f)
        print(f"  {f.relative_to(paper_dir)}: {n} marker(s), {per_file_lines.get(f, 0)} line(s)")
    print(f"declarations indexed: {len(index.decls)} under "
          f"{', '.join(index.roots)}")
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
    print(f"anonymous: {len(anonymous_rows(guide_rows))} of {len(guide_rows)}")
    for path, _ in outputs:
        print(f"wrote {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
