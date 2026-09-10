-- _claim-filter.lua — HTML-only rendering for \claim{tag} and \decl{Dn}.
--
-- \claim and \decl are defined in index.qmd as bare math \newcommand's
-- (beside the existing \lean), e.g.:
--   \newcommand{\claim}[1]{{}^{\color{gray}\mathsf{#1}}}
--   \newcommand{\decl}[1]{{}^{[\mathsf{#1}]}}
-- and, like \lean, are only ever invoked inside $...$ — a bare invocation
-- outside math is silently dropped by Pandoc's markdown reader (verified
-- empirically; this project's existing \lean{...} uses are all wrapped in
-- $...$ for exactly this reason).
--
-- That \newcommand definition alone is enough for PDF: pdflatex expands
-- it and \color/\mathsf are genuine LaTeX primitives (verified with a
-- throwaway `quarto render --to pdf`). It is NOT enough for HTML: the
-- ruling this implements (state/paper-type.yaml drafting_methodology,
-- 2026-09-10) requires the superscript be a real hyperlink into the
-- reviewer's guide / declarations appendix, and KaTeX (this project's
-- html-math-method) has no supported \href without an explicit "trust"
-- opt-in this project does not set. So HTML needs this filter.
--
-- MECHANISM: Pandoc's texmath reader pre-expands a document's bare
-- \newcommand definitions into every math span's *source text* at PARSE
-- TIME, before any Lua filter runs — so by the time this filter sees the
-- AST, a Math inline node's .text is no longer the literal "\claim{tag}"
-- but already the EXPANDED macro body, "{}^{\color{gray}\mathsf{tag}}".
-- The patterns below match that expanded form. If the \newcommand bodies
-- in index.qmd change, these two patterns must change with them — there
-- is no evaluator for that coupling beyond re-running the render check.
--
-- ANCHOR CONVENTION (load-bearing, not cosmetic): both patterns below are
-- anchored (^...$) against the ENTIRE math span, so they match only a
-- span whose whole content is one macro invocation. Write \claim{tag} in
-- its own span, immediately after the closing $ of any surrounding math
-- — `...text.$\Sigma_a$$\claim{tag}$` — never mixed into a larger one
-- (`$\Sigma_a\claim{tag}$` expands to a span this filter's pattern does
-- not match: KaTeX still renders the superscript, so nothing errors, but
-- the hyperlink is silently absent). make_appendices.py's --check
-- enforces this convention across every section file (see
-- find_anchor_violations in that script) — that is the evaluator for
-- this coupling; there is none inside Pandoc itself.
local function handle(el)
  if el.t ~= "Math" then return nil end
  if not quarto.doc.is_format("html") then return nil end

  local tag = el.text:match("^{}%^{\\color{gray}\\mathsf{(.-)}}$")
  if tag then
    return pandoc.RawInline(
      "html",
      '<sup class="claim"><a href="#rg-' .. tag .. '">' .. tag .. "</a></sup>"
    )
  end

  local dtag = el.text:match("^{}%^{%[\\mathsf{(.-)}%]}$")
  if dtag then
    return pandoc.RawInline(
      "html",
      '<sup class="decl"><a href="#decl-' .. dtag .. '">[' .. dtag .. "]</a></sup>"
    )
  end

  return nil
end

return { { Math = handle } }
