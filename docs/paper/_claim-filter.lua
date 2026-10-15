-- _claim-filter.lua — turn what the author writes into what the reader sees.
--
-- The body names things: \claim{<obligation id>} and \decl{<Lean name>}.
-- What prints is a short tag — a letter, or [Dn] — and which tag that is
-- depends on nothing but where the paragraph sits. So the author never
-- writes a number, and moving a paragraph moves its numbering with it.
--
-- make_appendices.py, which runs as this project's pre-render step, does
-- the assigning: it walks the same files in the same order, letters every
-- obligation marker and numbers every declaration by first use, writes the
-- reviewer's guide (reviewers-guide.md) in that order, and leaves the
-- mapping in _tag-map.txt for this filter to read. One assignment, two
-- readers — this file never decides a number, so the guide and the body
-- cannot disagree.
--
-- In the PDF, a run of adjacent declaration tags prints as one tag, as
-- IEEE compresses a run of citations: [D85]--[D87] as [D85–87], [D37] and
-- [D177] as [D37,177]. See group_decls below. The guide keeps one row per
-- number, so every number a grouped tag names is a row there.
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
-- MECHANISM: Pandoc's texmath reader pre-expands a document's bare
-- \newcommand definitions into every math span's *source text* at PARSE
-- TIME, before any Lua filter runs — so by the time this filter sees the
-- AST, a Math inline node's .text is no longer the literal "\claim{tag}"
-- but already the EXPANDED macro body, "{}^{\color{gray}\mathsf{tag}}".
-- The patterns below match that expanded form. If the \newcommand bodies
-- in index.qmd change, these two patterns must change with them — there
-- is no evaluator for that coupling beyond re-running the render check.
--
-- WHY IT RUNS FOR PDF TOO, where the plain macro used to be left alone:
-- the printed tag is no longer what the author typed, so every format
-- needs the substitution. HTML gets a real hyperlink, which KaTeX cannot
-- produce on its own (it has no supported \href without a "trust" opt-in
-- this project does not set). LaTeX keeps the expanded math — \color and
-- \mathsf are genuine primitives there — and gains the anchor the
-- reviewer's guide links back to, which the hand-written {#p-x} span used
-- to supply before the tags were derived.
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

local MAP_FILE = "_tag-map.txt"

local tags = nil     -- { claim = {key -> printed}, decl = {name -> Dn} }
local met = {}       -- obligation id -> how many of its tags we have passed

-- The map sits beside index.qmd. Pandoc's working directory is not
-- guaranteed to be that directory, so ask Quarto and Pandoc where the
-- document came from before falling back to the current one.
local function map_candidates()
  local out = { MAP_FILE }
  if quarto and quarto.project and quarto.project.directory then
    table.insert(out, quarto.project.directory .. "/" .. MAP_FILE)
  end
  local inputs = PANDOC_STATE and PANDOC_STATE.input_files
  if inputs and inputs[1] then
    table.insert(out, pandoc.path.directory(inputs[1]) .. "/" .. MAP_FILE)
  end
  return out
end

local function load_map()
  local tried = {}
  for _, path in ipairs(map_candidates()) do
    local fh = io.open(path, "r")
    if fh then
      local map = { claim = {}, decl = {} }
      for line in fh:lines() do
        if line:sub(1, 1) ~= "#" then
          local kind, key, tag = line:match("^(%a+)\t([^\t]+)\t(%S+)$")
          if kind and map[kind] then map[kind][key] = tag end
        end
      end
      fh:close()
      return map
    end
    table.insert(tried, path)
  end
  error(MAP_FILE .. " not found (tried " .. table.concat(tried, ", ") ..
        "); it is written by this project's pre-render step, "
        .. "docs/paper/tools/make_appendices.py")
end

local function printed(kind, key, wrote)
  tags = tags or load_map()
  local tag = tags[kind][key]
  if not tag then
    error("\\" .. kind .. "{" .. wrote .. "} names nothing the pre-render "
          .. "step assigned a tag; regenerate " .. MAP_FILE)
  end
  return tag
end

-- The forms a substituted tag takes in LaTeX, shared by the Math-node
-- path below (handle) and the raw-text path (handle_raw) a raw `{=latex}`
-- block needs instead — see that function's header comment for why.
--
-- As printed, both marks are set small and light so that they stay out of
-- the reader's way: 5.5pt sans serif in 50% grey (dark enough to survive
-- print), pulled in by a thin negative kern. A claim prints its letter, a
-- declaration run its bracketed tag.
local MARK = "\\fontsize{5.5}{6}\\selectfont\\sffamily\\color{black!50}"

local function claim_latex(letter)
  return "\\mkern-1mu{}^{\\text{" .. MARK .. letter .. "}}"
end

-- decl_latex is the form a declaration takes between the substitution and
-- the grouping pass, which reads it back (DECL_DONE below); decl_print is
-- the form that prints, from a tag grouped_dtag has written in math
-- (D85\text{--}87, D37,177) and is here set as text.
local function decl_latex(dtag)
  return "{}^{[\\mathsf{" .. dtag .. "}]}"
end

local function decl_print(gtag)
  gtag = gtag:gsub("\\text{%-%-}", "--"):gsub(",", ",\\,")
  return "\\mkern-1mu{}^{\\text{" .. MARK .. "[" .. gtag .. "]}}"
end

-- One printed tag for a run of declaration tags (each "D<n>"): the numbers
-- ascending, each repeat dropped, three or more consecutive numbers as a
-- range and the rest separated by commas, the D written once — D85–87,
-- D37,177, D2,3, D24–26,40. Inside \mathsf the comma is still math
-- punctuation, so TeX sets the thin space after it.
local function grouped_dtag(dtags)
  local nums, seen = {}, {}
  for _, d in ipairs(dtags) do
    local n = tonumber(d:match("^D(%d+)$"))
    if not seen[n] then seen[n] = true; table.insert(nums, n) end
  end
  table.sort(nums)
  local parts, i = {}, 1
  while i <= #nums do
    local j = i
    while j < #nums and nums[j + 1] == nums[j] + 1 do j = j + 1 end
    if j - i >= 2 then
      table.insert(parts, nums[i] .. "\\text{--}" .. nums[j])
    else
      for k = i, j do table.insert(parts, tostring(nums[k])) end
    end
    i = j + 1
  end
  return "D" .. table.concat(parts, ",")
end

local function claim(wrote)
  met[wrote] = (met[wrote] or 0) + 1
  local letter = printed("claim", wrote .. "#" .. met[wrote], wrote)
  if quarto.doc.is_format("html") then
    return pandoc.RawInline("html",
      '<sup class="claim" id="p-' .. letter .. '"><a href="#rg-' .. letter ..
      '">' .. letter .. "</a></sup>")
  end
  local math = pandoc.Math("InlineMath", claim_latex(letter))
  if quarto.doc.is_format("latex") then
    return { pandoc.RawInline("latex", "\\protect\\hypertarget{p-" .. letter .. "}{}"),
             math }
  end
  return math
end

local function decl(wrote)
  local dtag = printed("decl", wrote, wrote)
  if quarto.doc.is_format("html") then
    return pandoc.RawInline("html",
      '<sup class="decl"><a href="#decl-' .. dtag .. '">[' .. dtag .. "]</a></sup>")
  end
  return pandoc.Math("InlineMath", decl_latex(dtag))
end

local function handle(el)
  if el.t ~= "Math" then return nil end

  local wrote = el.text:match("^{}%^{\\color{gray}\\mathsf{(.-)}}$")
  if wrote then return claim(wrote) end

  wrote = el.text:match("^{}%^{%[\\mathsf{(.-)}%]}$")
  if wrote then return decl(wrote) end

  return nil
end

-- A raw `{=latex}` block or inline span (a figure caption, or any other
-- LaTeX island a section writes) is never walked as a Math node: Pandoc
-- treats its content as opaque text and passes it straight to the LaTeX
-- writer, so `handle` above — which only fires on a parsed Math AST
-- node — never sees a `\claim`/`\decl` written inside one, and it reaches
-- pdflatex unsubstituted (docs/paper/tools/check_tags.py's `pdf` check
-- catches the symptom: the bare Lean name, still fed to \mathsf, gets its
-- underscores eaten as TeX subscripts and comes out mangled). This runs
-- the same substitution over that raw text directly, sharing load_map,
-- printed and met with the Math-node path so numbering stays one
-- assignment across both — the ANCHOR CONVENTION above still applies: a
-- tag must sit in its own `$...$` span, exactly as make_appendices.py's
-- find_anchor_violations already requires everywhere else. HTML never
-- reaches this: Pandoc drops a `{=latex}` raw node entirely when the
-- output format isn't latex, which is why a caption meant for both
-- formats is written as plain Markdown for HTML and raw LaTeX for PDF
-- (_03-grammar.qmd's paired .content-visible blocks).
local function substitute_raw(text)
  -- A run of adjacent tags, $\decl{a}$$\decl{b}$..., is one printed tag.
  local out, pos = {}, 1
  while true do
    local s, e, wrote = text:find("%$\\decl{([^}]-)}%$", pos)
    if not s then break end
    table.insert(out, text:sub(pos, s - 1))
    local run = { printed("decl", wrote, wrote) }
    while true do
      local s2, e2, w2 = text:find("^%$\\decl{([^}]-)}%$", e + 1)
      if not s2 then break end
      table.insert(run, printed("decl", w2, w2))
      e = e2
    end
    table.insert(out, "$" .. decl_print(grouped_dtag(run)) .. "$")
    pos = e + 1
  end
  table.insert(out, text:sub(pos))
  text = table.concat(out)
  text = text:gsub("%$\\claim{([^}]-)}%$", function(wrote)
    met[wrote] = (met[wrote] or 0) + 1
    local letter = printed("claim", wrote .. "#" .. met[wrote], wrote)
    return "\\protect\\hypertarget{p-" .. letter .. "}{}$" .. claim_latex(letter) .. "$"
  end)
  return text
end

local function handle_raw(el)
  if el.format ~= "latex" or not quarto.doc.is_format("latex") then return nil end
  local substituted = substitute_raw(el.text)
  if substituted == el.text then return nil end
  if el.t == "RawBlock" then return pandoc.RawBlock("latex", substituted) end
  return pandoc.RawInline("latex", substituted)
end

-- The PDF's grouping pass, run after the substitution above has turned
-- every \decl into its tag: a run of adjacent tag spans, nothing between
-- them, becomes one span (grouped_dtag), and every tag, alone or grouped,
-- takes its printed form (decl_print). HTML keeps one linked
-- tag per declaration, each a link to its own row, which is also what
-- check_tags.py reads.
local DECL_DONE = "^{}%^{%[\\mathsf{(D%d+)}%]}$"

local function group_decls(inlines)
  if not quarto.doc.is_format("latex") then return nil end
  local out, i, changed = pandoc.Inlines({}), 1, false
  while i <= #inlines do
    local el = inlines[i]
    local d = el.t == "Math" and el.text:match(DECL_DONE)
    if d then
      local run, j = { d }, i + 1
      while j <= #inlines and inlines[j].t == "Math" do
        local d2 = inlines[j].text:match(DECL_DONE)
        if not d2 then break end
        table.insert(run, d2); j = j + 1
      end
      out:insert(pandoc.Math("InlineMath", decl_print(grouped_dtag(run))))
      changed = true
      i = j
    else
      out:insert(el); i = i + 1
    end
  end
  if changed then return out end
  return nil
end

return { { Math = handle, RawBlock = handle_raw, RawInline = handle_raw },
         { Inlines = group_decls } }
