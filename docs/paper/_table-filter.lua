-- Lua filter: convert Pandoc tables from longtable to tabular
-- for twocolumn compatibility.
--
-- Quarto wraps tables in its own \begin{table} float with \caption.
-- We only need to replace longtable → tabular inside that float;
-- adding another table float would nest illegally.
--
-- EXCEPTION — tables too tall for any single page. A non-breaking
-- `{table}` float (or a `tabular` inside one) can only ever occupy one
-- page; a table with dozens of rows silently runs off the bottom, its
-- later rows overlapping whatever comes next (the generated Declarations
-- and Reviewer's Guide appendices, ~100 and ~68 rows). The only LaTeX
-- construct that paginates a table across pages is `longtable` left
-- unfloated and un-converted — but `longtable` refuses to run inside
-- `\twocolumn` mode at all ("longtable not in 1-column mode"). So a tall
-- table is pulled out of Quarto's FloatRefTarget wrapping entirely (its
-- own custom AST node, matched below) and set as a native longtable
-- bracketed in a one-column island, which also gives its columns the
-- full page width to wrap long declaration names in.

local TALL_TABLE_ROWS = 20  -- every hand-written table in the body runs
                            -- 2-13 rows; both generated appendix tables
                            -- run 60-100+ (measured empirically).

local function row_count(tbl)
  local n = 0
  if tbl.bodies then
    for _, body in ipairs(tbl.bodies) do
      n = n + #body.body
    end
  end
  return n
end

local function is_tall(tbl)
  return row_count(tbl) > TALL_TABLE_ROWS
end

-- A Lean declaration name, a file path, or an obligation id has no
-- spaces, so LaTeX treats it as one unbreakable word and lets it
-- overflow a narrow column rather than wrap. paper-type.yaml's
-- declaration_tags ruling: full names stay inline where the declaration
-- IS the content (a table's declaration column among them), "wrapping
-- or breaking at dots, never by overflowing" — the binding requirement
-- is the second clause, and a namespace name has at most one dot
-- (`Factoring.binding_forced_of_uniform_soundness`), so breaking there
-- alone still overflows on the long snake_case member name after it,
-- and a file reference (`Core/Model.lean:26`) overflows the
-- File column the same way on its own unbroken directory segment.
-- Underscores and slashes are Lean's and the filesystem's own word
-- separators, so they get the same treatment — and even a segment
-- between two such separators can still be a long, unbroken camelCase
-- or PascalCase run (`CollisionExtraction`, `trustSurface`), so a break
-- point also goes at every lower-to-upper transition. This runs both
-- for the `\texttt{}` a Code span becomes and the `\footnotesize
-- \textsf{}` the `\lean{}` macro expands to (index.qmd) — the two ways
-- a name reaches a table cell. \allowbreak (amsmath, already loaded by
-- template.tex) marks a silent break point with no visible hyphen, so
-- this changes wrapping only, never the printed text.
local function break_identifiers(latex)
  for _, cmd in ipairs({"texttt", "textsf"}) do
    latex = latex:gsub("(\\" .. cmd .. "%b{})", function(run)
      run = run:gsub("[._/]", "%0\\allowbreak ")
      run = run:gsub("(%l)(%u)", "%1\\allowbreak %2")
      return run
    end)
  end
  return latex
end

-- \lean{} (index.qmd: \newcommand{\lean}[1]{\footnotesize\textsf{#1}}) is
-- always invoked inside $...$ purely so Pandoc's markdown reader keeps
-- the bare macro instead of dropping it (see _claim-filter.lua's header
-- comment on the same convention for \claim/\decl) — the surrounding
-- math has no mathematical content of its own, so nothing is lost by
-- dropping the \(...\) once Pandoc has already done its parsing and
-- this filter is working the serialized LaTeX text directly. Dropping
-- it fixes two faults \footnotesize has inside real math mode: LaTeX
-- warns "Command \footnotesize invalid in math mode" and silently
-- drops it, so the name renders at the ambient (larger) size instead
-- of the intended smaller one — which is what pushed a two-name
-- declaration-column entry (Table IV, _02-model.qmd) over its column
-- width; and a discretionary break from \allowbreak (break_identifiers,
-- below) is unreliable inside a math formula's horizontal list, so a
-- name landing in math mode could still overflow even fully broken up.
-- Back in plain text mode, both apply normally, group-scoped so the
-- size reduction never bleeds into the rest of the cell.
local function fix_footnotesize_in_math(latex)
  return (latex:gsub("\\%(\\footnotesize\\textsf(%b{})\\%)",
                      "{\\footnotesize\\textsf%1}"))
end

function Table(tbl)
  if is_tall(tbl) then return nil end  -- handled by FloatRefTarget below

  local doc = pandoc.Pandoc({tbl})
  local latex = pandoc.write(doc, 'latex')

  -- longtable → tabular
  latex = latex:gsub("\\begin{longtable}", "\\begin{tabular}")
  latex = latex:gsub("\\end{longtable}", "\\end{tabular}")

  -- strip longtable-specific header/footer commands
  latex = latex:gsub("\\endfirsthead%s*\n?", "")
  latex = latex:gsub("\\endhead%s*\n?", "")
  latex = latex:gsub("\\endfoot%s*\n?", "")
  latex = latex:gsub("\\endlastfoot%s*\n?", "")

  -- strip longtable captions (Quarto provides its own)
  latex = latex:gsub("\\caption{.-}\\tabularnewline%s*\n?", "")

  -- Pandoc writes a longtable's \bottomrule into its \endlastfoot, right
  -- after the head; once the longtable markers are gone that rule would
  -- sit under the head, doubling the \midrule, and the table would end
  -- with none. Put it back at the foot.
  latex = latex:gsub("\\bottomrule\\noalign{}%s*\n", "", 1)
  latex = latex:gsub("\\end{tabular}", "\\bottomrule\\noalign{}\n\\end{tabular}")

  latex = fix_footnotesize_in_math(latex)
  latex = break_identifiers(latex)

  -- Tables set in \footnotesize, as IEEE's own tables are; the group keeps
  -- the size inside the table.
  latex = "{\\footnotesize\\noindent\n" .. latex .. "\\par}\n"

  return pandoc.RawBlock('latex', latex)
end

-- FloatRefTarget is Quarto's own custom AST node for every numbered,
-- cross-referenceable float (figure or table); matching it by name here
-- is the documented extension point (see quarto's crossref.lua, which
-- matches the very same name for its own resolution pass). Tables walk
-- bottom-up, so by the time this fires the Table() handler above has
-- already run on every table it left alone — is_tall() must agree with
-- what Table() decided, which is why both call the same helper.
function FloatRefTarget(float)
  if float.type ~= "Table" then return nil end
  local inner = float.content
  if not inner or inner.t ~= "Table" or not is_tall(inner) then return nil end

  if float.caption_long then
    local cap = float.caption_long
    local blocks
    if cap.t == "Div" then
      blocks = cap.content            -- a Div: unwrap to its Blocks
    elseif cap.t then
      blocks = pandoc.Blocks({cap})   -- one Block (Plain/Para/…): wrap it
    else
      blocks = cap                    -- already a Blocks list
    end
    inner.caption = pandoc.Caption(blocks)
  end

  local latex = pandoc.write(pandoc.Pandoc({inner}), 'latex')
  if float.identifier and float.identifier ~= "" then
    latex = latex:gsub("\\caption{", "\\caption{\\label{" .. float.identifier .. "}", 1)
  end
  latex = fix_footnotesize_in_math(latex)
  latex = break_identifiers(latex)

  return pandoc.Blocks({
    pandoc.RawBlock('latex', '\\onecolumn'),
    pandoc.RawBlock('latex', latex),
    pandoc.RawBlock('latex', '\\twocolumn'),
  })
end
