-- Lua filter: convert Pandoc tables from longtable to tabular
-- for twocolumn compatibility.
--
-- Quarto wraps tables in its own \begin{table} float with \caption.
-- We only need to replace longtable → tabular inside that float;
-- adding another table float would nest illegally.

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
