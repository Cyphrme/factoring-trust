-- _theorem-counter.lua — one counter for Definition, Theorem, Proposition and
-- Corollary in the HTML, matching _preamble.tex for the PDF.
--
-- Quarto numbers each of the four theorem kinds with its own counter and
-- offers no option to share one. This filter runs AFTER Quarto's crossref
-- pass (it is listed after `quarto` in _quarto.yml), when every block already
-- carries its per-kind number as plain text, and renumbers them 1, 2, 3 ...
-- in document order. It then rewrites each cross-reference link's number to
-- match. If Quarto's output shape changes (a theorem title no longer a
-- Strong inside a span.theorem-title, a reference no longer a quarto-xref
-- Link), the renumbering silently stops and the numbers revert to per-kind;
-- the render check is to look for two different kinds sharing a number.

local number = {}   -- block id -> shared number
local count = 0

local function is_block(el)
  return el.classes:includes('theorem') and el.identifier ~= ''
end

local function set_last_number(inlines, n)
  for i = #inlines, 1, -1 do
    if inlines[i].t == 'Str' and inlines[i].text:match('^%d+$') then
      inlines[i] = pandoc.Str(tostring(n))
      return true
    end
  end
  return false
end

function Pandoc(doc)
  -- pass 1: number the blocks in document order
  doc:walk({ Div = function(el)
    if is_block(el) then
      count = count + 1
      number[el.identifier] = count
    end
  end })
  -- pass 2: rewrite titles and references
  return doc:walk({
    Div = function(el)
      local n = number[el.identifier]
      if n == nil then return nil end
      return el:walk({ Span = function(sp)
        if sp.classes:includes('theorem-title') then
          return sp:walk({ Strong = function(st)
            set_last_number(st.content, n)
            return st
          end })
        end
      end })
    end,
    Link = function(l)
      if l.classes:includes('quarto-xref') then
        local n = number[l.target:match('^#(.+)$') or '']
        if n then
          set_last_number(l.content, n)
          return l
        end
      end
    end,
  })
end
