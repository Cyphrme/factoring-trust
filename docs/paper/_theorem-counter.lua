-- _theorem-counter.lua — one counter for Definition, Theorem, Proposition and
-- Corollary in the HTML, matching _preamble.tex for the PDF.
--
-- Quarto numbers each of the four theorem kinds with its own counter and
-- offers no option to share one. This filter runs AFTER Quarto's crossref
-- pass (it is listed after `quarto` in _quarto.yml), when every block already
-- carries its per-kind number as plain text, and renumbers them 1, 2, 3 ...
-- in document order. It then rewrites each cross-reference link's number to
-- match. If Quarto's output shape changes (a theorem title no longer a
-- Strong inside a span.theorem-title), the render fails with the id of the
-- block whose title could not be rewritten, rather than leaving per-kind
-- numbers behind. Only ids prefixed thm-, def-, prp- and cor- are renumbered,
-- the four kinds _preamble.tex aliases; lemmas and the like keep Quarto's.

local number = {}   -- block id -> shared number
local count = 0

local function is_block(el)
  local id = el.identifier
  return el.classes:includes('theorem') and
    (id:match('^thm%-') or id:match('^def%-') or id:match('^prp%-') or id:match('^cor%-')) ~= nil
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
      local done = false
      local out = el:walk({ Span = function(sp)
        if sp.classes:includes('theorem-title') then
          return sp:walk({ Strong = function(st)
            if set_last_number(st.content, n) then done = true end
            return st
          end })
        end
      end })
      if not done then
        error('_theorem-counter.lua: no number to rewrite in the title of ' .. el.identifier)
      end
      return out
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
