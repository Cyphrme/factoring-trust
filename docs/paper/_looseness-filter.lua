-- _looseness-filter.lua: set each paragraph one line shorter where TeX can.
--
-- \looseness=-1 asks TeX to break a paragraph into one line fewer than
-- its best breaking, when it can do so within the paragraph's own glue:
-- the words close up toward their minimum spacing (and microtype's
-- expansion), never past it, and a paragraph that cannot lose a line is
-- set as before. The font, its size, the leading and the margins are
-- untouched; this is the copy editor's last-line pull, applied to every
-- paragraph so that none depends on where an edit leaves it.
-- A tight list's items are Plain blocks, not Para, and each is a
-- paragraph to TeX all the same, so they get the same pull.
-- A caption is a paragraph too: a figure's, written as raw LaTeX in its
-- section, and a table's, which Quarto holds on its float node.
-- PDF only: HTML has no paragraph breaking to tighten.

local function pull(el)
  el.content:insert(1, pandoc.RawInline("latex", "\\looseness=-1 "))
  return el
end

function Para(el)
  if not quarto.doc.is_format("latex") then return nil end
  return pull(el)
end

local function pull_items(list)
  if not quarto.doc.is_format("latex") then return nil end
  for _, item in ipairs(list.content) do
    if item[1] and item[1].t == "Plain" then pull(item[1]) end
  end
  return list
end

BulletList = pull_items
OrderedList = pull_items

function RawBlock(el)
  if el.format ~= "latex" or not quarto.doc.is_format("latex") then return nil end
  local text, n = el.text:gsub("\\caption{(\\label%b{})", "\\caption{%1\\looseness=-1 ")
  if n == 0 then
    text, n = el.text:gsub("\\caption{", "\\caption{\\looseness=-1 ")
  end
  if n == 0 then return nil end
  return pandoc.RawBlock("latex", text)
end

function FloatRefTarget(float)
  if not quarto.doc.is_format("latex") or not float.caption_long then return nil end
  local cap = float.caption_long
  local first = cap.t and (cap.t == "Div" and cap.content[1] or cap) or cap[1]
  if first and (first.t == "Plain" or first.t == "Para") then
    pull(first)
    return float
  end
end
