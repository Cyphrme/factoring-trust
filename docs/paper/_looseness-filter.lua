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
