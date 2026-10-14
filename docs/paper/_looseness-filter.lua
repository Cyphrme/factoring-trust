-- _looseness-filter.lua: set each paragraph one line shorter where TeX can.
--
-- \looseness=-1 asks TeX to break a paragraph into one line fewer than
-- its best breaking, when it can do so within the paragraph's own glue:
-- the words close up toward their minimum spacing (and microtype's
-- expansion), never past it, and a paragraph that cannot lose a line is
-- set as before. The font, its size, the leading and the margins are
-- untouched; this is the copy editor's last-line pull, applied to every
-- paragraph so that none depends on where an edit leaves it.
-- PDF only: HTML has no paragraph breaking to tighten.

function Para(el)
  if not quarto.doc.is_format("latex") then return nil end
  el.content:insert(1, pandoc.RawInline("latex", "\\looseness=-1 "))
  return el
end
