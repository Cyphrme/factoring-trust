TEX := pdflatex
BIB := bibtex
TEXFLAGS := -interaction=nonstopmode -halt-on-error
MAIN := main
BUNDLE := arxiv-bundle.tar.gz

.PHONY: all clean arxiv-bundle

all: $(MAIN).pdf

$(MAIN).pdf: $(MAIN).tex references.bib lmcs.cls alphaurl.bst figs/fig-venn.tex figs/fig-cube.tex figs/fig-cohesion-hierarchy.tex figs/fig-two-views.tex
	$(TEX) $(TEXFLAGS) $(MAIN).tex
	$(BIB) $(MAIN)
	$(TEX) $(TEXFLAGS) $(MAIN).tex
	$(TEX) $(TEXFLAGS) $(MAIN).tex

arxiv-bundle: $(MAIN).tex lmcs.cls alphaurl.bst references.bib figs/fig-venn.tex figs/fig-cube.tex figs/fig-cohesion-hierarchy.tex figs/fig-two-views.tex
	tar -czf $(BUNDLE) $(MAIN).tex lmcs.cls alphaurl.bst references.bib figs/fig-venn.tex figs/fig-cube.tex figs/fig-cohesion-hierarchy.tex figs/fig-two-views.tex

clean:
	rm -f $(MAIN).aux $(MAIN).bbl $(MAIN).blg $(MAIN).log $(MAIN).out $(MAIN).toc \
	      $(MAIN).fls $(MAIN).fdb_latexmk $(MAIN).pdf $(BUNDLE)
