TEX := pdflatex
BIB := bibtex
TEXFLAGS := -interaction=nonstopmode -halt-on-error
MAIN := main
BUNDLE := arxiv-bundle.tar.gz

FIGS := figs/fig-grades.tex figs/fig-admission.tex figs/fig-trace.tex

.PHONY: all clean arxiv-bundle

all: $(MAIN).pdf

$(MAIN).pdf: $(MAIN).tex $(FIGS) references.bib lmcs.cls alphaurl.bst
	$(TEX) $(TEXFLAGS) $(MAIN).tex
	$(BIB) $(MAIN)
	$(TEX) $(TEXFLAGS) $(MAIN).tex
	$(TEX) $(TEXFLAGS) $(MAIN).tex

arxiv-bundle: $(MAIN).pdf
	tar -czf $(BUNDLE) $(MAIN).tex $(MAIN).bbl $(FIGS) lmcs.cls alphaurl.bst references.bib

clean:
	rm -f $(MAIN).aux $(MAIN).bbl $(MAIN).blg $(MAIN).log $(MAIN).out $(MAIN).toc \
	      $(MAIN).fls $(MAIN).fdb_latexmk $(MAIN).pdf $(BUNDLE)
