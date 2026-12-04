# Build the manuscript and an arXiv source package.
# Copyright (c) 2026 Gergely Várhelyi-Tóth. Licensed under Apache-2.0 (see LICENSING.md).
#
#   make          build main.pdf (latexmk, pdfLaTeX + BibTeX)
#   make publish  copy main.pdf to ../pdf/<directory name>.pdf, the copy that is
#                 committed and linked from the top-level README
#   make arxiv    build arxiv-submission.tar.gz and test that it compiles without BibTeX
#   make clean    remove auxiliary files

MAIN    := main
# The PDF omits its dates and trailer ID, so that the same source and TeX Live give a
# byte-identical file; CI uses this to check that committed PDFs match their source.
LATEXMK := latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
           -usepretex='\pdfinfoomitdate=1 \pdftrailerid{}'
PUBLISHED := ../pdf/$(notdir $(CURDIR)).pdf
ARXIV   := build/arxiv
CHECK   := build/arxiv-check

.PHONY: all publish arxiv clean

all: $(MAIN).pdf

$(MAIN).pdf: $(MAIN).tex references.bib $(wildcard figures/*)
	$(LATEXMK) $(MAIN).tex

publish: $(MAIN).pdf
	mkdir -p $(dir $(PUBLISHED))
	cp $(MAIN).pdf $(PUBLISHED)

# arXiv does not run BibTeX, so the generated .bbl file is included.
arxiv: $(MAIN).pdf
	rm -rf $(ARXIV) $(CHECK) arxiv-submission.tar.gz
	mkdir -p $(ARXIV) $(CHECK)
	cp $(MAIN).tex $(MAIN).bbl $(ARXIV)/
	if [ -d figures ]; then cp -R figures $(ARXIV)/; fi
	tar -czf arxiv-submission.tar.gz -C $(ARXIV) .
	tar -xzf arxiv-submission.tar.gz -C $(CHECK)
	cd $(CHECK) && pdflatex -interaction=nonstopmode -halt-on-error $(MAIN).tex >/dev/null \
	  && pdflatex -interaction=nonstopmode -halt-on-error $(MAIN).tex >/dev/null
	@echo "arxiv-submission.tar.gz compiles from a clean directory."
	@echo "Before uploading, remove comments that should not become public."

clean:
	-latexmk -C $(MAIN).tex
	rm -rf build arxiv-submission.tar.gz $(MAIN).bbl
