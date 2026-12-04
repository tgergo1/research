# Papers

Manuscripts derived from this repository, one directory per paper:
`papers/<short-name>/`. [`template/`](template/) contains a LaTeX template suitable for
mathematical research articles and arXiv submission. The PDFs of the manuscripts listed in
the top-level [`README.md`](../README.md) are committed in [`pdf/`](pdf/).

## Starting a manuscript

```sh
cp -R papers/template papers/<short-name>
cd papers/<short-name>
make            # builds main.pdf with latexmk (pdfLaTeX + BibTeX)
```

Requirements: a TeX distribution with `latexmk`, for example TeX Live (Linux:
`texlive-latex-extra`, `texlive-fonts-recommended`, `latexmk`; macOS: MacTeX or
`brew install --cask mactex-no-gui`). No proprietary software is needed. The template
uses only the standard packages `amsart`, `amsmath`, `amssymb`, `amsthm`, `mathtools`,
`enumitem`, `hyperref` and `cleveref`, all part of TeX Live.

## Committed PDFs

`make publish` builds `main.pdf` and copies it to `papers/pdf/<short-name>.pdf`. Commit
that file together with any change to the source, and list the manuscript in the section
"Papers" of the top-level `README.md` with its status. The build omits the PDF's dates and
trailer ID, so the same source and the same TeX Live give a byte-identical file. The
`Papers` workflow rebuilds every PDF in `pdf/` with the TeX Live 2023 of Ubuntu 24.04 and
fails if a committed PDF differs from the one built from the committed source. Build the
PDF with that TeX Live (for example in an Ubuntu 24.04 container) or let the check show
the difference; a PDF built with another TeX Live is correct in content but will not be
byte-identical.

## Contents of a manuscript

Every manuscript contains:

- the author block with the affiliation "Independent Researcher, Budapest, Hungary" and
  the ORCID iD;
- MSC 2020 classification and keywords;
- a **formal verification and reproducibility statement** that names exactly which
  results are formally verified (with the archived version and declaration names) and
  which are not;
- an **AI usage declaration** consistent with the project's `ai-contributions.md` and
  with the venue's policy;
- only references that have been checked against the original source.

## arXiv source package

```sh
make arxiv      # produces arxiv-submission.tar.gz
```

The package contains `main.tex`, the generated `main.bbl` (arXiv does not run BibTeX),
and the `figures/` directory if present. Before uploading, unpack it in an empty
directory and check that `pdflatex main && pdflatex main` succeeds, and remove comments
that should not become public. The procedure for submission is in
[`PUBLISHING.md`](../PUBLISHING.md), section 5.

## Linking papers and formal proofs

See [`PUBLISHING.md`](../PUBLISHING.md), section 7.
