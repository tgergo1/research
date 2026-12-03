# Licensing

This repository uses two licences for original material, chosen according to the kind
of material. Nothing in this file overrides the licence of third-party material.

## 1. Apache License 2.0: software and formal proofs

The following original material is licensed under the Apache License, Version 2.0
(full text in [`LICENSE`](LICENSE)):

- Lean source code (`*.lean`), including formal statements and formal proofs, and the
  Lake configuration (`lakefile.toml`, `lean-toolchain`);
- scripts and programs (`scripts/`, code in `experiments/` and in
  `projects/*/experiments/`), schemas (`schemas/`), and continuous-integration
  configuration (`.github/`);
- build files of the paper template (`papers/template/Makefile`).

SPDX identifier: `Apache-2.0`.

## 2. CC BY 4.0: research documentation and manuscripts

The following original material is licensed under the Creative Commons Attribution 4.0
International licence (full text in [`LICENSE-CC-BY-4.0`](LICENSE-CC-BY-4.0)):

- research documentation: Markdown files, including project documentation, research
  logs, proofs written in natural language, verification reports and the policies in
  the repository root;
- manuscripts and their LaTeX sources (`papers/`), figures and tables;
- project metadata (`projects/*/metadata.yaml`) and bibliographic files (`*.bib`), to
  the extent that they are protectable.

SPDX identifier: `CC-BY-4.0`. Attribution should name the author, Gergely
Várhelyi-Tóth, and the source, preferably by citing an archived version (see
[`CITATION.cff`](CITATION.cff) and [`PUBLISHING.md`](PUBLISHING.md)).

If a file does not fall clearly into one of the categories above, a licence notice in
the file itself decides; otherwise program code is covered by section 1 and prose by
section 2.

## 3. Mathematical facts and ideas

Copyright and these licences apply to the expression of the material: the text, code,
figures and their arrangement. They do not confer ownership of mathematical facts,
theorems, proofs as ideas, methods or concepts, which may be used freely, subject to
the scholarly obligation to attribute them. Accordingly:

- this repository claims no ownership of results that originate elsewhere; such
  results are attributed to their sources in each project's `background.md` and
  `references.bib`;
- a formalization in this repository of a result due to others is licensed as code
  under section 1, while the credit for the result remains with its originators;
- a statement that a result is new is a scientific claim, governed by
  [`METHODOLOGY.md`](METHODOLOGY.md), not by any licence.

## 4. Third-party material

- **Lean 4** and **Mathlib** (and Mathlib's dependencies: Batteries, Aesop, Qq,
  ProofWidgets, import-graph, LeanSearchClient, Plausible, lean4-cli) are dependencies,
  fetched at the revisions pinned in `lake-manifest.json`. They are not redistributed in
  this repository and remain under their own licences (Apache License 2.0 for Lean 4
  and Mathlib).
- **`Research/Projects/HamiltonianCycleCount/Network.lean`** is a modified copy of parts of
  the `eth/` development of [anthropics/formal-math](https://github.com/anthropics/formal-math)
  (commit `487d55985d80f85f6b749248c513ec43eae38336`; files named in the file's header),
  Copyright 2026 Anthropic, PBC, licensed under the Apache License 2.0. Its changes are
  listed in the file's header. The `eth/` folder carries a `NOTICE` file; as section 4(d)
  of the Apache License 2.0 requires, the attribution notices from it that pertain to the
  copied code are reproduced in the header of `Network.lean`.
- Material incorporated from other sources (quotations, figures, data, code) must
  carry its original licence and attribution at the point of use, and must be
  compatible with redistribution in this repository.
- The licence texts in `LICENSE` and `LICENSE-CC-BY-4.0` are reproduced verbatim from
  their publishers.

## 5. Contributions

Contributions are accepted under the same terms: code under Apache-2.0 and
documentation under CC-BY-4.0 (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).
