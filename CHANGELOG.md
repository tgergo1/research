# Changelog

All notable changes to this repository are recorded here. Each archived release lists
the results it contains and their statuses. Versions follow the scheme in
[`PUBLISHING.md`](PUBLISHING.md), section 3.

## [Unreleased]

### Added

- Repository infrastructure for mathematical research: Lean 4 (v4.36.0) and Mathlib
  (v4.36.0) Lake project with a verified library `Research` and an `Exploratory`
  library; verification gate (`scripts/verify`) with build, source scan, axiom audit,
  kernel replay and metadata checks; `scripts/audit`, `scripts/new-project` and
  `scripts/selftest` with deliberately defective test fixtures. The axiom audit also
  reports a definitions fingerprint for each declaration (the definitions of this
  repository that its statement uses), and `scripts/verify` fails when a definition used by
  a reviewed statement changes after its review.
- Policies: `METHODOLOGY.md`, `VERIFICATION.md`, `AI_POLICY.md`, `AGENTS.md`,
  `PUBLISHING.md`, `CONTRIBUTING.md`, `LICENSING.md`.
- Templates for research projects, conjectures, theorems, proof attempts, research log
  entries, AI contribution records and verification reports; LaTeX paper template.
- Citation metadata (`CITATION.cff`) and Zenodo metadata (`.zenodo.json`); Zenodo
  integration is not yet enabled.
- Continuous integration for verification, exploratory builds, metadata and the paper
  template.
- Committed PDFs of the manuscripts in `papers/pdf/`, listed with their status in the
  section "Papers" of `README.md`. `make publish` builds them reproducibly (no dates or
  trailer ID), and the `Papers` workflow, now pinned to Ubuntu 24.04, fails when a
  committed PDF differs from the PDF built from the committed source.
- The manuscript of `hamiltonian-cycles-mod4` was published by the researcher as a preprint on
  Zenodo (version v1, 2026-12-04, doi:10.5281/zenodo.24824443); its results record
  `publication.state: PREPRINT`. No result is peer reviewed, and no archival release of this
  repository has been made.
- Infrastructure smoke test `Research.Common.InfrastructureCheck` (not a mathematical
  contribution).

- Research project `hamiltonian-cycles-mod4` (the number of Hamiltonian cycles of a cubic
  bipartite graph modulo 4): Lean development in `Research/Projects/HamiltonianCyclesMod4`,
  project record, experiments and manuscript draft. After the researcher's statement review
  of 2026-12-03 the results R1 to R6, R11 and R15 are `FORMALLY_VERIFIED`, with definitions
  fingerprints; after the researcher's check of the written proofs, R7 to R10, R12 to R14
  and R16 are `FORMALIZATION_IN_PROGRESS`; K1 is a conjecture (`PROPOSED`). No result is
  independently reviewed or published.
- Research project `hamiltonian-cycle-count` (counting Hamiltonian cycles through the grouping
  lemma of a formalised ETH development): Lean proofs of R1 to R4 in
  `Research/Projects/HamiltonianCycleCount` (including a copy of a definition from
  anthropics/formal-math under Apache-2.0, listed in `LICENSING.md`), project record and
  manuscript draft. R1 to R4 are `FORMALLY_VERIFIED` after the researcher's second statement
  review of 2026-12-03 (the first was set aside because it did not record a reading of the
  definitions). R5 and R6 are `EXPLORATORY`; they are proved in Lean only in an external repository, on
  top of an unreviewed development.
- Research project `hypercube-gray-codes` (symmetric Hamiltonian cycles of the hypercube and
  the number of 7-bit Gray codes): a written proof that the stabilizer of a Hamiltonian cycle
  of Q_n has order at most 2^(⌊log₂ n⌋+2), so that 8! divides the unknown number a(7) (R1);
  a computation of the orbits with stabilizer of order 8 and 16 for n ≤ 7 (R2); and the
  consequence that 4 · 8! divides a(7) (R3); the orbits with stabilizer of order 4 for
  n ≤ 7 (R4) and the consequence that 8 · 8! divides a(7) (R5). All five are `EXPLORATORY`.
  R1 has a Lean formalization in `Research.Projects.HypercubeGrayCodes` (stabilizer bound,
  divisibility, 8! ∣ a(7), and 0 < a(7)) whose statement correspondence awaits review
  (formalization `IN_PROGRESS`). After an external review: R1 part 4 (the sharper bound
  from Lemma 3.2 of Gregor, Merino and Mütze, quoted, n ≥ 3); proofs of the quotient
  correspondences and an argument that R5 needs only the residues computed; a second, exact
  counter; a Burnside check against the published numbers of orbits for n ≤ 6; and the
  distribution of the orbits of Q_6 by stabilizer order (R6, `EXPLORATORY`).
