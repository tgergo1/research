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
- The manuscript of `hypercube-gray-codes` (revision 10) was published by the researcher as a
  preprint on Zenodo (version v1, 2026-12-08, doi:10.5281/zenodo.24967687); its results R1–R17
  record `publication.state: PREPRINT`. No result is peer reviewed.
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
- Research project `square-zero-laplacian-parity` (parity of Hamiltonian paths in graphs
  whose Laplacian squares to zero over F_2), created on 2026-12-08 from the attempt record of
  `hypercube-gray-codes`: project record with two proof drafts (**R1**, **R2**, both
  `EXPLORATORY`: written proofs not yet checked by the researcher; novelty unassessed) and
  empty Lean modules. Nothing is formalized.
- Research project `hypercube-gray-codes` (symmetric Hamiltonian cycles of the hypercube and
  the number of 7-bit Gray codes): Lean development in `Research.Projects.HypercubeGrayCodes`,
  project record, experiments, and manuscript draft. Following the researcher's
  statement-correspondence review on 2026-12-07 (commit `1a1b2205e7b6c2f188dece4160006bd605e07669`),
  **R1** (dihedral cycle-stabilizer embedding, cyclic index-`≤ 2` rotation subgroup, universal
  divisibilities including `8! ∣ a(7)` and the sharper `2^(n - ⌈log₂ n⌉ - 1) n! ∣ a(n)` bound for
  `n ≥ 3`, and non-vacuity `a(n) > 0` for `n ≥ 1`) is `FORMALLY_VERIFIED` within the formalized
  action of `B n` (the classical identification `B n = Aut(Q_n)` remains external to Lean).
  All formalized declarations of the conditional deductions (**R3**, **R5**, **R11**, **R14**,
  **R17**) and partially formalized results (**R7**, **R9**, **R12**, **R15**) have likewise been
  statement-reviewed (`formalization.state: IN_PROGRESS`); R3 and R5 are `PROOF_CANDIDATE`
  (written proofs checked by the researcher on 2026-12-06), and R14 since the researcher's check
  of 2026-12-07, which found gaps in the proofs of R7, R9, R11, R12, R15 and R17; these were
  corrected (with changes to the statements of R7(3), R7(5), R9(3), R12(3) and R15(4)) and
  re-checked by the researcher the same day, so R7, R9, R11, R12, R15 and R17 are also
  `PROOF_CANDIDATE`. The proof
  of 8 · 8! ∣ a(7) needs only three parities, with a parity certificate, and each input rests
  on two independent programs. Exact orbit and
  matrix-rank computations (**R2**, **R4**, **R6**, **R8**, **R10** parts 1–4, **R13**, **R16**)
  and heuristic Monte Carlo SIS estimates (**R10** part 5) remain `EXPLORATORY` (`NOT_STARTED`).
