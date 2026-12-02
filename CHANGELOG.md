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
  `scripts/selftest` with deliberately defective test fixtures.
- Policies: `METHODOLOGY.md`, `VERIFICATION.md`, `AI_POLICY.md`, `AGENTS.md`,
  `PUBLISHING.md`, `CONTRIBUTING.md`, `LICENSING.md`.
- Templates for research projects, conjectures, theorems, proof attempts, research log
  entries, AI contribution records and verification reports; LaTeX paper template.
- Citation metadata (`CITATION.cff`) and Zenodo metadata (`.zenodo.json`); Zenodo
  integration is not yet enabled.
- Continuous integration for verification, exploratory builds, metadata and the paper
  template, on the researcher's self-hosted runner Ithaka (fork pull requests excluded;
  `CI_RUNS_ON` selects GitHub-hosted runners instead).
- Infrastructure smoke test `Research.Common.InfrastructureCheck` (not a mathematical
  contribution).

No research results have been recorded yet.
