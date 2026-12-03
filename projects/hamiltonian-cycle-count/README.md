# Counting Hamiltonian cycles through the grouping lemma of a formalised ETH development

| | |
|---|---|
| Project identifier | `hamiltonian-cycle-count` |
| Lean namespace | `Research.Projects.HamiltonianCycleCount` (verified: `Research/Projects/HamiltonianCycleCount.lean`; exploratory: `Exploratory/HamiltonianCycleCount.lean`) |
| Created | 2026-12-03 |
| Status | See [`metadata.yaml`](metadata.yaml), which is the authoritative record |

## Research question

Can the number of Hamiltonian cycles of a sparse directed graph be computed in time
`2^O(n/√log n)` from the grouping lemma and clique recursion of the formalised ETH development
of [anthropics/formal-math](https://github.com/anthropics/formal-math), with the whole
derivation checked in Lean? The original prompts are in [`problem.md`](problem.md).

## Contents

| File | Purpose |
|---|---|
| [`metadata.yaml`](metadata.yaml) | Machine-readable status of the project and of each result |
| [`problem.md`](problem.md) | Original problem statement, field, MSC codes, assumptions |
| [`background.md`](background.md) | Known results, literature, attribution |
| [`conjectures.md`](conjectures.md) | Proposed statements that are not proved |
| [`results.md`](results.md) | Precise statements of results, with status |
| [`proof.md`](proof.md) | Human-readable proofs |
| [`research-log.md`](research-log.md) | Dated log of work, including unsuccessful approaches |
| [`ai-contributions.md`](ai-contributions.md) | Record of material AI contributions |
| [`verification.md`](verification.md) | Formal verification record and statement correspondence |
| [`references.bib`](references.bib) | Bibliography (verified entries only) |
| [`attempts/`](attempts/) | Unsuccessful or superseded proof attempts worth keeping |
| [`experiments/`](experiments/) | Computational experiments for this project |

## Summary of current state

As of 2026-12-03 (statuses in [`metadata.yaml`](metadata.yaml)):

- **Complete Lean proofs in this repository, not formally verified** (they pass
  `scripts/verify`; the statement review of 2026-12-03 was set aside the same day at the
  researcher's request, pending a review that reads the definitions, see
  [`verification.md`](verification.md)): R1 (cancellation over cycle covers),
  R2 (split of the inversions between clusters), R3 (the Hamiltonian network, stated with a
  copy of Definition 2 of the ETH development), R4 (the arithmetic of the bound).
- **Formal proofs outside this repository**: R5 (Theorem F with table queries at cost `τ`)
  and R6 (the same as one Turing machine, all steps counted) are proved in Lean only in
  [tgergo1/hamiltonian-cycle-in-polynomial-time](https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time),
  `lean/rounds`, on Lean 4.33.1, because they import the `eth/` development of
  anthropics/formal-math, which cannot be a dependency of this Lake package. See
  [`verification.md`](verification.md) for why and for their build.
- **Not reviewed:** the ETH paper ("A 2^o(n) Time Algorithm for 3-SAT", Claude, Anthropic,
  2026) claims to refute the Exponential Time Hypothesis; neither that claim nor the machine
  model in which R5 and R6 are stated has been reviewed by a person. R5 and R6 do not use the
  claim about ETH, but their meaning depends on those definitions.
- **Not new:** the running-time statement is Corollary 1 of Wu and Wang, arXiv:2611.02548,
  from a different, unverified hypothesis.
- Manuscript: [`papers/hamiltonian-cycle-count-lean`](../../papers/hamiltonian-cycle-count-lean/).
