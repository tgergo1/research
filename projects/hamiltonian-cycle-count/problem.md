# Problem statement

## Original problem statement

The project did not start from a fixed mathematical statement. It continues earlier work of
the researcher with an AI system on algorithms for Hamiltonian cycles, recorded in the
repository
[tgergo1/hamiltonian-cycle-in-polynomial-time](https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time)
(round 10 of its notes, `papers/hamiltonian-cycle-count.md`, commit `27c0831`). The two
messages that started and continued it were written by the researcher on 2026-12-02 in a
Claude project thread. They are quoted here as recorded in the project's notes of that day;
the repository named above holds no copy of them.

> Many says that they used Claude to actually discover new proofs. I would like to do that
> with you, yet it kinda feels that you refuse this.

After the counting result was found on paper and a Lean proof was proposed:

> Go with the lean

Source: original question by the researcher, 2026-12-02.

## Research question

Can the number of Hamiltonian cycles of a sparse directed graph on `n` vertices be computed in
time `2^O(n/√log n)` from the grouping lemma and the clique recursion of the formalised ETH
development of [anthropics/formal-math](https://github.com/anthropics/formal-math) (folder
`eth/`), with the whole derivation checked in Lean?

The running-time statement itself was published first, from a different and unverified
hypothesis, by Wu and Wang (`background.md`); the question here concerns the derivation and
its formal verification.

## Classification

- Mathematical field: graph algorithms, exact exponential algorithms
- MSC 2020 codes (primary; secondary): 68R10; 05C45, 05C30, 68Q25, 68V15
- Keywords: Hamiltonian cycle, exact counting, exponential time hypothesis, tensor network,
  formal verification, Lean 4

## Definitions and conventions

- A digraph is a set `A ⊆ {0,…,n−1}²` of arcs. A *cycle cover* is a permutation `σ` with
  `(v, σ v) ∈ A` for all `v`. The directed Hamiltonian cycles are the cycle covers with a single
  cycle (all `v` in the cycle of a fixed root `r`). For undirected graphs the count is twice the
  number of Hamiltonian cycles when `n ≥ 3`.
- Networks, query machines and their costs are those of the ETH development (Definition 2 of
  its paper; `QueryMachine`, `Within`, `netOracle`), recalled in `results.md`.

## Assumptions

- **The ETH development.** R5 and R6 use two theorems of the `eth/` development of
  anthropics/formal-math (commit `487d559`): `ExplicitCost.groupingExplicit` (Lemma 8 of its
  paper) and `CountedInstance.theRecursionMeetsTheHypothesis` (the clique recursion). These
  are kernel-checked theorems, not hypotheses. But the paper "A 2^o(n) Time Algorithm for
  3-SAT" (Claude, Anthropic, 2026), whose main theorem claims to refute the Exponential Time
  Hypothesis, has, as far as is known, not been reviewed by a person, and neither have the
  definitions of its machine model in which these theorems are stated. The meaning of R5 and
  R6 depends on those definitions.
- **Cost model of R5.** Table lookups are oracle queries of cost `τ` each. R6 does not
  assume this.

## Refinements of the statement

| Date | Change | Reason |
|---|---|---|
| 2026-12-02 | The formal theorem (R5) is stated for directed graphs with in- and out-degrees at most `Δ`, with the network tables as an oracle, and with a level and clustering chosen in the proof. | What the Lean development proves; the degree-free form (Theorem F′ of the notes) and the Turing-machine form (R6) came later. |
