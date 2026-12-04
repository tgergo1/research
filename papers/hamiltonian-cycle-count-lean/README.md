# A machine-checked subexponential algorithm for counting Hamiltonian cycles

Paper (draft, December 2026): source [main.tex](main.tex), bibliography
[references.bib](references.bib). Build with `make` (latexmk). The PDF built from the present source is
[`../pdf/hamiltonian-cycle-count-lean.pdf`](../pdf/hamiltonian-cycle-count-lean.pdf) (`make publish`).
Project: [`projects/hamiltonian-cycle-count`](../../projects/hamiltonian-cycle-count/).

**Result.** A Lean 4 proof, without `sorry` and with only the axioms `propext`,
`Classical.choice`, `Quot.sound`, that one deterministic query machine counts the directed
Hamiltonian cycles of every digraph on n vertices with degrees at most Δ within
2^(C Δ n/√log n) · τ operations, **in a cost model where each query to the tables of a network
costs τ and computing the tables costs nothing**. A later Lean proof in the same external
repository (`count_machine`) removes that assumption; the paper mentions it in a remark only.

**Where the proofs are.**

- In this repository (Lean 4.36.0, pass `scripts/verify`; formally verified after the
  researcher's second statement review of 2026-12-03, see the project's `verification.md`):
  the cancellation, the split of the
  sign, the network and its value, and the arithmetic, in
  `Research/Projects/HamiltonianCycleCount/` (results R1 to R4 of the project).
- Only in [tgergo1/hamiltonian-cycle-in-polynomial-time](https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time),
  `lean/rounds` (Lean 4.33.1): the composition with the ETH development and the main theorem
  `Rounds.TheoremF.count_ham_cycles` (R5), and `Rounds.CountMachine.count_machine` (R6). They
  import about 1,050 modules of `eth/` of [anthropics/formal-math](https://github.com/anthropics/formal-math)
  (commit 487d559), which is built with another Lean and Mathlib and cannot be a dependency of
  this repository. See the project's `verification.md` for the rebuild of 2026-12-03.

**Caveats, all stated in the paper.**

- The foundation is unreviewed: the ETH paper ("A 2^o(n) Time Algorithm for 3-SAT", Claude,
  Anthropic, 2026) claims to refute ETH, and neither it nor the definitions of its Lean
  development have been reviewed by a person. The paper does not use the ETH claim, but the
  main theorem is stated in the development's definitions.
- Not new: the running-time statement is Corollary 1 of M. Wu and M. Wang, arXiv:2611.02548,
  from a different, unverified hypothesis.
- The claim that no such bound had been machine-checked before is now backed only by a short,
  recorded search (project `background.md`) and is phrased as "we did not find one".
- The constants are impractically large.

**Still missing before submission** (requirements of [`papers/README.md`](../README.md)):
the template's `amsart` class, author block with ORCID, MSC codes and keywords; the
a human-readable proof of the remark "Without the oracle" (R6) and a review of the `eth/` definitions that
Theorem 1 uses (the researcher reported on 2026-12-03 that they had read the written proofs
and found no issues); an archived version. The bibliography entries were checked on 2026-12-03 only for Wu–Wang, IsaGraphLib and
the formal-math repository; the classical references were not re-checked at the source.
