# A machine-checked subexponential algorithm for counting Hamiltonian cycles

Paper (draft, December 2026): [paper.pdf](paper.pdf), source [paper.tex](paper.tex), bibliography
[references.bib](references.bib). Build with `make` (pdflatex + bibtex).

**Result.** A Lean 4 proof, without `sorry` and with only the axioms `propext`,
`Classical.choice`, `Quot.sound`, that one deterministic query machine counts the directed
Hamiltonian cycles of every digraph on n vertices with degrees at most Δ within
2^(C Δ n/√log n) · τ operations, τ being the cost of one query to the tables of a network.
The proof composes Lemma 8 and the clique recursion of Anthropic's formalised ETH paper
([anthropics/formal-math](https://github.com/anthropics/formal-math), `eth/`, commit 487d559)
with a cancellation over cycle covers, a lemma that splits the sign of a permutation between
clusters, and a network whose value is the count.

**Where the proofs are.** [tgergo1/hamiltonian-cycle-in-polynomial-time](https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time),
folder `lean/rounds` (`Rounds/CycleCount.lean`, `NetworkLevel.lean`, `HamNetwork.lean`,
`Rounds/CountArith.lean`, `TheoremF.lean`; main theorem `Rounds.TheoremF.count_ham_cycles`).
The research notes behind it are `papers/hamiltonian-cycle-count.md` there.

**Not new, and caveats.** The statement was published first by Wu and Wang (arXiv 2611.02548)
from a different, unverified hypothesis. The ETH paper's mathematics has not been reviewed by a
person; the table lookups are an oracle; the bound is galactic. All four are stated in the paper.
