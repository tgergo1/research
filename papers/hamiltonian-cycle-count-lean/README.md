# A machine-checked subexponential algorithm for counting Hamiltonian cycles

Paper (draft, December 2026): source [main.tex](main.tex), bibliography
[references.bib](references.bib). Build with `make` (latexmk); the PDF is not committed.

**Status in this repository (2026-12-03).** This draft was written before the repository had
its present structure and has only been moved here. It does **not** yet meet the
requirements of [`papers/README.md`](../README.md):

- it has no project under `projects/`, and its Lean development is not in this repository
  (it is in the repository named below, for Lean 4.33.1, and depends on a package of
  `anthropics/formal-math`), so nothing in it is formally verified in the sense of
  [`VERIFICATION.md`](../../VERIFICATION.md);
- its bibliography has not been checked entry by entry against the sources under the rules
  of this repository;
- it uses the plain article class, and has no verification statement and no declaration on
  the use of artificial intelligence in the form of the template. The work was done with an
  AI system (Claude, Anthropic), which also drafted the paper.

The only changes made in the move are the file name (`paper.tex` became `main.tex`) and the
Makefile of the template.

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
