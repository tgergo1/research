# Background and known results

## Known results

- **Exact counting.** Counting Hamiltonian cycles is #P-hard. The classical algorithms take
  time `2^n` up to polynomial factors: dynamic programming over subsets (Held and Karp, 1962)
  and inclusion–exclusion in polynomial space (Karp, 1982). Full references are in the
  manuscript's bibliography.
- **The same bound, conditionally.** M. Wu and M. Wang, *Counting Feedback Vertex Sets of All
  Sizes in Subexponential Time, Conditionally*, arXiv:2611.02548v1 (submitted 2 November
  2026), Section 8, Corollary 1: assuming their Hypothesis 1, which is Theorem D.1 of OpenAI's
  preprint "The Exponential Time Hypothesis is False" (a theorem on Boolean tensor networks
  with ring entries), directed Hamilton cycles are counted deterministically in
  `poly(n+m) 2^O(s/√log(s+2))` time with `s = n(1 + log₂(1 + m/n))`. This contains the
  statement of R5 (and of its degree-free form), from a different and unverified hypothesis.
  Their Appendix E.1 uses the cancellation of R1, citing G. S. Staples, *Hamiltonian Cycle
  Enumeration via Fermion–Zeon Convolution*, Int. J. Theor. Phys. 56 (2017) 3923–3934 (as
  cited by Wu and Wang; not seen). Checked against arxiv.org/abs/2611.02548 and its HTML
  version on 2026-12-03.
- **The foundation.** Claude (Anthropic), *A 2^o(n) Time Algorithm for 3-SAT* (2026), with a
  Lean 4 development in [anthropics/formal-math](https://github.com/anthropics/formal-math),
  folder `eth/`. Its main theorem claims a deterministic algorithm counting the satisfying
  assignments of k-CNF formulas in time `2^o(n)`, which would refute the Exponential Time
  Hypothesis. As far as is known to the researcher, neither the paper nor the definitions of
  the development have been reviewed by a person. This project uses only two internal theorems
  of the development (its grouping lemma and its clique recursion), as kernel-checked Lean
  theorems; it does not use the claim about ETH.

## Related work

- Formally verified graph algorithms: M. Abdulaziz, T. Ammer, P. Lammich, A. Rimpapa,
  *IsaGraphLib: Formally Verified Efficient Graph Algorithms in Isabelle/HOL*,
  arXiv:2611.20039v2 (abstract read on 2026-12-03): reachability, shortest paths, spanning
  trees, matching, flows; no Hamiltonian cycle or travelling salesman algorithm is listed.

## Literature search record

Searches concerning the claim that no running-time bound below `2^n` for exactly counting
Hamiltonian cycles had been machine-checked before.

| Date | Source | Query | Outcome |
|---|---|---|---|
| 2026-12-03 | Web search | formally verified Held-Karp algorithm Hamiltonian cycle running time Isabelle OR Coq OR Lean | Expository pages on Held–Karp; IsaGraphLib (arXiv:2611.20039); nothing machine-checked on Hamiltonian cycle counting |
| 2026-12-03 | Web search | machine-checked running time exponential algorithm counting Hamiltonian cycles formalization | Algorithm papers only (Björklund and others), none formalised |
| 2026-12-03 | Web search | Isabelle AFP travelling salesman dynamic programming verified complexity | AFP entry Monad_Memo_DP (memoised dynamic programming, not Held–Karp running time); nothing relevant |
| 2026-12-03 | Web search | Lean formalization exact exponential algorithm time complexity verified "Hamiltonian" | Nothing relevant |
| 2026-12-03 | Web search | verified running time analysis Isabelle Imperative HOL time monad exponential algorithm subset dynamic programming | "Verifying Asymptotic Time Complexity of Imperative Programs in Isabelle" (arXiv:1802.01336; title only seen) and similar; no Hamiltonian cycle counting |
| 2026-12-03 | arXiv:2611.20039 | abstract | No Hamiltonian cycle algorithm |
| 2026-12-03 | github.com/anthropics/formal-math, HEAD 6bb031d | file names and README, searched for "Hamilton" | Only `vp-vnp/` (circuit lower bound for the Hamiltonian cycle polynomial); no running-time result for Hamiltonian cycles |

Limits: a short web search, not a systematic review; no review database (MathSciNet,
zbMATH Open) was used, and the Isabelle AFP, the Coq/Rocq and HOL libraries and Lean's Reservoir
were not searched item by item. The outcome supports only "we did not find a machine-checked
bound of this kind", not a claim of priority.

R2 and R3 were not searched for; their novelty is not assessed.

## Attribution notes

- The module `Research/Projects/HamiltonianCycleCount/Network.lean` copies Definition 2 and
  supporting definitions from `eth/` of anthropics/formal-math (Apache 2.0, Copyright 2026
  Anthropic, PBC), with the original licence header and a list of changes.
- R5 and R6 rest on the grouping lemma and the clique recursion of that development.
