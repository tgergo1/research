# Results

Precise statements of the results of this project. Statuses are in
[`metadata.yaml`](metadata.yaml); the Lean declarations, the statement correspondence and the record of its
review (given 2026-12-03 and set aside the same day; no result is formally verified) are in [`verification.md`](verification.md). Numbering in the manuscript
[`papers/hamiltonian-cycle-count-lean`](../../papers/hamiltonian-cycle-count-lean/): R1 =
Lemma 4, R2 = Lemma 5, R3 = Lemma 6, R4 = the arithmetic of Section 6, R5 = Theorem 1, R6 =
Remark in Section 1.

Conventions: `V` is a finite linearly ordered set, `r ∈ V` a root, `Adj` a relation on `V`.
A *cycle cover* is a permutation `σ` of `V` with `Adj(v, σ v)` for all `v`. For a cycle cover
`σ`, `𝒰(σ)` is the family of sets `U ⊆ V \ {r}` with `σ(U) = U`; `inv(σ|U)` is the number of
inversions of `σ` restricted to `U`.

<a id="r1"></a>
## R1 (Lemma, cancellation over cycle covers)

Proved here (proof in `proof.md`); formalised in this repository. The identity is known
(`background.md`).

    Σ_σ Σ_{U ∈ 𝒰(σ)} (−1)^(|U| + inv(σ|U)) = #{σ cycle cover : every v lies in the cycle of r}.

More generally, for every weight `w` on permutations, the left side with the factor `w(σ)`
equals the sum of `w(σ)` over the cycle covers with a single cycle. Also: on a finite linear
order, the sign of a permutation is `(−1)` to the number of its inversions.

<a id="r2"></a>
## R2 (Lemma, the inversions split between interval clusters)

Proved here; formalised in this repository. Novelty not assessed.

Let `cl : V → {0,…,g−1}` be monotone (its fibres, the *clusters*, are intervals). For a finite
set `D` of arcs `(i, j)` let `N_D(a,c)` be the number of arcs of `D` with tail in cluster `a`
and head in cluster `c`, `inv(D)` the number of pairs of arcs `(i,j), (i',j')` with `i < i'`,
`j' < j`, and `loc_D(a)` the number of such pairs with both heads in cluster `a`, plus the
number with both tails in cluster `a` and `cl(j') < cl(j)`. Then

    inv(D) = Σ_a loc_D(a) + Σ_{a<b} Σ_{c>d} N_D(a,c) N_D(b,d).

Together with R1: the number of single-cycle covers equals the sum, over cycle covers `σ`
and `U ∈ 𝒰(σ)`, of `(−1)` to the power `|U| + Σ_a loc_D(a) + Σ_{a<b} Σ_{c>d} N_D(a,c) N_D(b,d)`,
where `D = {(v, σ v) : v ∈ U}`.

<a id="r3"></a>
## R3 (Lemma, the Hamiltonian network)

Proved here; formalised in this repository, with a copy of Definition 2 of the ETH
development. Novelty not assessed.

For an arc set `A` on `{0,…,n−1}`, a root `r` and clusters `cl` with `g` values, the network
`hamNet cl A r` (defined in `proof.md` and in the manuscript, Section 5) is a network in the
sense of Definition 2 of the ETH paper with `B = 1`. If `cl` is monotone, its value is the
number of directed Hamiltonian cycles of `A`. Its total satisfies `U ≤ 4|A| + g³`. If all in-
and out-degrees are at most `Δ` and every cluster has at most `s` vertices, it is a network
with `P = (6Δ+1)s + g² + 1` and `B = 1`.

<a id="r4"></a>
## R4 (Lemma, the arithmetic)

Proved here; formalised in this repository. No mathematical interest on its own: it turns the
explicit cost of the grouping lemma at the chosen level into `2^(C Δ n/√(log₂ n)) τ`. Exact
statement: `CountArith.arith` (see `verification.md`).

<a id="r5"></a>
## R5 (Theorem F, oracle form)

Proved, and formalised **outside this repository** on top of the `eth/` development of
anthropics/formal-math (`verification.md`). The statement is known: Wu and Wang derived the
same kind of bound from a different, unverified hypothesis (`background.md`).

There are a query machine `M` whose steps are polynomial-time and constants `C, n₀` such that
for every `n ≥ n₀`, `Δ ≥ 1`, `τ ≥ 1` and every arc set `A` on `{0,…,n−1}` with in- and
out-degrees at most `Δ`, there are a level `ℓ` and a clustering for which `M`, with the
tables of `hamNet cl A r` as an oracle at cost `τ` per query, outputs the number of directed
Hamiltonian cycles of `A` within `T ≤ 2^(C Δ n/√(log₂ n)) · τ` operations.

**Assumptions** (from `problem.md`): the cost of computing the table entries is not counted
(oracle model); "operations" and "polynomial-time" are in the sense of the machine model of
the ETH development, which has not been reviewed by a person.

<a id="r6"></a>
## R6 (Theorem F on one Turing machine)

Proved, and formalised **outside this repository** on top of the `eth/` development
(`verification.md`). There are a Turing machine (Mathlib's `Turing.TM2ComputableAux` model,
finite alphabets) and constants `C, n₀` such that for every digraph on `n ≥ n₀` vertices with
in- and out-degrees at most `Δ ≥ 1`, the machine started on the word `1^n 0 1^Δ 0` followed by
the adjacency matrix halts within `⌊2^(C Δ n/√(log₂ n))⌋` steps with the number of directed
Hamiltonian cycles in binary (Mathlib's `Nat.bits`, lowest bit first). All steps are counted, including reading the input and
computing every table entry. Lean: `Rounds.CountMachine.count_machine`.
