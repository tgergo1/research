# Proofs

Human-readable proofs of the results in [`results.md`](results.md). They were written by an
AI system (see [`ai-contributions.md`](ai-contributions.md)). On 2026-12-03 the researcher
reported that they had read them and found no issues, without notes per proof
([`verification.md`](verification.md), "Second statement review of 2026-12-03"). The proofs of
R5 and R6 below are not complete human-readable proofs: R5 uses two theorems of the unreviewed
`eth/` development as black boxes, and R6 is only described. The manuscript
[`papers/hamiltonian-cycle-count-lean`](../../papers/hamiltonian-cycle-count-lean/) contains
the same proofs with more detail; the formal proofs are listed in
[`verification.md`](verification.md).

<a id="proof-of-r1"></a>
## Proof of R1

A permutation of a set of `u` elements with `κ` cycles has sign `(−1)^(u−κ)`, and the sign is
`(−1)^inv`. So the summand for `(σ, U)` is `(−1)^κ(σ,U)`, where `κ(σ,U)` is the number of
cycles of `σ` inside `U`. If some vertex `w` is not in the cycle of `r`, then
`U ↦ U △ O_w`, where `O_w` is the orbit of `w`, is a fixed-point-free involution on `𝒰(σ)`
that changes `κ` by one, so the inner sum vanishes. Otherwise `𝒰(σ) = {∅}` and the inner sum
is 1. The weighted form follows in the same way, since `w(σ)` does not depend on `U`.

<a id="proof-of-r2"></a>
## Proof of R2

Take an inversion: tails `i < i'` and heads `j' < j`. If both heads lie in one cluster, it is
counted in the first part of `loc` and nowhere else. Otherwise `cl(j') < cl(j)`, because the
clusters are intervals. If both tails then lie in one cluster, it is counted in the second
part of `loc`. Otherwise `cl(i) < cl(i')`, and it is counted exactly once in
`N_D(cl i, cl j) N_D(cl i', cl j')`. Conversely every pair counted on the right is an
inversion, because `cl` is monotone. The combined identity is R1 applied with
`inv(σ|U) = inv(D)` for `D = {(v, σ v) : v ∈ U}`.

<a id="proof-of-r3"></a>
## Proof of R3

*The network.* Node `a` holds one bit `use(e)` for every arc `e ∈ A` with an end in cluster
`a` and one bit `fl(v)` ("`v ∈ U`") for every vertex `v` of cluster `a`. `W_a` is 0 unless
every vertex of `a` has exactly one used arc out and one in, used arcs with both ends in `a`
join vertices of equal flavour, and the root has flavour 0; otherwise it is
`(−1)^(#{v ∈ a : fl(v) = 1} + loc_{D_a}(a))`, where `D_a` is the set of used arcs with an end
in `a` whose end in `a` has flavour 1. For `a < b`, `Ψ_ab` is 0 unless both nodes agree, for
every arc between the two clusters, on "used" and "used, with its end here of flavour 1";
otherwise it is `(−1)^(Σ_{c>d} (N_{D_a}(a,c) mod 2) N_{D_b}(b,d))`. It factors through
`c_ab = 2|E_ab| + g` bits: node `a` sends its view of the arcs between the clusters and its `g`
parities. All values are 0 or ±1, so `B = 1`.

*The value.* Compare the value with the combined identity of R2 through a bijection between
nonzero terms: `(σ, U)` is sent to the settings that record which arcs `σ` uses and which
vertices lie in `U`. These settings are locally valid and the views agree because `U` is
`σ`-invariant; the product of the tables is the summand of R2 by the locality of `loc` and `N`.
Conversely, settings with a nonzero product are locally valid and agree pairwise; reading every
arc's bit at its tail's node defines a successor function, which is injective because every
in-degree is one, hence a permutation `σ`, and the flavours define a `σ`-invariant `U` avoiding
`r`. The encoding is injective.

*The sizes.* Every arc between two clusters is counted from both ends with two bits, which
gives `4|A|`; the parities add `g` per ordered pair, fewer than `g³` in all. Under the degree
bound every node has at most `2Δs` arcs with an end in it and at most `s` vertices, so
`P_a ≤ (2Δ+1)s`; and `Σ_b c_ab ≤ 2·2Δs + g(g−1) ≤ 4Δs + g²`. Both are at most
`(6Δ+1)s + g² + 1`.

<a id="proof-of-r4"></a>
## Proof of R4

Elementary estimates; the route is in Section 6 of the manuscript ("The arithmetic"). With
`K^25 ≤ n ≤ K^(25 C₀)`, `g = 3K⁸`, `gP ≤ 29Δn` and `U ≤ 18Δn`, every factor of the explicit cost
is bounded by a power of two whose exponent is a multiple of `R = Δn/√(log₂ n)`, using only
`log₂ x ≤ x` and `√x ≤ x` for `x ≥ 1`. The route was checked numerically on 69,120 parameter
cases before the formal proof (`lean_arithmetic_check.py` in the external repository).

<a id="proof-of-r5"></a>
## Proof of R5

Compose R3 with Lemma 8 of the ETH paper (`ExplicitCost.groupingExplicit`) and the clique
recursion of the ETH development (`CountedInstance.theRecursionMeetsTheHypothesis`), with
`ζ = 1/(2K)` and `g = 3K⁸`; choose the largest level `ℓ` with `K_ℓ^25 ≤ n` and interval clusters
of at most `⌈n/g⌉` vertices; then apply R4. These two theorems of the ETH development are used
as kernel-checked Lean theorems; their proofs are not repeated here, and their informal
counterparts in the ETH paper have not been reviewed by a person.

<a id="proof-of-r6"></a>
## Proof of R6

R5 with the oracle replaced by polynomial-time programs that compute the table entries of the
Hamiltonian network, the level and the clusters computed from the input word, and the query
machine compiled to one Turing machine with the simulation results of the ETH development.
The proof exists only as the Lean development `lean/rounds/CountMachine/` of the external
repository; no human-readable account beyond its file comments has been written.
