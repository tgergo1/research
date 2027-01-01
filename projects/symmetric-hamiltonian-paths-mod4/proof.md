# Proofs

Human-readable proofs of the results in `results.md`. Each proof begins with an HTML anchor `<a
id="proof-of-<result-id>"></a>` and the statement being proved.

Conventions:

- State every lemma that is used, with a proof or a citation.
- Mark any step that is incomplete or relies on an unverified claim with **Gap:** and a
  description, and do not set the result's status beyond `EXPLORATORY` while a gap remains.
- If a step was suggested by an AI system, the proof must nevertheless be complete and checked
  by the researcher; record the contribution in `ai-contributions.md`.

The proofs below are outlines. The steps are proved in full in the [attempt record of
2026-12-31](../hypercube-gray-codes/attempts/2026-12-31-conjecture-f-star-mod4.md) ("the
record") and in the Lean files named in each step (directory
`Research/Projects/SymmetricHamiltonianPathsMod4/`). Where the Lean proof differs from the
record, this is stated. The researcher reviewed the pull request that contains the record
(2027-01-01), but a line-by-line check of the written proofs by a person is not recorded. The results are
`FORMALLY_VERIFIED` on the strength of the Lean proofs and of the researcher's review of the formal
statements. "Word"
means an element of a linear code over F_2; an information set of a code of dimension s is a set
of s coordinates on which only the zero word vanishes.

<a id="proof-of-r1"></a>
## Proof of R1

A Hamiltonian path u = y₁, …, y_K = v is encoded by the cyclic permutation π with π(y_i) =
y_{i+1} and π(v) = u.

1. *(Lemma H; `Order`.)* Let a be a moved vertex. Since τ fixes u and v, it exchanges the paths
   with a before τa and those with τa before a. So Ham(u, v) = 2N, with N the number of the
   former.
2. *(Lemma H′; `Cycles`, `Order`.)* Put b = τa. Multiplication of π by the transposition (a b)
   splits or joins cycles. It maps the paths counted by N to permutations with exactly two
   cycles of a prescribed type. The other permutations of this type come from permutations π
   with two cycles, one of them a cycle through a and b that avoids v. Their number is even:
   reversing the cycle that avoids v, and conjugation by τ, act on them, and a common fixed
   point would force τ to move only a and b.
3. *(`Theta`.)* Modulo 2, the number of the permutations of the type in step 2 is Θ_M(a, b) =
   Σ_S det(…), a sum of products of two complementary minors of M, one of them with rows S and
   columns S − a + b (S ∋ a, S ∌ b, v), the other of size K − 1 − |S|. This follows by
   expanding the determinants and counting, for each permutation, its invariant sets S modulo
   2. Hence Ham(u, v) ≡ 2Θ_M(a, τa) (mod 4) (Theorem H).
4. In a nonzero term both minors have size at most rank M, so K − 1 ≤ 2 · rank M. Under the
   hypothesis of R1 there is no such term, and Θ_M = 0. ∎

<a id="proof-of-r2"></a>
## Proof of R2

L² ≡ 0 gives 2ρ ≤ K. If K > 2ρ + 1, use R1. Otherwise K = 2ρ + 1 with ρ even.

1. *(`Bridge`.)* Let C be the row space of L over F_2. It is self-orthogonal of dimension ρ.
   The words (c + α1, α), c ∈ C, α ∈ F_2, form a self-dual code D of length 2s, s = ρ + 1, with
   one new coordinate w. A minor of L of size ρ is nonzero if and only if both index sets are
   information sets of C.
2. *(`OddOrder`.)* So, with S = I ∪ {a}, the nonzero terms of Θ_L(a, b) correspond to the sets
   I for which I ∪ {a, w}, I ∪ {b, w}, I ∪ {a, v} and I ∪ {b, u} are information sets of D. If
   I ∪ {a, w} is one, the other three conditions depend only on the two words of D that vanish
   on I ∪ {a} and on I ∪ {w} (by the three-term Plücker relation, in `Forms`).
3. *(`Code`, `Forms`; `even_card_pairSets_filter`.)* For odd s, the number of sets I with given
   two words is even. This follows from the Cauchy–Binet formula modulo 2 for information sets
   inside a given set of coordinates: the number is even if a nonzero word of D is supported in
   the set.
4. Hence Θ_L(a, b) = 0, and 4 | Ham(u, v) by Theorem H. ∎

<a id="proof-of-r5"></a>
## Proof of R5

Let N be the 0/1 matrix over ℤ/4 that reduces to L modulo 2, and let N̂ be N with row v
replaced by the unit vector at u. For I ∌ v let a_I be the product of the minors of N̂ on I and
on V ∖ I.

1. *(Corollary 1′; `MinorSum`, `sum_det4`.)* Σ_I a_I = Σ_π sgn(π) k(π) w(π), where k(π) is the
   number of π-invariant sets that avoid v. This is 1 for a single cycle, 2 for two cycles, and
   0 modulo 4 otherwise. The single cycles give ±Ham(u, v). The permutations with two cycles
   are even in number by the argument of step 2 of R1.
2. *(`sum_det4_eq_card`.)* a_{τI} = a_I. So modulo 4 the sets I ≠ τI contribute the number of
   odd a_I among them, and Σ_I a_I ≡ |X| + Σ_{τI = I} (a_I − [a_I odd]).
3. *(Lemmas 2 and 4; `BlockDet`, `Reduction`.)* A τ-invariant I is given by its fixed vertices
   I_F and a set P of moved pairs. In the basis "fixed vertices, representatives, images", a_I
   is the product of two determinants. With the matrix Q of the pairs, Q_rt = L_rt + L_{r,τt}
   (symmetric, Q² = 0), a_I is 0 modulo 4 if det Q[P] · det Q[Pᶜ] = 0 over F_2, and otherwise
   a_I ≡ d + 2ℓ_P, where d depends only on I_F and ℓ_P is, modulo 2, a linear expression in the
   entries of the inverse of Q[P] ⊕ Q[Pᶜ].
4. *(Lemmas 3a and 3b; `PairMatrix`.)* Let m be the number of moved pairs, m = 3 or m ≥ 5. The
   number of the P with det Q[P] · det Q[Pᶜ] ≠ 0 is divisible by 4, and for all r, t the (r, t)
   entries of the inverses, summed over these P with r ∈ P, and summed over those with r ∉ P,
   give 0 in F_2. So the sum over P in step 3 vanishes modulo 4 for every I_F.
5. Together, ±Ham(u, v) ≡ |X| (mod 4). ∎

*Difference from the record.* The record writes a_I as a product of two determinants and uses a
symmetry between P and its complement. The Lean proof treats the product as one determinant and
needs the sums in step 4 separately for r ∈ P and r ∉ P. These follow from the evenness of
|X_ρ(β)| (proof of R3, step 2, valid for every s ≥ 3), not from the expansion in the proof of
Lemma 3b.

<a id="proof-of-r3"></a>
## Proof of R3

If K > 2ρ then K > 2ρ + 1, as K is even; use R1. Otherwise K = 2ρ, ρ is odd, and ρ ≥ 5 since K
≥ 8. By R5 it is enough that 4 | |X|. Let C be the row space of L, a self-dual code of length
2ρ, and let σ be the symmetric form on C with σ(Lx, Ly) = xᵀLy.

1. *(`Bridge`, `Count`.)* A set I ∈ X has ρ or ρ − 1 elements. Those with ρ elements
   correspond, by J = V ∖ (I ∪ {u, v}), to the sets J such that J ∪ {u, v} is an information
   set and σ takes the value 1 on the two words that vanish on J ∪ {u} and on J ∪ {v}. Call
   this set X_ρ(σ). Those with ρ − 1 elements are the sets I for which the word c that vanishes
   on I is unique and satisfies c(u) = c(v) = σ(c, c) = 1.
2. *(Theorem 15.8; `Forms`.)* For odd ρ, |X_ρ(β)| is additive modulo 4 in the form β. In the
   coordinates of an information set that avoids u and v, σ is a sum of forms c(q)c′(q) and
   c(p)c′(q) + c(q)c′(p). For the first kind, |X_ρ(β)| is, by complements, a number of sets T
   of ρ − 1 coordinates selected by a condition on the word that vanishes on T. For the second
   kind it is the number of J such that J ∪ {u, v} and J ∪ {p, q} are both information sets.
3. *(`Words`.)* For s odd or divisible by 4, the number of sets T of s − 1 coordinates with a
   given word is divisible by 4. This uses the Cauchy–Binet formula modulo 4 for the 0/1 lift
   of a generator matrix.
4. *(Lemma 15.7 (c); `four_dvd_card_compl`.)* The number of J in the last case is divisible by
   4 for ρ ≥ 4. The map J ↦ V ∖ (J ∪ {u, v, p, q}) is a fixed-point-free involution, and the
   number of the J that avoid a given coordinate e is even, by Cauchy–Binet modulo 2 for the
   two subcodes of words that vanish at u, v and at p, q.
5. So 4 divides the number of sets of each of the two sizes in step 1. ∎

*Difference from the record.* The record proves step 4 by Laplace expansion over the integers
(Lemma 15.7 (a), (b)). That identity was not formalized.

<a id="proof-of-r4"></a>
## Proof of R4

If K > 2ρ + 1, use R1. Otherwise K = 2ρ + 1 and s = ρ + 1 is divisible by 4. In the self-dual
code D of the proof of R2, the sets I ∈ X are the sets of s − 1 old coordinates for which the
word of D that vanishes on I is unique and takes the value 1 at w, u and v (`Count`). Their
number is divisible by 4 by step 3 of the proof of R3. Use R5. ∎

*Difference from the record.* Proposition 8 of the record counts the same sets by minimal words
of C and also treats K ≡ 3 (mod 8), which it reduces to an unproved statement. That part is not
formalized.
