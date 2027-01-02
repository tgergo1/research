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
(2027-01-01), but a line-by-line check of the written proofs by a person is not recorded. R1 to R5 are
`FORMALLY_VERIFIED` on the strength of the Lean proofs and of the researcher's review of the formal
statements. R6 and R7 have complete Lean proofs; the review of their formal statements is not
recorded. Their proofs below do not follow an attempt record and are given in full, except for steps
taken from R1 to R5. "Word"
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

<a id="brackets"></a>
## Brackets of a self-dual code

This section prepares R6 and R7. Let C be a self-dual code of length 2s on a set Ω of coordinates. For
a set J of s − 2 coordinates and p ≠ q write [J p q] = 1 if p, q ∉ J and J ∪ {p, q} is an information
set, and [J p q] = 0 otherwise. Sums over J run over all sets of s − 2 coordinates and are taken in
F_2. C_pq is the subcode of the words that vanish at p and q.

**Lemma B1 (three brackets; `TripleSum`, `even_card_triple`).** Let s ≥ 6, u ≠ v, x ≠ y, z ≠ w; the
three pairs may have common elements. Then Σ_J [J u v][J x y][J z w] = 0.

*Proof.* If all terms are 0 there is nothing to prove. Otherwise 1 ∈ C, and C_uv, C_xy, C_zw have
dimension s − 2. The condition [J p q] = 1 says that J is an information set of C_pq.

1. The number of words of C_uv that vanish on J is 1 if [J u v] = 1, and otherwise a larger power
   of 2. So [J u v] is this number modulo 2, and the sum is Σ_{a ∈ C_uv} #{J : a = 0 on J,
   [J x y] = [J z w] = 1}.
2. For a ∈ C let T_a(b, c) = Σ_t a(t) b(t) c(t). As C is self-orthogonal, Σ_t b(t) c(t) = 0, so
   T_a(b, c) is also the sum of b(t) c(t) over the zeros t of a. By the Cauchy–Binet formula for the
   zeros of a, the inner number in step 1 is modulo 2 the determinant det T_a(C_xy, C_zw) of T_a in
   bases of C_xy and C_zw.
3. T_a is alternating on C, since T_a(b, b) = Σ_t a(t) b(t) = 0, and 1, a and 1 + a are in its
   radical.
4. det T_a(C_xy, C_zw) = (a(z) + a(w)) · det T_a(C_xy, C_xy). If a(z) = a(w), then a or 1 + a vanishes
   at z and w. If that word is not 0, it is in C_zw and in the radical, and both sides are 0. If a
   is 0 or 1, then T_a = 0 on C, and both sides are 0. If a(z) ≠ a(w), then C is spanned by C_zw, 1
   and a, so det T_a(C_xy, C_zw) = 0 if and only if a nonzero word of C_xy is in the radical. The
   same holds for det T_a(C_xy, C_xy) if a(x) ≠ a(y). If a(x) = a(y), then a or 1 + a is a nonzero
   word of C_xy in the radical, and both determinants are 0.
5. So the sum is Σ_{a ∈ C_uv} (a(z) + a(w)) det A(a), where A(a) is an alternating matrix of order
   s − 2 whose entries are linear in a. In the expansion of the determinant over permutations,
   σ and σ⁻¹ give the same product, and a σ with a fixed point gives 0. What remains are the
   involutions without fixed points, and each gives a product of (s − 2)/2 entries.
6. So the sum is a sum of terms Σ_{a ∈ C_uv} f(a), where f is a product of s/2 linear functions. As
   s/2 < s − 2 = dim C_uv, some a₀ ≠ 0 in C_uv is a common zero of these functions. Then
   f(a + a₀) = f(a), and each term is 0. ∎

For s = 4 the inequality in step 6 fails.

**Lemma B2 (a path of four brackets; `PathSum`, `even_card_path`).** Let s ≥ 6 be even, and let v, a, w,
b, u be five distinct coordinates. Then Σ_J [J v a][J a w][J w b][J b u] = 0.

*Proof.* Let 𝒥 be the family of the J with [J a v] = [J b u] = 1. For p, q ∈ F_2, pq = 1 + p + q +
(1 + p)(1 + q). Apply this to p = [J a w], q = [J b w] for the J ∈ 𝒥 with w ∉ J (for the others
p = q = 0).

1. The number of J ∈ 𝒥 with w ∉ J is even (`even_card_avoid`, already used for R3).
2. The sums of [J a w] and of [J b w] over 𝒥 are 0 by Lemma B1.
3. It remains to show that the number of the J ∈ 𝒥 with w ∉ J and [J a w] = [J b w] = 0 is even. For
   such J there is a unique word d ∈ C with d(w) = 1 that vanishes outside J ∪ {a, w}, and a unique
   word e ∈ C with e(w) = 1 that vanishes outside J ∪ {b, w}. Fix d and e. Then d(b) = e(a) = 0. Let Y
   be the set of the coordinates other than a, b, w at which d or e is 1. The J with the words d
   and e are those with Y ⊆ J, w ∉ J, and J an information set of both C_av and C_bu. So J ∖ Y runs
   over the common information sets, inside A = Ω ∖ (Y ∪ {w}), of the subcodes C′ of C_av and C″
   of C_bu of the words that vanish on Y.
4. By the Cauchy–Binet formula the number of these sets is modulo 2 the determinant of the pairing
   Σ_{t ∈ A} c(t) c″(t) of C′ and C″. Let c ∈ C′ and c″ ∈ C″. Since c(a) = d(b) = 0 and c vanishes on
   Y, Σ_t c(t) d(t) = c(w), and so c(w) = 0. Hence the sum over A equals Σ_{t ∈ Ω} c(t) c″(t) = 0. The
   pairing is zero, and the determinant is 0 if its order |J ∖ Y| is not 0.
5. |J| = s − 2 is even, so it is enough that |Y| is odd. First, d(a) = e(b): d + e vanishes outside
   J ∪ {a, b}; if d(a) = 0 it vanishes outside J ∪ {b}, a part of the information set J ∪ {b, u}, so
   d = e and e(b) = d(b) = 0; the case e(b) = 0 is the same. Next, |d|, |e| and |d ∩ e| are even, so
   the number of coordinates at which d or e is 1 is even. These are the elements of Y, the coordinate w,
   and either both of a and b or neither. So |Y| is odd. ∎

**Lemma B3 (`EvenOrder`, `sum_forms_eq_zero`).** Let s ≥ 6 be even and u ≠ v. For a symmetric form β on
C let X_s(β) be the set of the J with [J u v] = 1 for which β takes the value 1 on the two words c, c′
of C with c(u) = c′(v) = 1 that vanish on J, with c(v) = c′(u) = 0 (step 1 of R3). Let β and β′ be sums
of forms σ_q(c, c′) = c(q) c′(q) and σ_pq(c, c′) = c(p) c′(q) + c(q) c′(p) with p, q ∉ {u, v}. Then
|X_s(β) ∩ X_s(β′)| is even.

*Proof.* The parity is bilinear in (β, β′), so let β and β′ be of these two kinds. For [J u v] = 1 the
values of the two words at p are, in some order, [J u p] and [J v p], and
[J p q] = [J u p][J v q] + [J u q][J v p] (three-term relation). So σ_pq has the value [J p q], and
σ_q has the value [J u q][J v q].

- σ_xy and σ_zw: the sum is Σ_J [J u v][J x y][J z w] = 0 by Lemma B1.
- σ_x and σ_x: Σ_J [J u v][J u x][J v x] = 0 by Lemma B1.
- σ_x and σ_y, x ≠ y: with the three-term relation the product of the values is
  [J u x][J v y] + [J x y][J u x][J v y]. The first part has sum 0 by Lemma B1. The second part is
  Σ_J [J u v][J x y][J u x][J v y]; J ↦ Ω ∖ (J ∪ {u, v, x, y}) is an involution without fixed points
  on the J that contribute, as the complement of an information set is one.
- σ_x and σ_xz: the product of the values is a sum of four products of two brackets, and Lemma B1
  applies to each.
- σ_x and σ_yz with x, y, z distinct: the product of the values is
  [J u x][J v y][J x z] + [J u x][J v z][J x y]. Multiplied by [J u v], the parts are the paths
  y–v–u–x–z and z–v–u–x–y, and Lemma B2 applies. ∎

<a id="proof-of-r6"></a>
## Proof of R6

If K > 2ρ then K > 2ρ + 1, as K is even; use R1. Otherwise K = 2ρ, and ρ = K/2 is even, ρ ≥ 6. By R5
it is enough that 4 | |X|. Let C be the row space of L, a self-dual code of length 2ρ, and σ the form
of the proof of R3. By step 1 of that proof, |X| = |X_ρ(σ)| + |X_{ρ−1}(σ)|, where X_{ρ−1}(β) is the
set of the T of ρ − 1 coordinates for which the word c that vanishes on T is unique and satisfies
c(u) = c(v) = β(c, c) = 1.

1. *(`four_dvd_card_XX_add_YY`.)* Suppose that an information set of C avoids u and v. Then σ is a sum
   of forms σ_q and σ_pq with p, q ∉ {u, v}. Put f(β) = |X_ρ(β)| + |X_{ρ−1}(β)|.
   - f is additive modulo 4 on sums of these forms. First, |X_ρ(β + β′)| = |X_ρ(β)| + |X_ρ(β′)| −
     2 |X_ρ(β) ∩ X_ρ(β′)|, and the intersection is even by Lemma B3. The same formula holds for
     X_{ρ−1}, and there the intersection is even because the number of sets of ρ − 1 coordinates
     with a given nonzero word is even (`even_card_words`, from the proof of R3).
   - 4 | f(σ_q): both sets have the same number of elements (by complements, as in step 2 of R3), and
     this number is even by `even_card_words`.
   - 4 | f(σ_pq): X_{ρ−1}(σ_pq) is empty, since σ_pq(c, c) = 0, and 4 | |X_ρ(σ_pq)| by step 4 of R3,
     which holds for every ρ ≥ 4.

   So 4 | f(σ).
2. *(`four_dvd_card_words_of_meets`.)* Suppose that every information set of C contains u or v. Then
   no I ∈ X has ρ elements, since such a set is an information set that avoids u and v. So
   |X| = |X_{ρ−1}(σ)|. If X_{ρ−1}(σ) is not empty, the word with support {u, v} is in C, and it is
   the only word that can occur in the definition of X_{ρ−1}(σ). The number of sets T with this word
   is divisible by 4 by the Cauchy–Binet formula modulo 4 (`four_dvd_card_info`, as in step 3 of R3).
   ∎

No automorphism is used after R5.

*Difference from the attempt record of 2027-01-01.* That record (pull request 29) proves the evenness in
Lemma B3 through the words of minimal support and weight ρ and bounds on the degrees of sub-Pfaffians
(its Lemmas 4 to 11 and Theorem 1), and then uses Proposition 15.10 of the record of 2026-12-31. The
proof above uses neither. So Lean confirms Corollary 2 of that record, and part (i) of its Theorem 1 in
the form of Lemmas B1 and B3. It does **not** check the proofs written in that record, nor parts (ii)
and (iii) of its Theorem 1. No error was found in the record, but this is not a check of it.

<a id="proof-of-r7"></a>
## Proof of R7

L² ≡ 0 gives 2ρ ≤ K. If K > 2ρ + 1, use R1. Otherwise K = 2ρ + 1 with ρ odd, ρ ≥ 5. Let D be the
self-dual code of length 2s, s = ρ + 1, with the new coordinate w, as in the proof of R2. Here s is
even and s ≥ 6. By steps 1 and 2 of that proof, Θ_L(a, b) is, for a moved vertex a and b = τa, the
number modulo 2 of the sets I for which I ∪ {a, w}, I ∪ {b, w}, I ∪ {a, v} and I ∪ {b, u} are
information sets of D. These are four brackets along the path v–a–w–b–u, so Θ_L(a, b) = 0 by Lemma B2
(`theta_eq_zero_of_even`), and 4 | Ham(u, v) by Theorem H. ∎

*Difference from the attempt record of 2027-01-01.* Corollary 3 of that record has the same statement. Its
proof goes through Lemma 12.4 of the record of 2026-12-31 and minimal words; neither is used here.
