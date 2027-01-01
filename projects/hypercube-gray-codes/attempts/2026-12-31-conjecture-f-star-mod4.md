# Conjecture F\*: a modulo 4 form of the minor-product identity (2026-12-31)

**Outcome: partial result. Conjecture F\* is not proved in general.** A modulo 4 version of
the minor-product identity reduces F\* (when τ moves 6, or at least 10, vertices) to the
statement that the identity has a multiple of 4 nonzero terms modulo 2. This settles F\*
when the rank of L is small, and for odd K outside one residue class modulo 8. A second
reduction (section 10, added later the same day) uses an integer factorisation of L adapted
to τ; it extends the low-rank case to involutions moving 4 or 8 vertices and turns the case
K = 2·rank L into a statement about the code of L alone, which holds in all samples but is not
proved. The case K = 2·rank L, which is the case of the hypercube quotient graphs, therefore
remains open; so does the case of exactly 8 moved vertices at higher rank. (The fourth part,
below, settles K = 2·rank L for K ≡ 2 (mod 4) and 6 or at least 10 moved vertices.)

A third part (sections 11 to 14, added later the same day after a re-check of sections 1 to
10) gives a shorter route that does not use sections 1 to 10: for any graph with an
involution moving at least 4 vertices, Ham(u, v) ≡ 2Θ (mod 4), where Θ ∈ F₂ is a sum of
products of two minors of the Laplacian modulo 2 (Theorem H). With it, F\* is proved for
K ≡ 1 (mod 4), also for involutions moving exactly 4 or 8 vertices (Theorem 12.3). For
K ≡ 3 (mod 4) it is reduced to a statement about self-dual codes that involves no involution
(observation (12.6)), which held in all samples but is not proved. For K = 2·rank L the route
gives a formula linear in the graph (section 13) and no proof. Section 14 lists what is
proved and what is open after the third part.

A fourth part (sections 15 and 16, added later the same day) takes up the case
K = 2·rank L. It proves that the index sets invariant under τ contribute nothing to Θ when
the number of moved pairs is odd, or when the pair matrix of section 2 has small rank
(Theorem 15.4). And it proves F\* for K = 2·rank L with K ≡ 2 (mod 4) when τ moves 6 or at
least 10 vertices (Corollary 15.9): for these K the number |X| of section 0 is divisible by 4
for every pair u ≠ v, without any automorphism (Theorem 15.8), and Theorem 6 does the rest.
For K ≡ 0 (mod 4), which contains every open class of the hypercube question, the same
argument leaves a remainder (Proposition 15.10). The remainder vanished in all samples from
K = 12 on (observation (15.11)); this is not proved. Section 16 lists what is proved and
what is open after the fourth part. **No class of the hypercube question is settled.**

(Added on 2027-01-01: observations (12.6) and (15.11) are proved, as drafts that no person
has checked, in the attempt record
[`2027-01-01-conjecture-f-star-triple-form.md`](2027-01-01-conjecture-f-star-triple-form.md). With them F\* holds
for K = 2·rank L + 1 with K ≡ 3 (mod 4), and for K = 2·rank L with K ≡ 0 (mod 4) and K ≥ 12
when τ moves 6 or at least 10 vertices. The case of exactly 8 moved vertices with
K = 2·rank L remains open. That record also states, as a conditional statement only, what
this would imply for the classes of the hypercube question with n = 11, 12 and 13.)

**Status of everything below.** All proofs in this record were written by an AI system
(`ai-contributions.md`, AI-23, AI-24 for sections 11 to 14, and AI-25 for sections 15 and
16). No person has checked them.
Every step was tested by the programs in
[`../experiments/2026-12-31-f-star-mod4/`](../experiments/2026-12-31-f-star-mod4/) on all
graphs of several exhaustive lists and on random samples (section 8, and the checks listed
in sections 10 to 15). Those tests are not
part of the proofs. Labels: *proved* (proof given here, unreviewed), *quoted* (from a
source, with the level of checking), *observed* (computation only).

(Added on 2027-01-01: the researcher wrote on 2027-01-01 that they were reviewing pull
request 26, which contains this record, and later the same day: "Okay since then did PR 26
as well, great, I'm satisfied. Proceed". The messages do not say which proofs were checked
or how closely, and they give no notes on single sections. The sentence "No person has checked them" above and the words
"unreviewed", "unchecked" and "not checked by a person" in this record describe the state
of 2026-12-31. Since the review they are to be read as: the researcher has reviewed the
pull request, and a line-by-line check of the proofs by a person is not recorded. No label
of a statement and no status changes. See the research log, entry of 2027-01-01.)

The starting point was the researcher's choice (2026-12-31) to look for a modulo 4 form of
the identity behind the new proof of Theorem T: Theorem II.3.2.2 of Knezevic, Cohen and
Domanskaya, arXiv:1710.01783, in the path form derived in pull request 24 (branch
`claude/project-thread-f5bt7n`, not merged; derivation by an AI system, not reviewed). The
parts of that derivation used here are restated with proofs in section 3.

## 0. Statement and notation

**Conjecture F\*** (as in the attempt record of 2026-12-08, point 15). Let G be a simple
graph on K vertices whose Laplacian L satisfies L² ≡ 0 (mod 2), let τ be an automorphism of G
of order 2 that moves at least 6 vertices, and let u ≠ v be vertices fixed by τ. Then
4 | Ham(u, v), the number of Hamiltonian u–v paths.

Notation. V is the vertex set, F the set of vertices fixed by τ, and the moved vertices form
m pairs {a, τa}, so F\* asks for m ≥ 3. R is a set of representatives of the pairs.
W = V ∖ {u, v}; for I ⊆ W, I′ = W ∖ I. ρ is the rank of L over F₂ (L_xx is the degree of x
modulo 2). "Ham" counts paths with a fixed direction from u to v.

N is the integer matrix with N_xy = A_xy for x ≠ y (A the adjacency matrix) and N_xx = L_xx
∈ {0, 1}; it is τ-invariant (N_{τx,τy} = N_xy) and N ≡ L (mod 2). For I ⊆ W let 𝔐_I be
the square matrix N[I′ ∪ u ; I′ ∪ v], whose rows I′ ∪ {u} and columns I′ ∪ {v} are matched
by the identity on I′ and u ↔ v. (It is the principal submatrix on I′ ∪ {m} of the matrix
on W ∪ {m} obtained from N by deleting row v and column u and giving row u and column v the
common index m.) Put

  a_I = det N[I] · det 𝔐_I ∈ ℤ,  X = {I ⊆ W : a_I is odd}.

Over F₂, a_I ≡ det L[I] · det L[I′u; I′v], so X is the set of nonzero terms of the
path form of the identity, Ham(u, v) ≡ Σ_I det L[I] det L[I′u; I′v] (mod 2).

## 1. The identity modulo 4 (proved)

**Lemma 1.** For every square integer matrix M indexed by W ∪ {m},

  Σ_{I⊆W} det M[I] · det M[(W∖I) ∪ m] = Σ_σ sgn(σ) 2^{c(σ)−1} w(σ),

the sum over all permutations σ of W ∪ {m}, with c(σ) the number of cycles and
w(σ) = Π_x M_{x,σ(x)}.

*Proof.* The product of the two determinants is the signed sum of w(σ₁σ₂) over permutations
σ₁ of I and σ₂ of its complement, that is, over the permutations σ that map I to itself. A
permutation σ maps exactly 2^{c(σ)−1} subsets I ⊆ W to themselves (the unions of cycles not
containing m). ∎ (This is the integer form of the argument for Theorem II.3.2.2 of
arXiv:1710.01783 as quoted in pull request 24.)

**Corollary 1′.** In the setting of F\*, with any m ≥ 1,

  Σ_{I⊆W} a_I ≡ (−1)^K Ham(u, v) + 2 · Ham_{G[F]}(u, v) · c_τ  (mod 4),

where c_τ is the number of directed Hamiltonian cycles of G[V∖F] on which τ acts as the
rotation by half the length. If m ≥ 2, c_τ is even, so the last term vanishes.

*Proof.* Apply Lemma 1 to the matrix M on W ∪ {m} described above. A cycle σ of length K − 1,
read from m, is an ordering y₁, …, y_{K−2} of W with weight N_{u y₁} N_{y₁y₂} ⋯ N_{y_{K−2} v};
only off-diagonal entries occur, so these terms give (−1)^{K−2} Ham(u, v). Terms with
c(σ) ≥ 3 are divisible by 4. For c(σ) = 2, 2 sgn(σ) w(σ) ≡ 2 w(σ) (mod 4). Conjugation by
τ (which fixes m, as u and v are fixed) permutes these σ and preserves w(σ), since N is
τ-invariant; pairs of distinct σ, τστ contribute 4w(σ) ≡ 0. Let σ = τστ have two cycles.
τ maps each cycle of σ to a cycle of σ and commutes with σ, so on a cycle mapped to itself it
acts as a power of σ. On the cycle containing m it fixes m, hence it is the identity: that
cycle consists of fixed vertices. As τ ≠ 1, the other cycle C₂ contains a moved vertex, so τ
acts on it as σ^ℓ with C₂ of length 2ℓ; this power has no fixed point, so C₂ is exactly the
set of moved vertices and the first cycle is (F∖{u, v}) ∪ {m}, a Hamiltonian u–v path of G[F].
So the number of such σ with w(σ) = 1 is Ham_{G[F]}(u, v) · c_τ. Finally σ ↦ σ⁻¹ on C₂ is a
fixed-point-free involution on the cycles counted by c_τ when 2m ≥ 3, and preserves weights
because N is symmetric. ∎

## 2. Splitting by τ-orbits (proved)

τ acts on the subsets of W, and a_{τI} = a_I (conjugation by a permutation matrix; u, v are
fixed). For τI ≠ I the pair contributes 2a_I ≡ 2[a_I odd] (mod 4). Hence

  Σ_I a_I ≡ (|X| − |X^τ|) + Σ_{I = τI} a_I  (mod 4),  (2.1)

where X^τ is the set of τ-invariant elements of X.

A τ-invariant I is I_F ∪ P̂ with I_F ⊆ F∖{u, v} and P̂ the union of the pairs of a set
P ⊆ R; its complement in W ∪ {m} is I′_F ∪ {m} ∪ (pairs of R∖P).

**Lemma 2 (factorisation).** For P ⊆ R define the integer matrices Q^±[P] with entries
Q^±_{ba} = N_{ba} ± N_{b,τa} (a, b ∈ P). Then

  det N[I_F ∪ P̂] = det [[N[I_F], 2N[I_F, P]], [N[P, I_F], Q⁺[P]]] · det Q⁻[P],

and likewise for 𝔐 with I_F replaced by I′_F ∪ {m} and P by R ∖ P.

*Proof.* In the basis e_z (z ∈ I_F), e_a + e_{τa}, e_a − e_{τa} (a ∈ P) of ℚ^{I}, the
matrix N[I] is block diagonal with these two blocks, because N_{z,a} = N_{z,τa} for fixed z.
The change of basis does not change the determinant. ∎

Let Q = Q⁺ mod 2 = Q⁻ mod 2, an m × m symmetric matrix over F₂. It is the matrix of L on the
span of the vectors e_a + e_{τa}, which L maps into itself; hence **Q² = 0**, and rank Q ≤ m/2.
(Q is the Laplacian modulo 2 of the graph on R in which a ~ b when exactly one of ab, aτb is
an edge; this uses that every moved vertex has an even number of fixed neighbours, which is
(L²)_{a,τa} = 0.)

Call P ⊆ R *admissible* if det Q[P] = det Q[R∖P] = 1 over F₂, and let n_Q be the number of
admissible P. Reducing Lemma 2 modulo 2 (the first block matrix is block triangular modulo 2)
gives det_{F₂} L[I] = det L[I_F] · det Q[P]. Hence, with
g_F = #{I_F ⊆ F∖{u, v} : det L[I_F] = det L[I′_F u; I′_F v] = 1}:

  |X^τ| = g_F · n_Q.  (2.2)

## 3. The pair code (proved, using the arguments of pull request 24, restated)

Suppose rank Q = m/2 =: s. Write Q = BᵀSB with B an s × m matrix of rank s and S symmetric
invertible (Step 2 of the derivation in PR 24: choose E with BE = I; then S = EᵀQE). From
Q² = 0, BBᵀ = 0, so the row space C_Q of B is a self-dual code of length m = 2s. For an
s-set P ⊆ R write [P] = det B_P. Then det Q[P] = [P], and [P] = [R∖P] because the restriction
of C_Q to R∖P is injective exactly when no nonzero codeword is supported in P (dimension
count, C_Q = C_Q^⊥). So the admissible sets are the information sets of C_Q. If
rank Q < m/2 there is no admissible set (a principal minor of size larger than the rank
vanishes, and |P| + |R∖P| = m).

**Lemma 3a.** n_Q ≡ 0 (mod 4) whenever m ≥ 3, and n_Q = 2 when m = 2 and Q ≠ 0.

(Corrected on 2026-12-31: the first version stated n_Q ≡ 0 (mod 2^s), which is false. For
s = 4 the code with rows 11111111, 11110000, 11001100, 10101010 has 56 information sets, as
`betacheck.txt` also records; the error was pointed out by an automated review of pull
request 26. The proof below gives the congruence modulo 4 only, which is all that is used.)

*Proof.* Let B̃ be the 0/1 integer lift of B. For an s-set P, det(B̃_P)² is ≡ 1 (mod 4) if
[P] = 1 and ≡ 0 (mod 4) otherwise. By Cauchy–Binet, Σ_P det(B̃_P)² = det(B̃B̃ᵀ), and all
entries of B̃B̃ᵀ are even because BBᵀ = 0, so det(B̃B̃ᵀ) ≡ 0 (mod 2^s). Hence
n_Q ≡ det(B̃B̃ᵀ) (mod 4), and n_Q ≡ 0 (mod 4) when s ≥ 2. If m ≥ 3, either there is no
admissible set (n_Q = 0) or m = 2s with s ≥ 2. For m = 2 and
Q ≠ 0, C_Q = {00, 11} and n_Q = 2. ∎

**Lemma 3b.** Let β = Σ_{P admissible} ι_P(Q[P]⁻¹), where ι_P places an s × s matrix in the
rows and columns P of an m × m zero matrix (over F₂). If s ≥ 3 then β = 0. If s = 2 then
β = γ·Ω with Ω_ab = [ab] and a constant γ ∈ F₂; in particular β is alternating
(β_aa = 0, β symmetric).

*Proof.* Let σ(x, y) = xᵀMy on C_Q with M = E S⁻¹ Eᵀ, so that for codewords x = λᵀB,
y = μᵀB, σ(x, y) = λᵀS⁻¹μ. For an information set P and a ∈ P let c_{P,a} ∈ C_Q be the
codeword that is e_a on P; by Cramer's rule c_{P,a}(i) = [P − a + i]. Since
Q[P]⁻¹ = B_P⁻¹ S⁻¹ B_P⁻ᵀ and row a of B_P⁻¹ is the coefficient vector of c_{P,a},
(Q[P]⁻¹)_{ab} = σ(c_{P,a}, c_{P,b}). So

- β_aa = Σ_T [Ta] Σ_{i,j} M_ij [Ti][Tj], over (s−1)-sets T. The terms i ≠ j cancel in
  pairs (M symmetric), so β_aa = Σ_i M_ii Σ_T [Ta][Ti]. Expanding [Ta] along the column a and
  [Ti] along the column i, and applying Cauchy–Binet to the remaining (s−1) × (s−1) minors
  (the sum may run over all (s−1)-sets T, since [Ta] = 0 when a ∈ T), Σ_T [Ta][Ti] is a sum
  of terms (b_a)_k (b_i)_l times the minor of BBᵀ with row k and column l deleted. These
  minors vanish because BBᵀ = 0 and s − 1 ≥ 1.
- For a ≠ b, with T = P ∖ {a, b} of size s − 2: β_ab = Σ_T [Tab] Σ_{i,j} M_ij [Tbi][Taj]
  = Σ_i M_ii P_i + Σ_{i<j} M_ij P_ij, with P_i = Σ_T [Tab][Tbi][Tai] and
  P_ij = Σ_T [Tab]([Tbi][Taj] + [Tbj][Tai]). These are the sums P_i, P_ij of step (7b) of the
  derivation in PR 24, with (u, v) replaced by (a, b), and the same arguments apply:
  *P_i = 0:* for i ∉ {a, b} the product is 1 exactly when J = T ∪ {a, b, i} (size s + 1) has
  rank s and its unique relation Z ∈ C_Q contains a, b, i; for each such Z the number of such
  J is even by the counting lemma (Step 4 of PR 24: if Z ≠ ∅, Z ∈ C^⊥ and 1 + Z ∈ C ∖ {0},
  then the number of J ⊇ Z with |J| = s + 1 and rank s is congruent modulo 2 to det(B̄B̄ᵀ) = 0,
  for a reduced matrix B̄ with q ≥ 1 rows and B̄B̄ᵀ = 0). Its hypotheses hold: Z ∈ C_Q = C_Q^⊥, 1 ∈ C_Q,
  and Z ≠ R since |Z| ≤ s + 1 < 2s. For i ∈ {a, b} a factor has a repeated index.
  *P_ij:* by the three-term Plücker relation [Tab][Tij] + [Tai][Tbj] + [Taj][Tbi] = 0,
  P_ij = Σ_T [Tab][Tij]; Laplace expansion along the columns of T and Cauchy–Binet write this
  as a combination of (s−2) × (s−2) minors of BBᵀ = 0, so P_ij = 0 when s ≥ 3. When s = 2,
  T = ∅ and P_ij = [ab][ij], so β_ab = [ab] · Σ_{i<j} M_ij [ij]. ∎

## 4. The τ-invariant terms (proved for m ≠ 4)

Fix I_F ⊆ F∖{u, v} and put INV(I_F) = Σ_{P⊆R} a_{I_F ∪ P̂}. Let δ = det N[I_F] and
δ′ = det N[I′_F ∪ u; I′_F ∪ v] (integers; matched as for 𝔐). For a ∈ R and x ∈ F let
y_x ∈ F₂^R be the vector (A_{x a})_{a∈R}.

**Lemma 4.** If P is not admissible then a_{I_F∪P̂} ≡ 0 (mod 4). If P is admissible then,
modulo 4,

  det N[I_F ∪ P̂] ≡ δ(1 + 2t_P) + 2c(P),  det 𝔐 ≡ δ′(1 + 2t′_P) + 2c′(P),

with t_P, t′_P ∈ {0, 1} and, over F₂,

  c(P) = Σ_{z,z′∈I_F} adj(L[I_F])_{z′z} · y_z Q[P]⁻¹ y_{z′}ᵀ  (y restricted to P),
  c′(P) = Σ_{x,x′} adj(L[I′_F u; I′_F v])_{x′x} · y_{row(x)} Q[R∖P]⁻¹ y_{col(x′)}ᵀ,

where x runs over the rows I′_F ∪ {u} and x′ over the columns I′_F ∪ {v} of the matched
matrix (row(x), col(x′) the corresponding vertices).

*Proof.* If det Q[P] = 0 then both factors in Lemma 2 for N[I] are even, so
det N[I] ≡ 0 (mod 4); likewise for 𝔐 with R∖P. Let P be admissible. In
det[[N[I_F], 2X], [Y, Q⁺]] (X = N[I_F, P], Y = N[P, I_F]) a permutation that uses k entries
of the block 2X uses k entries of Y, so modulo 4 the determinant is
det N[I_F] det Q⁺[P] + 2c₁ with c₁ ≡ Σ X_{za} Y_{bz′} adj(N[I_F])_{z′z} adj(Q⁺[P])_{ab}
(mod 2), which is c(P) since adj(Q[P]) = Q[P]⁻¹ over F₂. Next Q⁻ = Q⁺ − 2N[P, τP], so
det Q⁻ ≡ det Q⁺ − 2 tr(adj Q⁺ · N[P, τP]) (mod 4), and det Q⁺ is odd, so
det Q⁺ det Q⁻ ≡ 1 + 2t_P (mod 4). Multiply. The same computation applies to 𝔐. ∎

The pair blocks of 𝔐 are those of N, so t′_P = t_{R∖P}. Summing the product over the
admissible P, and using that P ↦ R∖P permutes them (so Σ_P (t_P + t′_P) = 2Σ_P t_P is even):

  INV(I_F) ≡ δδ′ n_Q + 2δ′ Σ_P c(P) + 2δ Σ_P c′(P)  (mod 4).  (4.1)

Here Σ_P c(P) = Σ_{z,z′} adj(L[I_F])_{z′z} y_z β y_{z′}ᵀ and
Σ_P c′(P) = Σ_{x,x′} adj(…)_{x′x} y_{row(x)} β y_{col(x′)}ᵀ, with β of Lemma 3b (the
complements R∖P run over the admissible sets as well).

**Lemma 5.** If m = 3 or m ≥ 5, then INV(I_F) ≡ 0 (mod 4) for every I_F. If m = 4, then
INV(I_F) ≡ 2δ Σ_P c′(P) (mod 4).

*Proof.* If there is no admissible set (in particular if m is odd), every term is ≡ 0 by
Lemma 4. Otherwise m = 2s, n_Q ≡ 0 (mod 4) by Lemma 3a since m ≥ 3, and for s ≥ 3, β = 0 by
Lemma 3b. For s = 2, β is alternating, so y β yᵀ = 0 and y β y′ᵀ = y′ β yᵀ; as adj(L[I_F]) is
symmetric, the terms of Σ_P c(P) cancel in pairs and the diagonal terms vanish. ∎

The argument for c(P) does not apply to c′(P): the matched matrix L[I′_F u; I′_F v] is not
symmetric, its adjugate need not be, and the rows y_u and columns y_v differ. *Observed:* in
all computed cases with m = 4 (section 8) every INV(I_F) is ≡ 0 (mod 4), also when
y β yᵀ ≠ 0 for some fixed vertices.

## 5. The reduction (proved)

**Theorem 6.** In the setting of F\* with m = 3 or m ≥ 5,

  (−1)^K Ham(u, v) ≡ |X|  (mod 4).

So for these m, Conjecture F\* is equivalent to: *the number of nonzero terms of the path form
of the minor-product identity, |X| = #{I ⊆ W : det L[I] = det L[I′u; I′v] = 1 over F₂}, is
divisible by 4.* For m = 4 the same holds up to the term 2 Σ_{I_F} δ Σ_P c′(P).

*Proof.* Corollary 1′ (m ≥ 2), (2.1), (2.2) with Lemma 3a (|X^τ| ≡ 0), and Lemma 5. ∎

The involution enters only through |X^τ| and the invariant terms; |X| itself is defined
without τ, but without an involution neither |X| nor Ham(u, v) need be ≡ 0 (mod 4), and
they need not agree (*observed*, `nosym_8.txt`: 30 random graphs with L² ≡ 0 and K = 8, 840
pairs; |X| ≡ 2 for 32 pairs, Ham ≡ 2 for 48 pairs, the two differ modulo 4 for 20 pairs). So
a proof of |X| ≡ 0 (mod 4) has to use τ again.

(Added with the fourth part, 2026-12-31: the last sentence is too general. It rests on the
example K = 8, and it is wrong for K = 2 · rank L with K ≡ 2 (mod 4), K ≥ 10: there
|X| ≡ 0 (mod 4) for every pair u ≠ v without any automorphism (Theorem 15.8). In the samples
the same held for K = 2 · rank L ≡ 0 (mod 4), K ≥ 12 (observation (15.11), not proved). The
statement that Ham(u, v) need not be ≡ 0 (mod 4) without an involution is not affected.)

## 6. Cases settled (proved, given section 5)

**Corollary 7 (low rank).** If m = 3 or m ≥ 5 and K − 1 > 2ρ, then 4 | Ham(u, v). For even
K this means ρ < K/2, for odd K, ρ < (K − 1)/2.

*Proof.* The two minors in a_I have sizes summing to K − 1, so one exceeds ρ and vanishes
modulo 2. Hence X = ∅. ∎

(For comparison: Theorem T gives only parity; the attempt record of 2026-12-08 estimated
that an Ax-type count would need ρ below about K/2 − 1 and did not carry it out.)

**Proposition 8 (K = 2ρ + 1).** Let K = 2ρ + 1 and let C be the row space of L. Then

  |X| ≡ (ρ + 1) · z  (mod 4),

where z is the number of minimal codewords of C of weight ρ + 1 that vanish at u and v (a
codeword is minimal if no other nonzero codeword has its support inside its support).
Consequently, for m = 3 or m ≥ 5 and odd K, 4 | Ham(u, v) unless K ≡ 3 (mod 8); for
K ≡ 3 (mod 8) (and ρ = (K − 1)/2) it holds if and only if z is even.

*Proof.* By Step 6 of the derivation in PR 24 (K = 2ρ + 1), I ∈ X exactly when Y = V∖I, of
size ρ + 1, contains u and v, the columns b_y (y ∈ Y) of a basis matrix B of C have rank ρ,
and their unique relation Z contains u and v and has odd size. Group the I by Z. For a fixed
Z, the number N_Z of such Y is the number of bases of the reduced matrix B̄ with q = ρ + 1 − |Z|
rows (as in the counting lemma), and B̄B̄ᵀ = 0. By Cauchy–Binet over ℤ, exactly as in Lemma 3a,
N_Z ≡ det(B̃B̃ᵀ) (mod 4) and det(B̃B̃ᵀ) ≡ 0 (mod 2^q). So N_Z ≡ 0 (mod 4) for q ≥ 2, and only
|Z| = ρ (q = 1) can contribute modulo 4. (Corrected on 2026-12-31 together with Lemma 3a: the
first version stated N_Z ≡ 0 (mod 2^q).) (Added on 2026-12-31 after a line-by-line re-check:
the case q = 0, Z = Y, was not mentioned. It cannot occur: Z has odd size, so 1 + Z is a
nonzero word of C vanishing on Y, while the columns b_y (y ∈ Y) have rank ρ = dim C, so no
nonzero word of C vanishes on Y.) Then the
span U of the b_z (z ∈ Z) is a hyperplane, and Y = Z ∪ {y} qualifies exactly when b_y ∉ U,
that is, when y lies in the support of the unique nonzero codeword c vanishing on Z. Since K
is odd and |Z| is odd, Z ∈ 1 + C (as C^⊥ = C ∪ (1 + C)), so c = 1 + Z and N_Z = K − ρ = ρ + 1.
The sets Z with |Z| = ρ correspond to the codewords c = 1 + Z: weight ρ + 1, vanishing at u,
v, and minimal (the codewords supported inside supp c are those vanishing on Z, which form
{0, c}); conversely each such c gives such a Z. If ρ is even no Z of odd size ρ exists. If
ρ ≡ 3 (mod 4) then ρ + 1 ≡ 0. The last statement follows from Theorem 6. ∎

*Observed:* for ρ ≡ 1 (mod 4) the number z was even (in fact ≡ 0 (mod 4)) in every computed
case, for all pairs u, v and without any use of τ: all graphs of rank 5 in every 400th graph
of the list (K, f) = (11, 5) and every 100th of (11, 3) (`oddk_*.txt`), and random
self-orthogonal even codes of dimension 5 and 9 (`zcount.txt`, 300 and 40 codes). For
ρ = 3, z is odd for some pairs, but then ρ + 1 ≡ 0 (mod 4). So the case K ≡ 3 (mod 8) of F\*
(for m = 3 or m ≥ 5) would follow from the coding statement "z is even when ρ ≡ 1 (mod 4),
ρ ≥ 5", which does not involve the involution; it is not proved.

**Remark (K = 2ρ, terms with |I| = ρ − 1; proved the same way).** For K = 2ρ, the terms of X
with |I| = ρ − 1 (step (7a) of PR 24) are grouped by a relation Z ∈ C with weight σ(Z, Z) = 1;
the groups have size ≡ 0 (mod 4) except for |Z| = ρ, where the size is ρ. So these terms
contribute ≡ 0 (mod 4) unless ρ ≡ 2 (mod 4). The terms with |I| = ρ (step (7b)) are not
controlled: their number modulo 4 depends on the bilinear form σ restricted to codewords, and
no argument was found. *Observed:* both parts are ≡ 0 (mod 4) in all sampled cases with
m ≥ 3. (Added on 2026-12-31 after the re-check: here too the case Z = Y, |Z| = ρ + 1, cannot
occur for ρ ≥ 2, because 1 ∈ C for even K and 1 + Z would be a nonzero word of C vanishing
on Y.) (Added with the fourth part, 2026-12-31: for odd ρ ≥ 5 the terms with |I| = ρ are now
controlled, without the involution: their number is ≡ 0 (mod 4) by Theorem 15.8. For even ρ
see Proposition 15.10.)

## 7. Why four moved vertices fail

For m = 2 and Q ≠ 0, n_Q = 2 (Lemma 3a), so |X^τ| = 2g_F and INV(I_F) ≡ 2δδ′ + … need not
vanish; for m = 1 the term 2 Ham_{G[F]}(u, v) c_τ of Corollary 1′ survives (c_τ = A_{a,τa}).
This agrees with the exhaustive data of 2026-12-08: counts ≡ 2 (mod 4) occur for two and four
moved vertices only. In the language of this record, the hypothesis "at least 6 moved
vertices" is used exactly in Lemma 3a (a self-dual code of length at least 4 has a number of
information sets divisible by 4) and, for m ≥ 6, in Lemma 3b.

## 8. Computations

Programs and outputs in
[`../experiments/2026-12-31-f-star-mod4/`](../experiments/2026-12-31-f-star-mod4/)
(`README.md` there). `fstar_mod4.py` asserts, for every graph and every pair u < v of fixed
vertices: Corollary 1′ (with exact integer determinants for the invariant I, and for all I
with `FULL=1`), the evenness of c_τ for m ≥ 2, the factorisation of Lemma 2 for every
invariant I, (2.2), n_Q ≡ 0 (mod 4) for m ≥ 3, Lemma 5 for m ≠ 4, and Theorem 6 for m ≠ 4;
for m = 4 it records the number of I_F with INV(I_F) ≢ 0. `oddk.py` asserts Proposition 8.
Inputs: the complete lists of graphs with L² ≡ 0 for (K, f) = (7, 3), (8, 2), (8, 4),
(9, 3), every 20th graph for (10, 2), every 40th for (10, 4), every 300th for (11, 3)
(lists written by `exhaust.c` of 2026-12-08), and random samples for (K, f) = (12, 2),
(12, 6), (13, 3), (14, 2): 65,283 pairs (u, v) in all, 4,907 of them with m = 4. All
assertions passed, and for m = 4 every INV(I_F) was ≡ 0 (mod 4); the counts are in the
`check_*.txt` files.
`oddk.py` was run on all graphs of rank 3 of (7, 3) and of rank 4 of (9, 3), and on the
graphs of rank 5 among every 100th graph of (11, 3) and every 400th of (11, 5)
(`oddk_*.txt`). `zcount.py` counts z for random self-orthogonal codes. The random samples
reach rank Q = 2 but not rank Q = 3 for m = 6, so the case s ≥ 3 of Lemma 3b was tested
separately by `betacheck.py` on random self-dual codes (`betacheck.txt`): β = 0 for all 30
codes of length 6 and all 30 of length 8; for length 4, β ≠ 0 for 23 of 30 codes (as Lemma 3b
allows). n_Q was 4, 8, and 16 or 56 respectively.

## 9. What remains open, and relation to the hypercube question

1. **K = 2ρ** (C self-dual): show |X| ≡ 0 (mod 4) using τ, for m = 3 or m ≥ 5. The terms with
   |I| = ρ − 1 are settled unless ρ ≡ 2 (mod 4) (remark in section 6); the terms with |I| = ρ
   are the main obstacle. Section 10 gives an equivalent target that does not involve |X|:
   statement (10.2) for τ-adapted integer lifts, which also covers m = 4.
2. **K ≡ 3 (mod 8), ρ = (K − 1)/2:** show that the number z of minimal codewords of weight
   ρ + 1 vanishing at u, v is even (observed for all pairs, without τ; section 6). An
   equivalent form: extend C by a coordinate ∞ to the self-dual code D = (C × 0) + ⟨1⟩ of
   length 2s, s = ρ + 1 ≡ 2 (mod 4); then z counts the minimal words of D of weight s that
   vanish at u, v and ∞.
3. **m = 4:** show Σ_{I_F} δ Σ_P c′(P) ≡ 0 (mod 2), or treat m = 4 otherwise. (Settled for
   K − 1 > 2ρ by Corollary 10; open for K = 2ρ + 1 and K = 2ρ.)

The quotient graphs Γ_odd of the hypercube question (attempt of 2026-12-08, point 13) have
even K and, in all classes computed except n = 9 and one class of n = 8, rank exactly K/2.
So the open classes fall under item 1 and **no open class of the hypercube question is
settled here.** The involutions fixing a relevant pair move K/2 vertices, so m = K/4 (m = 4
for K = 16); this was checked for n ≤ 11 in section 10.

(Added with the third part, 2026-12-31: section 14 replaces this list. Item 2 and the odd
case of item 3 are now covered for K ≡ 1 (mod 4) by Theorem 12.3, and for K ≡ 3 (mod 4) they
are reduced to observation (12.6).)

(Added with the fourth part, 2026-12-31: section 16 replaces section 14. Item 1 is now
proved for K ≡ 2 (mod 4) and m = 3 or m ≥ 5 (Corollary 15.9); the hypercube classes have
K ≡ 0 (mod 4) and stay open. The statement above that the involutions fixing a relevant pair
move K/2 vertices holds for n = 12 as well, but not for n = 13, where 46 of the 93
involutions move 192 of the 256 vertices (`quotient_pair_rank.txt`).)

## 10. A factorised integer lift (second part, 2026-12-31)

This section was added later the same day, when the work on item 1 of section 9 continued.

**Lemma 9 (proved).** In the setting of F\* with m ≥ 2, let C be the row space of L and
ρ = dim C. There is a ρ × K basis matrix B of C whose rows are permuted by τ: τ(b_i) = b_{π(i)}
for a permutation π of the row indices with π² = 1, where (τc)(x) = c(τx). Let S be the
symmetric matrix with L = BᵀSB over F₂ (Step 2 of PR 24), let B̃ be an integer matrix with
B̃ ≡ B (mod 2) whose rows are permuted by τ in the same way, let S̃ be S with entries 0, 1, and
put N = B̃ᵀS̃B̃. Then

  (−1)^K Ham(u, v) ≡ P := Σ_{I⊆W} det N[I] · det N[I′u; I′v]  (mod 4).

*Proof.* C is τ-invariant, so it is a module over F₂[⟨τ⟩] ≅ F₂[s]/(s²). Every finitely
generated module over this ring is a direct sum of copies of F₂[s]/(s) (a τ-fixed vector) and
F₂[s]/(s²) (a pair c, τc of independent vectors), which gives B. For B̃, lift each τ-fixed row
to a τ-invariant integer vector and each pair c, τc to c̃, τc̃. With Π the permutation matrix
of π and T that of τ, B̃T = ΠB̃ and BT = ΠB. Since L is τ-invariant and B has full row rank,
ΠᵀSΠ = S, hence ΠᵀS̃Π = S̃, and N is symmetric, τ-invariant (TᵀNT = N exactly) and N ≡ L
(mod 2). Apply Lemma 1 to the merged matrix of N. The proof of Corollary 1′ uses only that N is
symmetric, τ-invariant and ≡ L (mod 2) in its treatment of the permutations with c(σ) ≥ 2,
so these give 0 (mod 4) for m ≥ 2. The (K − 1)-cycles give (−1)^K H_N, where
H_N = Σ Π_{j} N_{y_j y_{j+1}} over the orderings u = y_0, y_1, …, y_{K−2}, y_{K−1} = v of V. Write
N_xy ≡ A_xy + 2E_xy (mod 4) for x ≠ y, with E_xy ∈ {0, 1}; E is symmetric and τ-invariant. A
product with two even factors is ≡ 0 (mod 4). If all factors are odd, all pairs are edges and
the product is ≡ Π(1 + 2E_e) ≡ 1 + 2Σ_e E_e. If exactly one factor is even, it is 2E_e at a
non-edge. Hence H_N ≡ Ham(u, v) + 2Z (mod 4), where Z is the number of pairs (ordering, j) with
E_{y_j y_{j+1}} = 1 and all other consecutive pairs adjacent in G. τ acts on these pairs by
(y, j) ↦ (τy, j); an ordering of all of V fixed by τ would need τ = 1, so the action is free and
Z is even. ∎

So, for m ≥ 2 (τ moves at least 4 vertices), Ham(u, v) modulo 4 is a polynomial in a τ-adapted
integer lift of a factorisation of L. This is weaker than Theorem 6 in one respect (it says
nothing about |X|) and stronger in another (it holds for m = 2 and m = 4). Its use is that N
has rank ρ over ℚ, so every minor of N of size greater than ρ is exactly 0, and the remaining
minors factor by Cauchy–Binet.

*Check.* `lift_k2r.py` asserts P ≡ Ham(u, v) (mod 4) for the τ-adapted lift in every case of
the table below, including m = 2 with Ham(u, v) ≡ 2. For a random lift that is not τ-adapted
the congruence fails in some cases (for example P ≡ 2 and Ham ≡ 0 in 46 of 150 pairs at
(K, f) = (14, 6)), so the τ-adapted lift is needed.

**Corollary 10 (proved, given Lemma 9).** If τ moves at least 4 vertices and K − 1 > 2ρ, then
4 | Ham(u, v) for all fixed u ≠ v.

*Proof.* In every term of P one minor has size greater than ρ, so P = 0. ∎

This extends Corollary 7 to m = 2 and m = 4. For m = 2 it is sharp in rank: all counts
≡ 2 (mod 4) of the complete lists (7, 3) and (8, 4) have ρ = (K − 1)/2 or ρ = K/2, and none
has smaller rank (`lowrank.py`, outputs `lowrank_*.txt`; also every 20th graph of (10, 2) and
every 300th of (11, 3), m = 4, no exception). Corollary 10 does not touch the hypercube
quotient graphs, which have ρ = K/2 in all computed classes but two.

**The case K = 2ρ in this form.** Write the columns of B̃ as β_x ∈ ℤ^ρ, [Y] for the determinant
of the columns β_y, y ∈ Y (|Y| = ρ, in increasing order), and ω(Y) ∈ ℤ^ρ for the vector of
signed maximal minors of the columns of Y when |Y| = ρ − 1 (ω_a(Y) = (−1)^a times the minor
without row a). Only |I| = ρ − 1 and |I| = ρ contribute to P, and Cauchy–Binet gives

  P = det S̃ · Σ_{a,b} (adj S̃)_{ab} Φ_{ab},
  Φ = Σ_{|I|=ρ} [I]² ω(I′u) ω(I′v)ᵀ + Σ_{|I|=ρ−1} [I′u][I′v] ω(I) ω(I)ᵀ   (10.1)

(I ⊆ W, I′ = W ∖ I, with u and v in the last position). Φ depends only on B̃. For ρ ≥ 3 the
mod 2 argument of PR 24 (Step 7) gives P ≡ 0 (mod 2) for every invertible symmetric S; as
P ≡ Σ_a (adj S̃)_aa Φ_aa + Σ_{a<b} (adj S̃)_ab (Φ_ab + Φ_ba) (mod 2) and the invertible
symmetric matrices span all symmetric matrices over F₂ when ρ ≥ 2, Φ_aa and Φ_ab + Φ_ba are
even; let ψ_aa = Φ_aa/2 and
ψ_ab = (Φ_ab + Φ_ba)/2 (a < b), modulo 2. Then P ≡ 2 Σ_{a≤b} (S⁻¹)_{ab} ψ_ab (mod 4), and
by Lemma 9 F\* for K = 2ρ and m ≥ 2 is equivalent to: this pairing vanishes for every
τ-invariant S. For a τ-adapted lift ψ is invariant under π, so the pairing vanishes for all
τ-invariant S whenever

  (10.2)  ψ_ab = 0 for every index pair {a, b} (a ≤ b) with {π(a), π(b)} = {a, b},

that is, for a = b fixed by π, for a ≠ b both fixed by π, and for b = π(a). (10.2) is a
statement about the code C, the involution and the lift alone; the graph enters only through S.

*Observed* (`lift_k2r.py`, table below): (10.2) holds for every τ-adapted lift tested with
m ≥ 3, including m = 4 (8 moved vertices) and codes without words of weight 2 (which is the
situation of the hypercube quotient graphs; there no two columns of L are equal). It fails for
m = 2, exactly where F\* fails. ψ itself is often nonzero (for example in 76 of 120 pairs at
(12, 4) and 78 of 150 at (14, 6)), so (10.2) is not an identity that holds for every lift, and
the τ-invariance of S is needed. Choosing the lift so that B̃B̃ᵀ ≡ 0 (mod 4) off the diagonal
(possible for every self-dual code) does not make ψ vanish either (scratch computation with the
codes e₈ and d₁₂, not kept), so (10.2) does not follow from Cauchy–Binet with an extra factor 2
alone. No proof of (10.2) was found.

| (K, f) | m | codes | words of weight 2 | pairs | (10.2) | Ham ≢ 0 (mod 4) |
|---|---|---|---|---|---|---|
| (8, 2) | 3 | 40 | all | 40 | 40 | 0 |
| (8, 4) | 2 | 40 | some | 240 | 192 | 24 |
| (10, 2) | 4 | 40 | all | 40 | 40 | 0 |
| (10, 4) | 3 | 40 | all | 240 | 240 | 0 |
| (12, 2) | 5 | 20 | all | 20 | 20 | 0 |
| (12, 4) | 4 | 20 | none | 120 | 120 | 0 |
| (12, 6) | 3 | 20 | all | 300 | 300 | 0 |
| (14, 4) | 5 | 10 | all | 60 | 60 | 0 |
| (14, 6) | 4 | 10 | none | 150 | 150 | 0 |
| (14, 8) | 3 | 10 | all | 280 | 280 | 0 |
| (16, 4) | 6 | 10 | none | 60 | 60 | 0 |
| (16, 8) | 4 | 10 | none | 60 | 60 | 0 |
| (18, 6) | 6 | 3 | none | 9 | 9 | 0 |

Columns: random τ-invariant self-dual codes with a basis permuted by τ (one random τ-invariant S
per code); whether the codes contain words of weight 2; pairs u < v of fixed vertices (capped
at 6 per code for K = 16 and 3 for K = 18); pairs where (10.2) holds for the τ-adapted lift;
pairs with Ham(u, v) ≢ 0 (mod 4) for the graph L = BᵀSB. The generator found no codes
without words of weight 2 for (16, 2), (16, 6) and (16, 10). All assertions of the program
passed. Samples are small; graphs with K = 14 to 18 lie beyond the exhaustive search of
2026-12-08 (K ≤ 12), so the zeros in the last column are also new, weak evidence for F\*.

**Involutions of the hypercube quotient graphs** (`quotient_involutions.py`, outputs
`quotient_involutions_n*.txt`). For n = 7 to 11, every involution in the image of
W = N(D)/D that fixes a pair (U, V) with U ∈ A_odd, V ∈ B_odd, U ≠ V moves exactly K/2
vertices: 8 of 16 for n = 8 (five classes) and 32 of 64 for n = 11 (four classes); for
n = 7, 9, 10 there is no such involution. So m = K/4: m = 4 occurs only for n = 8, and for
n = 11 m = 16, inside the range of Theorem 6. In all these graphs no two columns of L are
equal except for n = 7, n = 9 and the class (4−)(4−) of n = 8 (so the code C has no word of
weight 2), and C restricted to the fixed vertices has rank 6 of 8 (n = 8, except 3 for (4−)(4−)) and
22 of 32 (n = 11), so the fixed set is not an information set. The class (4−)(4−) of n = 8 has
K = 16, ρ = 6 and m = 4, so Corollary 10 gives 4 | Ham(U, V) for its pairs with a stabilizer
of order 2; that class is not covered for another reason (an element of N(D) exchanges the
reflection classes, attempt record of 2026-12-08, point 11), so this does not settle it.
n = 12 and 13 were not run.

**Formalization.** Nothing was formalized in Lean. The reduction uses integer determinants,
Cauchy–Binet over ℤ, block factorisations and a group action on subsets; it is a candidate
for formalization only after the researcher has checked it and decided whether the partial
result is worth recording as a result.

**Novelty.** Not assessed. The results are AI drafts. The identity of Lemma 1 is the integer
form of a published argument (arXiv:1710.01783, Theorem II.3.2.2, as quoted in PR 24); the
counting of information sets of a self-dual code modulo 2^s by Cauchy–Binet is elementary and
probably known.

## 11. Counting paths by the order of a and τa (third part, 2026-12-31)

This section and sections 12 to 14 were added later the same day, after the researcher asked
(2026-12-31) to rethink the work and then to continue all open cases. The re-check of sections
1 to 10 found no error; it found one case not mentioned in the proof of Proposition 8 and in
the remark after it (notes added there). The rethinking produced a shorter route, which does
not use sections 1 to 10 and needs neither integer lifts nor the splitting by τ-orbits.

In this section G is any simple graph on V with adjacency matrix A (no hypothesis on the
Laplacian), u, v, a, b are distinct vertices, W₀ = V ∖ {u, v, a, b}, and for I ⊆ W₀,
I′ = W₀ ∖ I. N(a<b) is the number of Hamiltonian u–v paths, directed from u to v, in which a
comes before b. For a symmetric matrix M over F₂ with M_xy = A_xy for x ≠ y (any diagonal) put

  Θ_M(a, b) = Σ_{I ⊆ W₀} det M[I ∪ a ; I ∪ b] · det M[I′ ∪ {b, u} ; I′ ∪ {a, v}] ∈ F₂.

**Lemma H′ (proved).** N(a<b) ≡ Θ_M(a, b) + A_ab · Ham_{G−a−b}(u, v) (mod 2). In particular
Θ_M(a, b) does not depend on the diagonal of M.

*Proof.* Expand both determinants as sums over bijections. A bijection σ₁ : I ∪ {a} → I ∪ {b}
with Π M_{x,σ₁(x)} = 1 is a set of arcs x → σ₁(x), each an edge of G or a loop at a vertex
with M_xx = 1, forming a directed path from a to b and directed cycles (loops and cycles
x → y → x included) that together cover I ∪ {a, b}. A bijection
σ₂ : I′ ∪ {b, u} → I′ ∪ {a, v} of weight 1 is in the same way a pair of directed paths that
start at b and u and end at a and v in some order, and cycles covering the rest of I′. So
Θ_M(a, b) is the parity of the number of triples (I, σ₁, σ₂). If a triple has a cycle, move
the cycle containing the least vertex that lies on a cycle to the other side (its vertices
leave I and join I′, or conversely). This is an involution without fixed points on the
triples with a cycle. In the remaining triples every vertex of I is on the path a ⇝ b and
every vertex of I′ on the two paths of σ₂, and there are two types.
(i) σ₂ consists of paths u ⇝ a and b ⇝ v. The three paths form a Hamiltonian path
u ⇝ a ⇝ b ⇝ v, and every Hamiltonian u–v path with a before b arises from exactly one triple
(I is the set of vertices strictly between a and b). There are N(a<b) such triples.
(ii) σ₂ consists of paths b ⇝ a and u ⇝ v. Then a ⇝ b ⇝ a is a directed cycle Z, disjoint from
the path u ⇝ v, and together they cover V. Reversing Z (I becomes the set of inner vertices
of the former path b ⇝ a; M is symmetric) is an involution on these triples; its fixed points
are the triples in which both paths between a and b have no inner vertex, that is, Z is
a → b → a. These exist only if A_ab = 1, and then they correspond to the Hamiltonian u–v
paths of G − a − b. ∎

**Lemma H (proved).** Let τ be an automorphism of G of order 2, u ≠ v vertices fixed by τ and
a a vertex moved by τ. Then Ham(u, v) = 2 · N(a<τa).

*Proof.* τ maps Hamiltonian u–v paths to Hamiltonian u–v paths, keeps their direction, and
exchanges the paths with a before τa and those with τa before a. ∎

**Theorem H (proved).** Let τ be an automorphism of G of order 2 with m ≥ 2 moved pairs,
u ≠ v fixed vertices, a a moved vertex, and M as above. Then

  Ham(u, v) ≡ 2 · Θ_M(a, τa)  (mod 4).

For m = 1, Ham(u, v) ≡ 2 Θ_M(a, τa) + 2 A_{a,τa} Ham_{G−a−τa}(u, v) (mod 4).

*Proof.* By Lemmas H and H′, Ham(u, v) = 2N(a<τa) ≡ 2Θ_M(a, τa) + 2A_{a,τa} Ham_{G−a−τa}(u, v)
(mod 4). If m ≥ 2, τ restricts to an automorphism of G − a − τa that fixes u and v and moves
a vertex, so Ham_{G−a−τa}(u, v) is even by Lemma H. ∎

**Corollary 11 (proved).**
(a) Conjecture F\* is equivalent to: Θ_L(a, τa) = 0 over F₂ whenever L² ≡ 0 (mod 2) and
m ≥ 3 (for one, or equivalently every, moved vertex a).
(b) Let G have an automorphism of order 2 with at least two moved pairs that fixes u ≠ v. If
some symmetric matrix M over F₂ with off-diagonal part A has 2 · rank M < K − 1, then
4 | Ham(u, v).

*Proof.* (a) is Theorem H with M = L. (b) In a nonzero term of Θ_M both minors are nonzero,
so |I| + 1 ≤ rank M and |I′| + 2 ≤ rank M; adding, K − 1 ≤ 2 rank M. ∎

Part (b) with M = L is a second proof of Corollary 10, and it shows that Corollary 10 does
not need the hypothesis L² ≡ 0. Theorem H holds for four moved vertices as well; the
hypothesis "at least 6 moved vertices" of F\* can therefore enter only in the proof that
Θ_L(a, τa) vanishes (for four moved vertices Θ_L(a, τa) = 1 occurs, for example at K = 7).

*Checked (not part of the proofs):* `theta_order.py` verifies Lemma H′ for 18,400 random
choices (random graphs on 5 to 9 vertices, random diagonals, random u, v, a, b) and Lemma H
and Theorem H for 8,320 choices on random graphs with an involution (1 to 4 moved pairs, 2 to
4 fixed vertices); output `theta_order.txt`.

## 12. Odd K (third part, continued)

Let L² ≡ 0 (mod 2), let C be the row space of L over F₂ and ρ = dim C. The rows of L are
orthogonal to each other, so C ⊆ C^⊥, every word of C has even weight, and 2ρ ≤ K. Let B be a
ρ × K basis matrix of C. Then L = BᵀSB with S symmetric and invertible: write L = XB, choose E
with BE = 1 and put S = EᵀLE; then BᵀSB = (EB)ᵀL = (EB)ᵀBᵀXᵀ = Bᵀ(BE)ᵀXᵀ = L, and
rank S ≥ rank L = ρ. Hence for sets R, T of ρ vertices det L[R; T] = [R]_C [T]_C, where
[R]_C = 1 if the columns R of B are independent (R is an information set of C) and 0 otherwise.

Let K be odd. If 2ρ < K − 1, then Θ_L = 0 by Corollary 11 (b). So let K = 2ρ + 1 and
s = ρ + 1.

**The extended code.** 1 ∈ C^⊥ and 1 ∉ C, so C^⊥ = C ⊕ ⟨1⟩. Add a coordinate w and put
D⁺ = (C × 0) ∪ ((1 + C) × 1), a code of length 2s and dimension s on Ω = V ∪ {w} (the
coordinate w is the coordinate ∞ of section 9, item 2). D⁺ is self-dual: for c, c′ ∈ C the
words (c, 0), (c′, 0) and (c, 0), (1 + c′, 1) are orthogonal because c has even weight, and
(1 + c) · (1 + c′) + 1 = K + 1 ≡ 0.

In the rest of this section D⁺ is any self-dual binary code of length 2s on a set Ω. A set
J ⊆ Ω is called *independent* if no nonzero word of D⁺ has its support inside J; this means
that the columns J of a generator matrix are linearly independent, because D⁺ is its own
dual. For |J| = s write [J] = 1 if J is independent (an information set), [J] = 0 otherwise.
Three standard facts are used. (F1) [J] = [Ω ∖ J], since Ω ∖ J is an information set exactly
when no nonzero word vanishes on it. (F2) For independent J the subcode
R(J) = {c ∈ D⁺ : c vanishes on J} has dimension s − |J|, and J ∪ T is independent exactly
when no nonzero word of R(J) vanishes on T (for |J ∪ T| = s). (F3) 1 ∈ D⁺ and all weights and
all intersections of two words are even. For the code D⁺ of a graph, a set R of ρ vertices
is an information set of C exactly when [R ∪ w] = 1, because the words of D⁺ supported in
R ∪ {w} correspond to the words of C^⊥ supported in R.

**(12.1) (proved).** For K = 2ρ + 1 and distinct vertices u, v, a, b,

  Θ_L(a, b) = Σ_{I ⊆ W₀, |I| = s−2} [I a w] [I b w] [I a v] [I b u],

with the brackets of D⁺.

*Proof.* A nonzero term of Θ_L has |I| + 1 ≤ ρ and |I′| + 2 ≤ ρ, and |I| + |I′| = 2ρ − 3, so
|I| = ρ − 1 = s − 2 and both minors have size ρ. Then det L[I ∪ a; I ∪ b] = [I a w][I b w] and
det L[I′ ∪ {b, u}; I′ ∪ {a, v}] = [I′ b u w][I′ a v w] = [I a v][I b u] by (F1). ∎

For a self-dual code D⁺ of length 2s and five distinct coordinates a, b, u, v, w, let
S = {a, b, u, v, w}, W₀ = Ω ∖ S, and let Θ = Θ(D⁺; a, b, u, v, w) ∈ F₂ be the right-hand side
of (12.1).

**Definition.** An *extremal subcode* is a 2-dimensional subcode R ⊆ D⁺ whose zero set
P₀ = Ω ∖ supp R is independent and has s − 2 elements. Its *blocks* X₁, X₂, X₃ are the classes
of supp R on which the words of R agree; the nonzero words of R are the X_i ∪ X_j. R has
*type P5* (for the given five coordinates) if S ⊆ supp R and each of the pairs {v, a}, {a, w},
{w, b}, {b, u} meets two blocks.

**Lemma 12.2 (proved).** Let s ≥ 3.
(a) Θ ≡ the number of extremal subcodes of type P5 (mod 2).
(b) Every block of an extremal subcode is nonempty and has even size, and if an extremal
subcode exists then s is even.

*Proof.* (a) Let I ⊆ W₀ with |I| = s − 2. If I is dependent its term is 0. Otherwise R(I) has
dimension 2 and, by (F2), for x, y ∉ I, [I x y] = 1 exactly when no nonzero word of R(I)
vanishes at x and y, that is, when x and y lie in supp R(I) and in different classes. So the
term of I is 1 exactly when R(I) satisfies the two conditions of type P5, and it depends only
on R(I). Fix a 2-dimensional subcode R satisfying them, with zero set Z ⊆ W₀. The sets I with
R(I) = R are the independent (s − 2)-subsets of Z; let n(Z) be their number. The restriction
D⁺|_Z of D⁺ to Z has dimension at most s − 2. If it is smaller, n(Z) = 0. If it is s − 2, let
G_Z be a generator matrix of D⁺|_Z; by Cauchy–Binet n(Z) ≡ Σ_I det(G_{Z,I})² = det(G_Z G_Zᵀ)
(mod 2), which is 1 exactly when no nonzero word of D⁺|_Z is orthogonal to D⁺|_Z. A vector on
Z is orthogonal to D⁺|_Z exactly when its extension by zero lies in D⁺, and these extensions
restrict to words of D⁺|_Z. So n(Z) is odd exactly when no nonzero word of D⁺ is supported
in Z, that is, when Z is independent; then |Z| = s − 2 and R is extremal.
(b) By (F3), P₀ ∪ X_i = 1 + (X_j ∪ X_k) ∈ D⁺. If X_i were empty, P₀ ≠ ∅ would be the support
of a word, contradicting independence. The words P₀ ∪ X_i and X_i ∪ X_j meet in X_i, so
|X_i| is even. The weight of P₀ ∪ X_i is s − 2 + |X_i|, so s is even. ∎

**Theorem 12.3 (proved).** If s is odd, s ≥ 3, then Θ(D⁺; a, b, u, v, w) = 0 for every
self-dual code D⁺ of length 2s and all five coordinates. Consequently, if L² ≡ 0 (mod 2) and
K ≡ 1 (mod 4), then Θ_L(a, b) = 0 for all distinct u, v, a, b, and

  4 | Ham(u, v)

whenever G has an automorphism of order 2 with at least two moved pairs that fixes u ≠ v.

*Proof.* The first statement is Lemma 12.2. For the graph, 2ρ ≤ K − 1. If 2ρ < K − 1 use
Corollary 11 (b). If 2ρ = K − 1 then s = (K + 1)/2 is odd and Θ_L(a, b) = 0 by (12.1). The
divisibility follows from Theorem H. ∎

So F\* holds for K ≡ 1 (mod 4), also for involutions moving exactly 4 or 8 vertices. This
agrees with the exhaustive search of 2026-12-08, which found no count ≡ 2 (mod 4) for
(K, moved vertices) = (9, 4), and it does not use sections 1 to 10. (For odd K, sections 5
and 6 gave the cases K ≢ 3 (mod 8) for m = 3 or m ≥ 5.)

**The case s even.** Here extremal subcodes exist and Θ = 1 occurs for s = 4 (the code e₈;
this is the failure of four moved vertices at K = 7). The sum can be rewritten in terms of
minimal codewords.

**Lemma 12.4 (proved).** Let s be even, s ≥ 4. Then Θ ≡ #𝒜 + #ℬ (mod 2), where 𝒜 is the set
of minimal codewords d of weight s with d ∩ S = {a, w} and [d − a − w + b + u] = 1, and ℬ is
the set of minimal codewords d of weight s with d ∩ S = {b, w} and [d − b − w + a + v] = 1.

*Proof.* (P1) For |J| = s, [J] ≡ #{d ∈ D⁺ : supp d ⊆ J} (mod 2), because these words form a
subspace, which is trivial exactly when J is independent. Apply (P1) to [I a w] and [I b w]:

  Θ ≡ Σ_{(d,d′)} Σ_I [I a v][I b u],

over the pairs of codewords with d ∩ S ⊆ {a, w}, d′ ∩ S ⊆ {b, w}, and the sets I ⊆ W₀ with
|I| = s − 2 and I ⊇ Y := (d ∪ d′) ∩ W₀.
(CB) For Y ⊆ W₀ the inner sum equals [Y a v][Y b u] if |Y| = s − 2, [Y a v w][Y b u w] if
|Y| = s − 3, and 0 otherwise. Indeed, if Y ∪ {a, v} or Y ∪ {b, u} is dependent both sides
vanish. Otherwise R′ = R(Y ∪ {a, v}) and R″ = R(Y ∪ {b, u}) have dimension t = s − 2 − |Y|;
take bases (c_i) and (c′_j). By (F2), for T ⊆ W₀ ∖ Y with |T| = t,
[Y T a v] = det(c_i(x))_{i, x∈T} and [Y T b u] = det(c′_j(x))_{j, x∈T}, so by Cauchy–Binet the
inner sum is the determinant of the t × t matrix (Σ_{x ∈ W₀∖Y} c_i(x) c′_j(x)). Since
c_i ⊥ c′_j, c_i vanishes on Y, a, v and c′_j on Y, b, u, the entry is c_i(w) c′_j(w). This
matrix has rank at most 1; its determinant is 1 for t = 0, vanishes for t ≥ 2, and for t = 1
it is c₁(w) c′₁(w) = [Y a v w][Y b u w].
Now evaluate the terms, s even, s ≥ 4. The pair d = d′ = 0 has Y = ∅ and contributes nothing,
since s − 2 and s − 3 are positive. If |Y| = s − 3, then Y ∪ {a, v, w} ⊇ d and
Y ∪ {b, u, w} ⊇ d′, so the term vanishes when d ≠ 0 or d′ ≠ 0. Let |Y| = s − 2.
Y ∪ {a, v} ⊇ d unless w ∈ d, and Y ∪ {b, u} ⊇ d′ unless w ∈ d′; so a nonzero term has
(d = 0 or w ∈ d) and (d′ = 0 or w ∈ d′).
Case d ≠ 0 = d′: Y = d ∖ {a, w} and |d| is even, so a ∈ d, |d| = s and d ∩ S = {a, w}. If d
is not minimal, a nonzero word e ⊊ d exists, and e or d + e avoids w and lies in Y ∪ {a}, so
[Y a v] = 0. If d is minimal, [Y a v] = [d − w + v] = 1: a nonzero word e inside
(d ∖ w) ∪ {v} would contain v by minimality and meet the word 1 + d in the single point v.
So the term is [Y b u] = [d − a − w + b + u], and this case contributes #𝒜.
Case d = 0 ≠ d′: in the same way, #ℬ.
Case d, d′ ≠ 0: w ∈ d ∩ d′. If d = d′ then d ∩ S = {w} and |d| = s − 1 is odd, which is
impossible. If d ≠ d′, the word d + d′ is supported in Y ∪ {a, b}; the term vanishes if
b ∉ d′ (then d + d′ ⊆ Y ∪ {a}) or a ∉ d. Otherwise d ∪ d′ = Y ∪ {a, b, w} has s + 1
elements, but |d ∪ d′| = |d| + |d′| − |d ∩ d′| is even. So this case contributes nothing. ∎

**Remark 12.5 (proved).** (a) The minimal codewords d of weight s that contain two given
points p, q correspond to the extremal subcodes that have {p, q} as a block: P₀ = d ∖ {p, q},
the two other blocks partition Ω ∖ d, and for x, y ∉ d, [d − p − q + x + y] = 1 exactly when
x and y lie in different blocks. (Given d, P₀ is independent, R(P₀) contains 1 + d, and p, q
lie in supp R(P₀) because P₀ ∪ p and P₀ ∪ q are independent. Conversely, if {p, q} is a block
then d = P₀ ∪ {p, q} is a word; a nonzero word e ⊊ d would, after replacing e by d + e, meet
{p, q} in p only, and then meet the word {p, q} ∪ X₂ in one point.)
(b) If a permutation τ of Ω of order 2 preserves D⁺, exchanges a and b and fixes u, v, w, as
for the code of a graph in the setting of F\*, then for even s ≥ 4

  Θ ≡ #{minimal codewords d of weight s : d ∩ S = {b, w}, [d − b − w + u + v] = 1}  (mod 2).

(τ maps 𝒜 onto the set of minimal d of weight s with d ∩ S = {b, w} and
[d − b − w + a + u] = 1; by (a) the points a, u, v lie in the two blocks other than {b, w},
so [d − b − w + a + u] + [d − b − w + a + v] ≡ [d − b − w + u + v].)

**Observation (12.6) (computation only; not proved).** Θ(D⁺; a, b, u, v, w) = 0 for every
self-dual code of length 2s with s ≥ 5 and all five coordinates, in every sample: random
self-dual codes with random five coordinates, 1,000 samples for s = 5; 3,000 for s = 6; 1,200
for s = 7; 6,000 for s = 8; 1,000 for s = 9; 3,000 for s = 10; 500 for s = 12
(`theta_direct.txt`; for s = 8, 10, 12 one of the two runs uses only codes without words of
weight 2). For odd s this is Theorem 12.3. For even s ≥ 6 it is open; in the samples with
s = 6, 8, 10 of `selfdual_theta.txt` the numbers #𝒜 and #ℬ were even separately. For s = 4,
Θ = 1 in 158 of 1,000 samples.

If (12.6) holds for even s ≥ 6, then 4 | Ham(u, v) for every graph with L² ≡ 0 (mod 2), odd
K ≥ 9 and an involution with at least two moved pairs fixing u ≠ v; this is F\* for odd K,
and more, since four moved vertices would be allowed. No involution enters (12.6). The
smallest case, s = 6 (K = 11), is covered for F\* itself by the exhaustive search of
2026-12-08; the first cases of F\* that depend on (12.6) are K = 15 with exactly 8 moved
vertices and K = 19.

(Added on 2027-01-01: observation (12.6) is proved for even s ≥ 6 in the attempt record
[`2027-01-01-conjecture-f-star-triple-form.md`](2027-01-01-conjecture-f-star-triple-form.md), Corollary 3,
through the evenness of #𝒜 and of #ℬ. The proof is a draft that no person has checked; for
s = 6 the statement is also verified by a complete enumeration of the self-dual codes of
length 12.)

**Observation (12.7) (computation only).** For codes without words of weight 2 and k ≤ s/2
points, every type of the k points occurred in an even number of extremal subcodes (the type
records, for each point, whether it lies in P₀ and otherwise which points share its block):
s = 6, 8, 10 with 3, 4, 2 codes and 40 random k-tuples for each k (`extremal_types.txt`). Types
that use at least two blocks were even also for k = s/2 + 1 when s = 6 and 8, but not for one
of the two codes with s = 10. For s = 4 the types of a single point are odd. Type P5 concerns
5 points and uses at least two blocks, so a proof of this evenness for k ≤ s/2, and for k = 5
and types with at least two blocks when s = 8, would give (12.6) for s ≥ 8. No proof was
found; the routes tried are listed in section 14.

*Checked (not part of the proofs):* `odd_graph_theta.py` compares both sides of (12.1) on
random graphs with L² ≡ 0 and K = 5, 7, 9, 11 (4,200 choices of u, v, a, b; output
`odd_graph_theta.txt`). `selfdual_theta.py` verifies Lemma 12.2 (a) and (b), the expansion
after (CB) and Lemma 12.4 on random self-dual codes with s = 3 to 8 and 10 (4,820 samples;
output `selfdual_theta.txt`).

## 13. K = 2 · rank L: the form of Θ_L (third part, continued)

Let L² ≡ 0 (mod 2) and K = 2ρ, ρ = rank L. Then C = C^⊥ is self-dual, the facts (F1) to (F3)
of section 12 hold for C (with s = ρ and Ω = V), and L = BᵀSB as in section 12. Let σ be the
symmetric bilinear form on C with matrix S⁻¹ in the basis of the rows of B,
σ(λB, μB) = λS⁻¹μᵀ. It does not depend on B: σ(Lx, c) = x · c for x ∈ F₂^V and c ∈ C. For a
set R of ρ − 1 vertices let c_R be the nonzero word of C vanishing on R if R is independent,
and c_R = 0 otherwise.

**(13.1) (proved).** For sets R, T of ρ − 1 vertices, det L[R; T] = σ(c_R, c_T). Hence, for
distinct u, v, a, b,

  Θ_L(a, b) = Σ_{J ⊆ W₀, |J| = ρ−3} [J b u v][J a u v] σ(c_{Jbu}, c_{Jav})
       + Σ_{I ⊆ W₀, |I| = ρ−2} [I a v][I b u] σ(c_{Ia}, c_{Ib}).

*Proof.* L[R; T] = B_RᵀSB_T with B_R the ρ × (ρ − 1) matrix of the columns R. If B_R or B_T
has rank less than ρ − 1 both sides vanish. Otherwise let λ_R ≠ 0 with λ_R B_R = 0, so
c_R = λ_R B. By Cauchy–Binet, det L[R; T] is the sum over i of the product of the minors of
B_R and of SB_T obtained by deleting row i. The vector of these minors of B_R is λ_R, and
that of SB_T is the nonzero vector μ with μSB_T = 0, that is, μ = λ_T S⁻¹. So
det L[R; T] = λ_R S⁻¹ λ_Tᵀ. In Θ_L the two minors have sizes |I| + 1 and |I′| + 2, with sum
2ρ − 1, and both are at most ρ. If |I| = ρ − 1, put J = I′; the first minor is
[I a][I b] = [J b u v][J a u v] by (F1) and the second is σ(c_{Jbu}, c_{Jav}). If |I| = ρ − 2,
the first minor is σ(c_{Ia}, c_{Ib}) and the second is [I′ b u][I′ a v] = [I a v][I b u]. ∎

So Θ_L(a, b) is linear in σ: Θ_L(a, b) = ⟨σ, Ψ⟩ for an element Ψ of C ⊗ C that depends only
on the code C and on u, v, a, b. Every nondegenerate symmetric form σ on C occurs (every
invertible symmetric S gives a Laplacian BᵀSB modulo 2 with row space C), and in the setting
of F\* exactly the τ-invariant ones. Without an automorphism Θ_L(a, b) = 1 occurs for every
ρ tested (3 to 7), as it must, since N(a<b) is not even in general. By Corollary 11 (a),
**F\* for K = 2ρ is the statement ⟨σ, Ψ(a, τa)⟩ = 0 for τ-invariant σ and m ≥ 3; it is not
proved.** (Added with the fourth part, 2026-12-31: for odd ρ ≥ 5 and m = 3 or m ≥ 5 it is
now proved, by another route: Corollary 15.9.)

**(13.2) (proved).** Call a set T *closed* if it is independent and equal to the zero set of
R(T). The two sums of (13.1) do not change if they are restricted to closed sets J and I. The
second sum vanishes if ρ is odd (K ≡ 2 (mod 4)).

*Proof.* The term of J depends only on the 3-dimensional subcode R(J), and the term of I only
on R(I). As in the proof of Lemma 12.2 (a), the number of independent sets of the given size
with the same subcode R is odd exactly when the zero set of R is independent. For odd ρ
there is no closed set of ρ − 2 elements, by Lemma 12.2 (b) with s = ρ. ∎

**Lemma 13.3 (proved).** Let T be a closed set of ρ − 3 elements. The support of R(T) is
divided into at most 7 classes Y_p, p ∈ F₂³ ∖ 0, on which the words of R(T) agree. Then
|Y_p| ≡ ρ + 1 (mod 2) for every p; in particular all seven classes are nonempty if ρ is even.

*Proof.* The words of R(T) are c_φ = ⋃_{φ(p)=1} Y_p for the linear forms φ on F₂³. For p ≠ p′
there are two forms with φ(p) = φ(p′) = 1, and the corresponding words meet in Y_p ∪ Y_p′; so
all |Y_p| have the same parity ε by (F3). The word 1 + c_φ is the union of T and three
classes, so ρ − 3 + 3ε is even. ∎

In the terms of the first sum, [J b u v][J a u v] = 1 means that the classes of b, u, v and
those of a, u, v are bases of F₂³, and c_{Jbu}, c_{Jav} are the words c_φ of the forms
vanishing on the classes of b, u and of a, v. No way was found to use the involution in
this form.

**Observation (13.4) (computation only).** In the setting of F\* with K = 2ρ, split each of
the two sums of (13.2) into the terms whose index set is τ-invariant and the remaining terms
(these come in pairs J, τJ). For m ≥ 3 all four parts vanished separately, for all 1,113
pairs (u, v) of the samples: random τ-invariant self-dual codes with random τ-invariant
forms, K = 8 to 18, m = 3 to 6, with and without words of weight 2 (`even_tau_split.txt`).
For m = 2 single parts are nonzero (K = 8 and K = 12), in agreement with the known failures
for four moved vertices; for m = 2 and K = 14, 16 all parts vanished in the samples, which
have 18 codes only. So a proof of F\* for K = 2ρ may be sought separately for the τ-invariant
index sets, where the pair code of section 3 should enter, and for the others.

*Checked (not part of the proofs):* `even_graph_theta.py` verifies (13.1), (13.2) and
Lemma 13.3 on random graphs with K = 6, 8, 10, 12, 14 (3,180 choices of u, v, a, b; output
`even_graph_theta.txt`). `even_tau_split.py` computes the four parts of (13.4).

## 14. State after the third part

**Proved in this record (AI drafts, not checked by a person).** Let G be a simple graph with
an automorphism τ of order 2 fixing u ≠ v.

1. For m ≥ 2, Ham(u, v) ≡ 2Θ_M(a, τa) (mod 4) for every symmetric M over F₂ with off-diagonal
   part A (Theorem H). No hypothesis on L.
2. For m ≥ 2 and 2 · rank M < K − 1 for some such M: 4 | Ham(u, v) (Corollary 11 (b); it
   contains Corollary 10).
3. For L² ≡ 0 (mod 2), K ≡ 1 (mod 4) and m ≥ 2: 4 | Ham(u, v) (Theorem 12.3).
4. For L² ≡ 0 (mod 2), K ≡ 7 (mod 8) and m = 3 or m ≥ 5: 4 | Ham(u, v) (Theorem 6 and
   Proposition 8).

**Open.**

1. K = 2 · rank L (all hypercube quotient classes): ⟨σ, Ψ(a, τa)⟩ = 0 for τ-invariant σ and
   m ≥ 3 (section 13), or equivalently statement (10.2) of section 10 or item 1 of section 9.
   By observation (13.4) the four parts of this sum appear to vanish separately.
2. Odd K = 2 · rank L + 1 with K ≡ 3 (mod 4): statement (12.6) for even s = (K + 1)/2 ≥ 6, a
   statement about self-dual codes without any involution. By Lemma 12.4 it says that
   #𝒜 + #ℬ is even. It would settle K ≡ 3 (mod 8) for all m ≥ 2 and K ≡ 7 (mod 8) for
   m = 2 and m = 4. The earlier target for K ≡ 3 (mod 8), that the number z of Proposition 8
   is even, is a different statement with the same consequence for m = 3 or m ≥ 5.
3. Exactly 8 moved vertices (m = 4): settled when 2 · rank L < K − 1 and when K ≡ 1 (mod 4);
   open for K = 2 · rank L and for K ≡ 3 (mod 4) with K = 2 · rank L + 1 (item 2).

No class of the hypercube question is settled by this record: all open classes have
K = 2 · rank L.

**Routes tried for (12.6) without success** (third part; the programs for these were
exploratory and were not kept).

- Linear relations: five coordinates have 155 possible types under a 2-dimensional subcode.
  A search for a linear relation that expresses the indicator of type P5 through functions
  of the type whose sums over I vanish for a known reason (Cauchy–Binet, as in Lemma 12.4)
  found none. The programs were exploratory and were not kept, so this is recorded only as
  a route tried.
- Generating functions: by (P1), Σ_{I independent} t^{|I|} ≡ W(1 + t, t) (mod 2) for the
  weight enumerator W of D⁺ (proved, one line). A bound on the degree of the analogous
  polynomial with five marked coordinates would give (12.6); the measured degrees showed no
  uniform bound, and the invariant theory of weight enumerators with marked coordinates
  was not worked out.
- Local counts: for a closed set T of s − 3 or s − 4 elements, the number of extremal subcodes
  of type P5 with P₀ ⊇ T need not be even, so a cancellation must involve different T.
- A second moved pair: classifying paths by the order of two moved pairs gave no further
  cancellation.

**Formalization.** Nothing of sections 11 to 13 was formalized in Lean. Lemma H′, Lemma H
and Theorem H are short and self-contained (bijections on path and cycle covers); they are
the natural first candidates once the researcher has checked them.

**Novelty.** Not assessed for sections 11 to 13. Lemma H′ is a variant of the argument
behind Theorem II.3.2.2 of arXiv:1710.01783 (as quoted in PR 24) with two marked vertices;
whether it, or the statements on self-dual codes in section 12, appear in the literature
was not searched.

(Added with the fourth part, 2026-12-31: section 16 gives the state after section 15. Of
the open items above, item 1 is settled for K ≡ 2 (mod 4) and m = 3 or m ≥ 5, and
observation (13.4) is proved in part; see Corollary 15.5 and the table after Remark 15.6.)

## 15. The four parts of observation (13.4), and a proof of F\* for K = 2 · rank L ≡ 2 (mod 4) (fourth part, 2026-12-31)

This section and section 16 were added later the same day. The researcher's request of
2026-12-31 to continue all open cases was taken up for the case K = 2 · rank L by trying to
prove the four parts of observation (13.4) one at a time. The outcome is mixed.

- The two parts over τ-invariant index sets vanish when the number m of moved pairs is odd
  (m ≥ 3), and whenever the pair matrix Q of section 2 has rank less than (m − 1)/2
  (Theorem 15.4, proved; it holds for every K). For even m and rank Q = m/2 they are not
  proved.
- The two other parts are not proved in this form. The reason is recorded below.
- While testing, the set X of section 0 turned out to behave better than Θ. For K = 2ρ with ρ
  odd and ρ ≥ 5, |X| ≡ 0 (mod 4) is proved for every pair u ≠ v, without any automorphism
  (Theorem 15.8). With Theorem 6 this proves F\* for K = 2 · rank L, K ≡ 2 (mod 4), when τ
  moves 6 or at least 10 vertices (Corollary 15.9).
- For even ρ, which is the case of the hypercube quotient graphs, the same argument leaves a
  remainder. It is stated exactly (Proposition 15.10); it vanished in all samples with
  ρ ≥ 6 (observation (15.11)) and is not proved.

Notation is that of sections 11 to 13. Throughout, G is a simple graph on V with an
automorphism τ of order 2, u ≠ v are fixed vertices, a is a moved vertex, b = τa,
W₀ = V ∖ {u, v, a, b}, and I′ = W₀ ∖ I for I ⊆ W₀. F is the set of fixed vertices,
F₀ = F ∖ {u, v}, R is a set of representatives of the m moved pairs with a ∈ R, and
R₀ = R ∖ {a}. For index sets S, T of equal size, M[S; T] is the submatrix with rows S and
columns T, and S + x stands for S ∪ {x}. Determinants are over F₂ unless stated otherwise,
so the order of rows and columns does not matter.

### The split of Θ by τ

**(T3) (three-term relation; proved).** Let M be a symmetric matrix over F₂, T a set of
indices and p, q, r, s distinct indices outside T. Then

  det M[T+p+r ; T+q+s] + det M[T+q+r ; T+p+s] = det M[T+r+s ; T+p+q].

*Proof.* Let X be the generic symmetric matrix over ℤ (entries x_ij = x_ji, independent
indeterminates), d = det X[T; T], and μ_ij = det X[T+i ; T+j] for i, j ∉ T; then
μ_ij = μ_ji. By Sylvester's determinant identity,
d · det X[T+i+j ; T+k+l] = ±(μ_ik μ_jl − μ_il μ_jk). Modulo 2, d times the three determinants
of (T3) is μ_pq μ_rs + μ_ps μ_rq, then μ_qp μ_rs + μ_qs μ_rp, then μ_rp μ_sq + μ_rq μ_sp, and
the sum of the three is 2(μ_pq μ_rs + μ_ps μ_qr + μ_qs μ_pr) ≡ 0. Since d is not zero modulo 2
(it is 1 at the identity matrix) and F₂[x] is an integral domain, (T3) holds for the generic
symmetric matrix modulo 2, hence for every M. ∎

**Proposition 15.1 (proved).** Let M be a symmetric matrix over F₂ with M_xy = A_xy for
x ≠ y and M_{τx,τx} = M_xx (for example M = L mod 2, or M = A). For I ⊆ W₀ put

  t(I) = det M[I+a ; I+b] · det M[I′+b+u ; I′+a+v],
  g(I) = det M[I+a ; I+b] · det M[I′+u+v ; I′+a+b],

so that Θ_M(a, b) = Σ_I t(I). Then

 (i) t(I) + t(τI) = g(I);  (ii) g(τI) = g(I);  (iii) g(I) = 0 if τI = I.

Consequently the set 𝒢 = {I ⊆ W₀ : g(I) = 1} is a union of τ-orbits of size 2, and with
Θ^inv = Σ_{τI = I} t(I),

  Θ_M(a, b) = Θ^inv + |𝒢|/2 (mod 2),  and for m ≥ 2:  Ham(u, v) ≡ 2Θ^inv + |𝒢| (mod 4).

Since τ preserves |I|, the first identity also holds for the terms with |I| = k alone, for
every k.

*Proof.* M_{τx,τy} = M_xy for all x, y, so det M[τS; τT] = det M[S; T] for all index sets.
With (τI)′ = τ(I′) and the symmetry of M this gives
det M[τI+a ; τI+b] = det M[I+b ; I+a] = det M[I+a ; I+b] and
det M[τI′+b+u ; τI′+a+v] = det M[I′+a+u ; I′+b+v]. Hence
t(I) + t(τI) = det M[I+a ; I+b] · (det M[I′+b+u ; I′+a+v] + det M[I′+a+u ; I′+b+v]), and the
bracket is det M[I′+u+v ; I′+a+b] by (T3) with T = I′ and (p, q, r, s) = (b, a, u, v). This
is (i). (ii) follows in the same way, since det M[τI′+u+v ; τI′+a+b] = det M[I′+u+v ; I′+b+a].
(iii) Let τI = I. Then I′ is τ-invariant; let P′ be the set of the representatives of its
p′ pairs. The columns of N = M[I′+u+v ; I′+a+b] contain the p′ + 1 pairs {s, τs} with
s ∈ P′ + a. For each of them the sum of the two columns vanishes in every fixed row z
(M_{z,τs} = M_{τz,s} = M_zs) and has equal entries in the rows r and τr for r ∈ P′
(M_{τr,s} + M_{τr,τs} = M_{r,τs} + M_rs). So these p′ + 1 vectors lie in the span of the p′
vectors e_r + e_τr (r ∈ P′), they are linearly dependent, and so are the columns of N. The
consequences follow by collecting the terms of Θ_M in τ-orbits, and from Theorem H. ∎

So F\* asks for Θ^inv + |𝒢|/2 = 0. The two summands are treated separately below.

### The τ-invariant index sets: factorisation through the pair matrix

Let M be as in Proposition 15.1 and let Q be the m × m matrix over F₂ with
Q_rs = M_rs + M_{r,τs} for r, s ∈ R. It is symmetric (M_{s,τr} = M_{τs,r} = M_{r,τs}), it does
not depend on the choice of the representatives, and for M = L it is the pair matrix of
section 2. As there, M(e_s + e_τs) = Σ_r Q_rs (e_r + e_τr), so M² = 0 implies Q² = 0.

For P ⊆ R₀ and x ∈ R put κ(P; x) = det Q[(P + a) − x ; P] if x ∈ P + a, and κ(P; x) = 0
otherwise (κ(∅; a) = 1). For y ∈ R write y° = y if y ≠ a, and a° = b.

**Lemma 15.2 (factorisation; proved).** Let I = I_F ∪ P ∪ τP be a τ-invariant subset of W₀,
with I_F ⊆ F₀ and P ⊆ R₀, and let I′_F = F₀ ∖ I_F, P′ = R₀ ∖ P, so that
I′ = I′_F ∪ P′ ∪ τP′. Then

  det M[I+a ; I+b] = Σ_{x, y ∈ R} κ(P; x) κ(P; y) · det M[I_F+x ; I_F+y°],
  det M[I′+b+u ; I′+a+v] = Σ_{x′, y′ ∈ R} κ(P′; x′) κ(P′; y′) · det M[I′_F+u+x′° ; I′_F+v+y′].

Consequently

  Θ^inv = Σ_{x, y, x′, y′ ∈ R} Φ(x, y, x′, y′) · Ξ(x, y, x′, y′),
  Φ(x, y, x′, y′) = Σ_{P ⊆ R₀} κ(P; x) κ(P; y) κ(P′; x′) κ(P′; y′),
  Ξ(x, y, x′, y′) = Σ_{I_F ⊆ F₀} det M[I_F+x ; I_F+y°] · det M[I′_F+u+x′° ; I′_F+v+y′].

Φ depends only on Q (and on the choice of a); Ξ does not involve Q.

*Proof.* In N₁ = M[I+a ; I+b] add row r to row τr for every r ∈ P, and then column s to
column τs for every s ∈ P. Using M_{τx,τy} = M_xy: the new row τr vanishes in the columns
I_F, has the entry Q_rs in the columns s and τs (s ∈ P), and Q_ra in column b. After the
column operations the new column τs vanishes in the rows I_F and in the rows τP, has the
entry Q_rs in row r ∈ P and Q_as in row a. The other entries are those of M. So the rows τP
are supported in the columns P + b, where they form the matrix Q[P ; P+a] (column b in the
place of a), and the columns τP are supported in the rows P + a, where they form
Q[P+a ; P]. Expand the determinant along the rows τP (generalised Laplace expansion): a
nonzero term takes the columns (P + b) − y° for some y ∈ P + a, with minor
det Q[P ; (P+a) − y] = κ(P; y), and leaves the rows I_F ∪ P + a and the columns
I_F + y° ∪ τP. Expand this complementary minor along its columns τP: a nonzero term takes
the rows (P + a) − x for some x ∈ P + a, with minor κ(P; x), and leaves
det M[I_F+x ; I_F+y°]. This is the first formula. For N₂ = M[I′+b+u ; I′+a+v] the same
operations with P′ in place of P give rows τP′ supported in the columns P′ + a with matrix
Q[P′ ; P′+a], and columns τP′ supported in the rows P′ + b with matrix Q[P′+a ; P′] (row b
in the place of a); the two expansions give the second formula. The formula for Θ^inv
follows by summing over I_F and P, since κ(P; x) = 0 for x ∉ P + a. ∎

**Lemma 15.3 (proved).** Let Q be a symmetric m × m matrix over F₂ with rows and columns
indexed by a set R ∋ a, let Φ be defined as above, and let Φ_k be the part of the sum with
|P| = k.

 (a) If 2 · rank Q < m − 1, every term of Φ vanishes.
 (b) If Q² = 0 and m is odd, m ≥ 3, then Φ_k(x, y, x′, y′) = 0 for all k and all
   x, y, x′, y′ ∈ R.

*Proof.* (a) κ(P; x) is a minor of Q of size |P| and κ(P′; x′) one of size
|P′| = m − 1 − |P|; one of the two sizes exceeds rank Q.

(b) Since Q² = 0 and Q is symmetric, the row space E of Q is self-orthogonal, so
k₀ = rank Q ≤ (m − 1)/2. If k₀ < (m − 1)/2 use (a). Let k₀ = (m − 1)/2. Then a nonzero term
has |P| = |P′| = k₀, so it suffices to show Φ = 0. As in section 3, Q = NᵀSN with N a k₀ × m
matrix whose rows are a basis of E and S symmetric and invertible, so for k₀-subsets A, B of
R, det Q[A; B] = [A]_E [B]_E, where [A]_E = 1 exactly when A is an information set of E.

All words of E have even weight, so 1 ∈ E^⊥, and 1 ∉ E because m is odd. On Ω = R ∪ {ω},
with a new coordinate ω, let E⁺ = {(c, 0) : c ∈ E} ∪ {(1 + c, 1) : c ∈ E}. As for the code D⁺
of section 12, E⁺ is self-dual of length 2s with s = k₀ + 1, and (F1) to (F3) hold for it.
Write [T] for the bracket of E⁺ and, for a set T of s − 1 coordinates, c_T for the word of
E⁺ with c_T(z) = [T + z] for z ∉ T and c_T = 0 on T; it is the nonzero word vanishing on T
if T is independent, and 0 otherwise. For a k₀-subset A of R, [A]_E = [A + ω], because the
words of E⁺ vanishing at ω are the words (c, 0).

Let P ⊆ R₀ with |P| = k₀ and P′ = R₀ ∖ P; then Ω = P ∪ P′ ∪ {a, ω}. For x ∈ P + a, by (F1),
κ(P; x) = [(P + a) − x]_E [P]_E = [((P + a) − x) + ω] [P + ω] = [P′ + x] [P + ω]
= c_{P′}(x) c_P(ω), and both sides vanish for x ∈ P′. In the same way
κ(P′; x′) = c_P(x′) c_{P′}(ω), and c_{P′}(ω) = [P′ + ω] = [P + a] = c_P(a). So

  Φ(x, y, x′, y′) = Σ_P c_P(a) c_P(ω) · c_{P′}(x) c_{P′}(y) c_P(x′) c_P(y′).

In a nonzero term c = c_P and c′ = c_{P′} are words of E⁺ with c(a) = c(ω) = 1 and
c′(a) = c′(ω) = 1 (c′(a) = [P′ + a] = [P + ω]), and the term depends only on (c, c′). So it
suffices to show that for every such pair of words the number n(c, c′) of sets P with
c_P = c and c_{P′} = c′ is even. Let X = supp c ∖ {a, ω} and X′ = supp c′ ∖ {a, ω}. Since c
vanishes on P and c′ on P′, n(c, c′) = 0 unless X ∩ X′ = ∅; then P = X′ ∪ Y and
P′ = X ∪ (Z ∖ Y) with Z = R₀ ∖ (X ∪ X′) and Y ⊆ Z, and n(c, c′) is the number of Y ⊆ Z such
that (X′ + a) ∪ Y and (X + a) ∪ (Z ∖ Y) are information sets of E⁺.

If Z = ∅, then P = X′, and 1 + c ∈ E⁺ has support X′ = P, which is not empty because
|P| = k₀ ≥ 1 (here m ≥ 3 is used). A nonzero word is supported inside P + a, so P + a is not
an information set and n(c, c′) = 0.

If Z ≠ ∅, we may assume that X′ + a and X + a are independent (otherwise n(c, c′) = 0). Let
U and U′ be the subcodes of the words of E⁺ vanishing on X′ + a and on X + a, and let M_U and
M_U′ be matrices whose rows are bases of U and U′ restricted to the coordinates Z. By (F2),
(X′ + a) ∪ Y is an information set exactly when |Y| = dim U and the minor of M_U on the
columns Y is 1, and similarly for U′ and Z ∖ Y. Since dim U + dim U′ = 2s − 2 − |X| − |X′|
= |Z|, the generalised Laplace expansion gives n(c, c′) ≡ det [M_U ; M_U′] (mod 2), the
determinant of the two matrices stacked. Now 1 + c′ ∈ U and 1 + c ∈ U′, and both restrict to
the all-ones vector on Z, which is not zero. So the row spaces of M_U and M_U′ have a
nonzero vector in common, the rows of the stacked matrix are dependent, and n(c, c′) is
even. ∎

**Theorem 15.4 (proved).** Let M be as in Proposition 15.1. Suppose that 2 · rank Q < m − 1,
or that M² = 0 and m is odd, m ≥ 3. Then the τ-invariant index sets contribute nothing:
Σ_{τI = I, |I| = k} t(I) = 0 for every k, and in particular Θ^inv = 0. Hence
Θ_M(a, τa) = |𝒢|/2 (mod 2), and Ham(u, v) ≡ |𝒢| (mod 4) (for m ≥ 2).

For M = L this applies to every graph with L² ≡ 0 (mod 2) and an involution with an odd
number m ≥ 3 of moved pairs, whatever K and rank L are.

*Proof.* By Lemma 15.2 the terms with |I_F| = j and |P| = k sum to Σ Φ_k · Ξ_j, where Ξ_j is
the part of Ξ with |I_F| = j, and |I| = j + 2k. By Lemma 15.3 every Φ_k vanishes (Q² = 0 in
the second case). The rest is Proposition 15.1. ∎

### The four parts for K = 2ρ

From here on L² ≡ 0 (mod 2), K = 2ρ, ρ = rank L, C is the row space of L (a self-dual code)
and σ the form of section 13. Number the parts of observation (13.4) as follows: part 1 is
the second sum of (13.2) over the τ-invariant closed sets I (|I| = ρ − 2), part 2 the first
sum over the τ-invariant closed sets J (|J| = ρ − 3), part 3 the second sum over the other
closed sets I, part 4 the first sum over the other closed sets J.

**Corollary 15.5 (proved).**

 (a) Part 1 equals Σ t(I) over all τ-invariant I with |I| = ρ − 2, and part 2 equals Σ t(I)
   over all τ-invariant I with |I| = ρ − 1 (closed or not; J = I′). Part 3 equals |𝒢₂|/2
   and part 4 equals |𝒢₁|/2 modulo 2, where 𝒢₂ and 𝒢₁ are the sets of the I ∈ 𝒢 with
   |I| = ρ − 2 and with |I| = ρ − 1. Explicitly,
   𝒢₂ = {I ⊆ W₀ : |I| = ρ − 2, [I a b][I u v] σ(c_{Ia}, c_{Ib}) = 1}, and I ↦ J = I′ maps 𝒢₁
   onto {J ⊆ W₀ : |J| = ρ − 3, [J a u v][J b u v] σ(c_{Jab}, c_{Juv}) = 1}.
 (b) Parts 1 and 2 vanish if m is odd and m ≥ 3, or if 2 · rank Q < m − 1.
 (c) If ρ is odd, parts 1 and 3 vanish for every m, and |𝒢₂| ≡ 0 (mod 4).

*Proof.* By the proof of (13.1), only |I| = ρ − 2 and |I| = ρ − 1 contribute to Θ_L; the
second sum of (13.1) is Σ_{|I| = ρ−2} t(I) and the first is Σ_{|I| = ρ−1} t(I).
(a) As in the proof of (13.2), the term of an index set T (T = I or T = J) depends only on
the subcode R(T), and for a nonzero term the zero set of R(T) lies in W₀. Call the set of
the independent sets T′ with |T′| = |T| and R(T′) = R(T) the *group* of T. τ permutes the
groups, because C is τ-invariant. The group of a τ-invariant T is mapped to itself, so the
number of its τ-invariant members has the parity of its size, and by Remark 15.6 below the
size is odd only if T is closed (the group is then {T}). So the τ-invariant sets that are
not closed contribute 0, which proves the statement on parts 1 and 2. By (13.2), part 1 +
part 3 = Σ_{|I| = ρ−2} t(I), so part 3 = Σ t(I) over the I with |I| = ρ − 2 and τI ≠ I,
which is |𝒢₂|/2 by Proposition 15.1; likewise for part 4. The explicit forms follow from
(13.1), from det L[S; T] = [S][T] for sets of ρ elements, and from (F1):
for |I| = ρ − 2, g(I) = σ(c_{Ia}, c_{Ib}) · [I′ u v][I′ a b] = σ(c_{Ia}, c_{Ib}) [I a b][I u v];
for |I| = ρ − 1 and J = I′, g(I) = [I a][I b] · σ(c_{Juv}, c_{Jab})
= [J b u v][J a u v] σ(c_{Juv}, c_{Jab}).
(b) is Theorem 15.4 for M = L. (c) For odd ρ there is no closed set of ρ − 2 elements
((13.2)), so parts 1 and 3 are empty sums, and |𝒢₂|/2 ≡ part 3 = 0. ∎

**Remark 15.6 (groups of index sets; proved).** Let C be a self-dual code of length 2ρ on V,
T an independent set, R(T) the subcode of the words vanishing on T, Z the zero set of R(T)
(the set of the coordinates whose column lies in the span of the columns of T), and
t = |Z| − |T| (a number; not the term t(I) above). The independent sets T′ with |T′| = |T|
and R(T′) = R(T) are the independent |T|-subsets of Z, and T′ ↦ Z ∖ T′ maps them onto the
information sets of the code C_Z of the words of C supported in Z, which is self-orthogonal
of dimension t. So their number is 1 if t = 0 (T is closed), wt(c₀) if t = 1 and
C_Z = {0, c₀}, and ≡ 0 (mod 4) if t ≥ 2. If |T| = ρ − 2, then |Z| is even and t ≡ ρ (mod 2).

Consequently, for a family 𝒯 of independent sets of one size such that membership of T
depends only on R(T) (as for 𝒢₂, for the image of 𝒢₁, and for the sets X(β) below):
|𝒯| ≡ #{closed T ∈ 𝒯} + Σ wt(c₀) (mod 4), the sum over the groups in 𝒯 with t = 1. For sets
of ρ − 2 elements this is #{closed T ∈ 𝒯} if ρ is even, and for odd ρ there are no closed
sets and every group has even size. If 𝒯 is τ-invariant, then
|𝒯| ≡ #{closed T ∈ 𝒯} + 2 · #{τ-invariant groups in 𝒯 with t = 1 and wt(c₀) ≡ 2 (mod 4)}
(mod 4).

*Proof.* If R(T′) = R(T) then T′ ⊆ Z. Conversely the words vanishing on Z are those of R(T),
so an independent T′ ⊆ Z with |T′| = |T| has R(T′) ⊇ R(T) of the same dimension ρ − |T|.
The restriction of C to Z has kernel R(T), hence dimension |T|, and its dual inside F₂^Z is
C_Z, because C is self-dual; so dim C_Z = t, and T′ is a basis of the columns Z exactly
when Z ∖ T′ is an information set of C_Z. The number of information sets of a
self-orthogonal code of dimension t ≥ 2 is ≡ 0 (mod 4) by the Cauchy–Binet argument of
Lemma 3a, which uses only BBᵀ = 0. If |T| = ρ − 2, every coordinate of the support of R(T)
lies in exactly two of the three nonzero words, and the intersection of two words is even
by (F3); so the support has even size, and so has Z. In the τ-invariant case, groups that
are not τ-invariant come in pairs of equal size, which contribute 2 (two closed sets) if
t = 0 and a multiple of 4 otherwise. ∎

**What follows for the four parts.** With Corollary 15.9 below (F\* for odd ρ ≥ 5 and m = 3
or m ≥ 5, hence Θ_L(a, τa) = 0 there by Theorem H):

| ρ | m, Q | part 1 | part 2 | part 3 | part 4 |
|---|---|---|---|---|---|
| odd, ≥ 5 | m odd ≥ 3, or m ≥ 6 even with rank Q < m/2 | 0 | 0 | 0 | 0 |
| odd, ≥ 5 | m ≥ 6 even, rank Q = m/2 | 0 | equal to part 4 | 0 | equal to part 2 |
| odd | m = 4 | 0 | 0 if rank Q ≤ 1, otherwise open | 0 | open |
| even | m odd ≥ 3, or rank Q < (m − 1)/2 | 0 | 0 | open | open |
| even | m even, rank Q = m/2 | open | open | open | open |

All entries "0" and "equal" are proved; in the first row, part 4 = 0 is obtained from
Θ_L = 0 and not from a direct argument. So observation (13.4) is proved in the cases of
the first row and is open in the others.

**Even m and rank Q = m/2 (not proved).** Then E is a self-dual code of length m. A nonzero
term of Φ has |P| = m/2 − 1 or |P′| = m/2 − 1, and Φ(x, y, x′, y′) = Φ₁(x, y; x′, y′) +
Φ₁(x′, y′; x, y), where Φ₁(x, y; x′, y′) = Σ_B d_B(x) d_B(y) c_B(x′) c_B(y′) is a sum over
the information sets B of E that contain a (B = P + a); here c_B is the word of E equal to
e_a on B, and d_B = Q[B]⁻¹ e_a is the vector supported in B with Q d_B = c_B (*proved*:
κ(P′; ·) = c_B by (F1) for E, and κ(P; ·) is the column a of the adjugate of Q[B]; both
steps are asserted by `pair_phi.py`). For m ≥ 4 the number of B with a given word c_B is
even (Remark 15.6 for E; 1 + c_B is a nonzero word supported in the zero set of c_B). But
d_B is determined by c_B only modulo E, the kernel of Q, and the sum of d_B(x) d_B(y) over
the sets B with the same word need not vanish: Φ ≠ 0 occurs, for 9 of the 12 matrices Q of
rank 2 with m = 4 and for 120 of the 420 of rank 3 with m = 6 (`pair_phi.txt`). So for these
involutions Θ^inv = 0 cannot follow from Q alone; it has to use the factor Ξ, that is, the
way the fixed vertices are attached to the pairs. No argument was found. *Observed:*
Θ^inv = 0 for all 1,953 pairs (u, v) of the samples with L² ≡ 0, rank Q = m/2 and
m = 4, 6, 8 (1,312, 601 and 40 pairs; `inv_split.txt`), although Φ ≠ 0 for 1,120 of them.
For m = 2 and rank Q = 1, Θ^inv = 1 occurs (744 of 4,032 pairs), in agreement with the
failures of F\* for four moved vertices.

**The pair matrices of the hypercube quotient graphs (computed).** `quotient_pair_rank.py`
computes rank Q for every involution of the quotient graphs Γ_odd that fixes a relevant pair
(u ∈ A_odd, v ∈ B_odd), in the enumeration of `quotient_involutions.py`:

| n | K | ρ | involutions | m | rank Q | Theorem 15.4 |
|---|---|---|---|---|---|---|
| 8 | 16 | 8 | 5 | 4 | 2 | does not apply (rank Q = m/2) |
| 8 | 16 | 6 | 1 | 4 | 1 | applies |
| 11 | 64 | 32 | 5 | 16 | 6 | applies |
| 12 | 128 | 64 | 14 | 32 | 16 | does not apply (rank Q = m/2) |
| 13 | 256 | 128 | 47 | 64 | 32 | does not apply (rank Q = m/2) |
| 13 | 256 | 128 | 46 | 96 | 44 | applies |

So parts 1 and 2 vanish for the involutions of n = 11 and for those with 192 moved vertices
of n = 13, and this is not known for n = 12 and for the involutions with 128 moved vertices
of n = 13. For n = 8 (K = 16) the program also computes the quantities of Proposition 15.1
directly: for each of the five involutions with ρ = 8 and all 28 pairs of fixed vertices,
Θ^inv = 0, |𝒢| ≡ 0 (mod 4) and Ham ≡ 0 (mod 4), with Φ ≠ 0. All classes of the table with
K = 2ρ have even ρ (ρ = 8, 32, 64, 128), so parts 3 and 4 are open for every one of them.
The class with ρ = 6 has 2ρ < K − 1 and is covered by Corollary 11 (b).

### The set X without an automorphism

For a self-dual code C of length 2ρ on V, a symmetric bilinear form σ on C (degenerate forms
are allowed) and coordinates u ≠ v, with W = V ∖ {u, v}, put

  X_ρ(σ) = {J ⊆ W : |J| = ρ − 2, [J u v] = 1, σ(c_{Ju}, c_{Jv}) = 1},
  X_{ρ−1}(σ) = {I ⊆ W : |I| = ρ − 1, I independent, c_I(u) = c_I(v) = 1, σ(c_I, c_I) = 1}.

For a graph with L² ≡ 0 and K = 2ρ, with C and σ as in section 13, the set X of section 0
is the disjoint union of the terms with |I| = ρ and with |I| = ρ − 1 (the two minors have
sizes |I| and K − 1 − |I|, both at most ρ), and by (13.1) and (F1) these are X_ρ(σ), under
I ↦ J = W ∖ I, and X_{ρ−1}(σ): for |I| = ρ, det L[I] = [I] = [J u v] and
det L[J+u ; J+v] = σ(c_{Ju}, c_{Jv}); for |I| = ρ − 1, det L[I] = σ(c_I, c_I) and
det L[I′+u ; I′+v] = [I′ u][I′ v] = [I v][I u] = c_I(v) c_I(u). So |X| = |X_ρ(σ)| + |X_{ρ−1}(σ)|.

Two classical facts are used. **(P3)** (three-term Grassmann–Plücker relation over F₂) For a
set J of ρ − 2 coordinates and coordinates u, v, x, y outside J,

  [J u v][J x y] + [J u x][J v y] + [J u y][J v x] = 0.

(If J is dependent all terms vanish. Otherwise the columns of u, v, x, y have images
ū, v̄, x̄, ȳ in the 2-dimensional quotient of the column space by the span of the columns of
J, [J p q] = det(p̄, q̄), and the relation is the identity
det(ū, v̄) det(x̄, ȳ) − det(ū, x̄) det(v̄, ȳ) + det(ū, ȳ) det(v̄, x̄) = 0 for four vectors of a
plane.) The second fact is the generalised Laplace expansion of a determinant along a set of
rows.

**Lemma 15.7 (complementary bases; proved).**

 (a) Let N be a k × 2k integer matrix with columns indexed by E = {1, …, 2k}, and for a
   k-subset J of E let p_J be the minor of N on the columns J. Then, with Even and Odd the
   sets of the even and of the odd indices,
   Σ_J p_J · p_{E∖J} = ± 2^k · p_Even · p_Odd  (sum over all k-subsets J of E).
 (b) For a k × 2k matrix over F₂ with k ≥ 2, the number of k-subsets J of the columns such
   that J and E ∖ J are both information sets of the row space is divisible by 4.
 (c) Let C be a self-dual code of length 2ρ on V, and A, P disjoint subsets of V with
   |A| = |P| = j and ρ − j ≥ 2. Then the number of sets J ⊆ V ∖ (A ∪ P) with |J| = ρ − j and
   [J ∪ A] = [J ∪ P] = 1 is divisible by 4.

*Proof.* (a) Let D be the diagonal matrix with entries (−1)^i, i ∈ E, and let H be the
2k × 2k matrix with the rows of ND above the rows of N. The minor of ND on the columns J is
(−1)^{Σ_{i∈J} i} p_J, and the Laplace expansion of det H along its first k rows has the sign
(−1)^{Σ_{i∈J} i + k(k+1)/2} at J; so det H = (−1)^{k(k+1)/2} Σ_J p_J p_{E∖J}. On the other
hand, adding the lower block to the upper one gives N(D + 1) = 2N_Even above N, where N_Even
is N with the columns of odd index replaced by 0; subtracting half of the upper block from
the lower one leaves N_Odd below. So det H = 2^k det [N_Even ; N_Odd] = ± 2^k p_Even p_Odd,
because in the last matrix the upper rows are supported in the even columns and the lower
rows in the odd ones.
(b) Let N be the 0/1 lift. The map J ↦ E ∖ J has no fixed point and preserves p_J p_{E∖J}, so
the sum of p_J p_{E∖J} over the unordered pairs {J, E ∖ J} is ± 2^{k−1} p_Even p_Odd, which is
even for k ≥ 2. A term is odd exactly when J and E ∖ J are both information sets. So the
number of such unordered pairs is even, and the number of such J is divisible by 4.
(c) If A is dependent the number is 0. Otherwise let N be a matrix whose ρ − j rows are a
basis of the subcode R(A) of the words vanishing on A, restricted to the columns
E = V ∖ (A ∪ P), a set of 2(ρ − j) coordinates. For J ⊆ E with |J| = ρ − j, [J ∪ A] = 1 exactly
when no nonzero word of R(A) vanishes on J, that is, when the minor of N on J is 1 (F2). By
(F1), [J ∪ P] = [(E ∖ J) ∪ A]. So the number is that of (b) for N, with k = ρ − j. ∎

For k = 1 the number in (b) can be 2. The identity (a) was not looked up in the literature;
it may well be classical. (b) is sharp: residues 4 modulo 8 occur (`comp_bases.txt`).

**Four points (proved).** Let ρ ≥ 4 and u, v, x, y distinct. By (c) with j = 2, each of the
three numbers #{J : [J u v][J x y] = 1}, #{J : [J u x][J v y] = 1}, #{J : [J u y][J v x] = 1}
(J ⊆ V ∖ {u, v, x, y}, |J| = ρ − 2) is divisible by 4. By (P3), for every J either none or
exactly two of the three products are 1. If n₁₂, n₁₃, n₂₃ denote the numbers of J for which
the first and second, the first and third, the second and third product are 1, then
n₁₂ + n₁₃ ≡ n₁₂ + n₂₃ ≡ n₁₃ + n₂₃ ≡ 0 (mod 4), hence 2n₁₂ ≡ 0 (mod 4): **each of n₁₂, n₁₃,
n₂₃ is even.** For example n₁₂ = #{J : [J u v][J v y][J y x][J x u] = 1}, the sum over a
4-cycle on the four points.

**Theorem 15.8 (proved).** Let C be a self-dual binary code of length 2ρ with ρ odd and
ρ ≥ 5, σ a symmetric bilinear form on C, and u ≠ v. Then

  |X_ρ(σ)| ≡ 0 (mod 4)  and  |X_{ρ−1}(σ)| ≡ 0 (mod 4).

No automorphism of C or of σ is assumed.

*Proof.* *The set X_{ρ−1}(σ)* (this is the remark of section 6 in the present notation, for
every ρ ≥ 2). Group the independent sets I of ρ − 1 coordinates by the word c = c_I; the
conditions c(u) = c(v) = 1 and σ(c, c) = 1 depend only on c. By Remark 15.6 the group of c
consists of the independent (ρ − 1)-subsets of the zero set of c, and its size is the number
of information sets of the code of the words supported in that zero set, of dimension
t = ρ + 1 − wt(c). This code contains 1 + c ≠ 0, so t ≥ 1; the size is ρ if t = 1, that is
wt(c) = ρ, and ≡ 0 (mod 4) otherwise. The words c that occur are the minimal words. Hence

  |X_{ρ−1}(σ)| ≡ ρ · #{c ∈ C minimal : wt(c) = ρ, c(u) = c(v) = 1, σ(c, c) = 1}  (mod 4),

and for odd ρ there is no word of weight ρ.

*The set X_ρ(σ).* For any bilinear form β on C let
X(β) = {J ⊆ W : |J| = ρ − 2, [J u v] = 1, β(c_{Ju}, c_{Jv}) = 1}, so that X_ρ(σ) = X(σ). Since
β ↦ β(c_{Ju}, c_{Jv}) is additive, X(β + β′) is the symmetric difference of X(β) and X(β′), and

  |X(β + β′)| = |X(β)| + |X(β′)| − 2 |X(β) ∩ X(β′)|.

Step 0. If e_u + e_v ∈ C, then [J u v] = 0 for all J and X(β) = ∅. Otherwise no nonzero word
of C is supported in {u, v}, so the columns of W have rank ρ; fix an information set Y ⊆ W.

Step 1. The evaluations c ↦ c(x), x ∈ Y, are a basis of the dual space of C. So every
symmetric bilinear form on C is a sum of forms σ_x (x ∈ Y) and σ_xy (x ≠ y in Y), where

  σ_x(c, c′) = c(x) c′(x),  σ_xy(c, c′) = c(x) c′(y) + c(y) c′(x).

Step 2 (additivity for odd ρ). Let [J u v] = 1. Then J is independent, R(J) has dimension 2,
no nonzero word of R(J) vanishes at both u and v, and c_{Ju}, c_{Jv} are the nonzero words of
R(J) vanishing at u and at v. So membership of J in X(β) depends only on R(J), and the zero
set of R(J) lies in W. By Remark 15.6, X(β) is a union of groups, and for odd ρ every group
has even size. The intersection of two unions of groups is a union of groups. Hence
|X(β) ∩ X(β′)| is even and |X(β + β′)| ≡ |X(β)| + |X(β′)| (mod 4); by induction, for odd ρ,
|X(β₁ + … + β_n)| ≡ |X(β₁)| + … + |X(β_n)| (mod 4).

Step 3 (the forms σ_x, every ρ ≥ 2). Let x ∈ W. Since c_{Ju}(x) = [J u x] for x ∉ J and
c_{Ju} vanishes on J, X(σ_x) = {J ⊆ V ∖ {u, v, x} : |J| = ρ − 2, [J u v][J u x][J v x] = 1}.
For a set J of ρ − 2 elements of V ∖ {u, v, x} let J′ be its complement in V ∖ {u, v, x}, a
set of ρ − 1 coordinates. By (F1), [J u v] = [J′ x], [J u x] = [J′ v], [J v x] = [J′ u]. So
|X(σ_x)| is the number of independent sets J′ of ρ − 1 coordinates with
c_{J′}(u) = c_{J′}(v) = c_{J′}(x) = 1, and grouping by the word c_{J′} as for X_{ρ−1},

  |X(σ_x)| ≡ ρ · N₃(x)  (mod 4),

where N₃(x) is the number of minimal words of C of weight ρ through u, v and x. For odd ρ
this is 0.

Step 4 (the forms σ_xy, ρ ≥ 4). Let x ≠ y in W. If J contains x or y, then
σ_xy(c_{Ju}, c_{Jv}) = 0. Otherwise σ_xy(c_{Ju}, c_{Jv}) = [J u x][J v y] + [J u y][J v x]
= [J u v][J x y] by (P3). So

  X(σ_xy) = {J ⊆ V ∖ {u, v, x, y} : |J| = ρ − 2, [J u v][J x y] = 1},

and |X(σ_xy)| ≡ 0 (mod 4) by Lemma 15.7 (c) with A = {u, v}, P = {x, y}, since ρ − 2 ≥ 2.

Step 5. For odd ρ ≥ 5, by Steps 1 to 4, |X(σ)| is modulo 4 a sum of numbers |X(σ_x)| and
|X(σ_xy)|, which are all ≡ 0 (mod 4). ∎

The hypothesis ρ ≥ 5 is used in Step 4 only (k = ρ − 2 ≥ 2 in Lemma 15.7). The statement is
false for ρ = 3: |X_ρ| ≡ 2 (mod 4) occurs (268 of 600 sampled pairs, `x_nosym.txt`).

**Corollary 15.9 (a new case of F\*; proved, given Theorem 6).** Let G be a simple graph
with L² ≡ 0 (mod 2) and K = 2 · rank L, K ≡ 2 (mod 4), K ≥ 10. Then |X| ≡ 0 (mod 4) for every
pair of vertices u ≠ v. If moreover τ is an automorphism of order 2 that fixes u and v and
has m = 3 or m ≥ 5 moved pairs (6, or at least 10, moved vertices), then 4 | Ham(u, v).

*Proof.* ρ = K/2 is odd and at least 5, and |X| = |X_ρ(σ)| + |X_{ρ−1}(σ)| ≡ 0 (mod 4) by
Theorem 15.8. By Theorem 6, Ham(u, v) ≡ |X| (mod 4) for m = 3 or m ≥ 5. ∎

Remarks. (1) The corollary rests on Theorem 6, that is, on sections 1 to 5, and like them it
is an unchecked draft. (2) Without an automorphism Ham(u, v) need not be divisible by 4 even
though |X| is: for K = 10, |X| ≡ 0 (mod 4) for all 1,800 pairs of 40 random graphs with
L² ≡ 0, and Ham ≡ 2 (mod 4) for 56 of them (`nosym_10.txt`; 14 of the 40 graphs have rank 5,
for the others X is empty by Corollary 7). (3) For m = 4 (8 moved vertices)
Theorem 6 leaves the term 2 Σ_{I_F} δ Σ_P c′(P), so F\* stays open there; the smallest such
case not covered by the exhaustive search is K = 14. (4) For K = 6 there is nothing to prove:
with two fixed vertices m ≤ 2. (5) By Theorem H the corollary gives Θ_L(a, τa) = 0, which is
how the table above was filled in for odd ρ.

**Proposition 15.10 (even ρ: the remainder; proved).** Let C be self-dual of length 2ρ,
ρ ≥ 4, u ≠ v with e_u + e_v ∉ C, Y ⊆ W an information set, and σ = g₁ + … + g_n a sum of n
distinct forms among the σ_x (x ∈ Y) and σ_xy (x ≠ y in Y). For i < j let ν_ij be the number
of closed sets J in X(g_i) ∩ X(g_j), and let S be the sum of N₃(x) over the x for which σ_x
occurs among the g_i.

 (a) If ρ is even, |X_ρ(σ)| ≡ ρ · S − 2 Σ_{i<j} ν_ij (mod 4).
 (b) If ρ is even, |X_{ρ−1}(σ)| ≡ ρ · S (mod 4). Hence
   |X_ρ(σ)| + |X_{ρ−1}(σ)| ≡ 2 Σ_{i<j} ν_ij (mod 4).
 (c) For x ≠ y in W (and every ρ ≥ 4),
   |X(σ_x) ∩ X(σ_y)| ≡ #{J ⊆ V ∖ {u, v, x, y} : |J| = ρ − 2, [J x u][J u v][J v y] = 1} (mod 2).

(If e_u + e_v ∈ C, the case excluded here, then X_ρ(σ) = ∅, and C is the sum of {0, e_u + e_v}
and a code on V ∖ {u, v}, so the only minimal word through u and v is e_u + e_v. By the count
in the proof of Theorem 15.8, |X_{ρ−1}(σ)| ≡ 0 (mod 4) for ρ ≥ 3. So |X| ≡ 0 (mod 4) for such
pairs, for every ρ ≥ 3.)

*Proof.* (a) X_ρ(σ) is the symmetric difference of the sets X(g_i). For a set J let s_J be
the number of i with J ∈ X(g_i). Then |X_ρ(σ)| = #{J : s_J odd}
≡ Σ_J s_J − 2 · #{J : s_J ≡ 2, 3 (mod 4)} (mod 4), Σ_J s_J = Σ_i |X(g_i)|, and
#{J : s_J ≡ 2, 3 (mod 4)} ≡ Σ_J s_J(s_J − 1)/2 = Σ_{i<j} |X(g_i) ∩ X(g_j)| (mod 2). By Steps 3
and 4, Σ_i |X(g_i)| ≡ ρ S (mod 4). Each intersection is a union of groups, and for even ρ a
group is a single closed set or has a size divisible by 4 (Remark 15.6: t is even); so
|X(g_i) ∩ X(g_j)| ≡ ν_ij (mod 4).
(b) By the count for X_{ρ−1} in the proof of Theorem 15.8, |X_{ρ−1}(σ)| is ≡ ρ times the
number of minimal words c of weight ρ through u and v with σ(c, c) = 1. Here
σ(c, c) = Σ c(x) over the x for which σ_x occurs (σ_xy(c, c) = 0), so that number has the
parity of S, and ρ is even.
(c) By Step 3, X(σ_x) ∩ X(σ_y) is the set of the J ⊆ V ∖ {u, v, x, y} with
[J u v][J u x][J v x][J u y][J v y] = 1. It is contained in the set 𝒫 of the J with
[J x u][J u v][J v y] = 1. For J ∈ 𝒫, (P3) gives [J x y] = 1 + [J u y][J v x]; so the J ∈ 𝒫
outside the intersection are those with [J x y] = 1, that is, the J with
[J x u][J u v][J v y][J y x] = 1. Their number is even by the statement on four points. ∎

For even ρ ≥ 4, Remark 15.6 turns Steps 3 and 4 into statements on the closed sets J of
ρ − 2 elements, that is, on the extremal subcodes R(J) of dimension 2 (section 12), whose
support is divided into three blocks; for p, q outside J, [J p q] = 1 means that p and q
lie in different blocks. *Proved:* the number of extremal subcodes in which u and v lie in
different blocks and x and y lie in different blocks is divisible by 4, and the number of
those with u, v, x in three different blocks is ≡ ρ N₃(x) (mod 4), so it is divisible by 4
if ρ ≡ 0 (mod 4). These are statements of the kind of observation (12.7).

**Observation (15.11) (computation only).** For even ρ = 6, 8, 10, all sampled codes and
pairs (u, v), and the information set Y chosen by the program: every intersection
X(g_i) ∩ X(g_j) of two of the generating forms had even size (65,160 intersections: 37,170 for ρ = 6, 22,050 for ρ = 8,
5,940 for ρ = 10), and N₃(x) was even (2,332 values) (`x_forms.txt`). Accordingly
|X_ρ(σ)| ≡ |X_{ρ−1}(σ)| ≡ 0 (mod 4) in every sample with even ρ from 6 to 12, without any
automorphism: 5,483 samples (a code, a symmetric form and a pair u ≠ v) in `x_nosym.txt`,
for random self-dual codes, with and without words of weight 2, and for the codes d₁₂,
i₂ ⊕ i₂ ⊕ e₈, d₁₆, e₈ ⊕ e₈, i₂ ⊕ e₇e₇, d₂₀, e₈ ⊕ d₁₂, d₂₄, e₈ ⊕ e₈ ⊕ e₈, d₁₂ ⊕ d₁₂ and the
extended Golay code, with nondegenerate and with arbitrary symmetric forms (for ρ ≤ 8 and
the named codes, all pairs u < v). For ρ = 4 the statement fails: odd intersections occur for
pairs of forms (σ_x, σ_y), (σ_xy, σ_zw) and (σ_xy, σ_xz), never for pairs (σ_x, σ_yz) or
(σ_x, σ_xy) (1,560 odd among 16,110), N₃ is odd in 720 of 2,148 cases, and |X_ρ| ≡ 2 (mod 4)
occurs (`x_forms.txt`, `x_nosym.txt`).

If the evenness of all ν_ij were proved for even ρ ≥ 6, Proposition 15.10 (b) would give
|X| ≡ 0 (mod 4) for K = 2ρ ≡ 0 (mod 4), K ≥ 12, and Theorem 6 would give F\* there for m = 3
and m ≥ 5. This would include the involutions of the hypercube quotient graphs for n = 11,
12 and 13 (m = 16, 32, 64, 96), but not n = 8, where m = 4. **It is not proved.**

(Added on 2027-01-01: it is proved, as a draft that no person has checked, in the attempt
record [`2027-01-01-conjecture-f-star-triple-form.md`](2027-01-01-conjecture-f-star-triple-form.md): for even
ρ ≥ 6 every intersection X(g_i) ∩ X(g_j) is even and N₃(x) is even (Theorem 1 there), hence
|X_ρ(σ)| ≡ |X_{ρ−1}(σ)| ≡ 0 (mod 4) (Corollary 2 there). For ρ = 6 the statement is also
verified by a complete enumeration of the self-dual codes of length 12.)

### What resists, and why

*Even ρ.* The proof of Theorem 15.8 controls |X(β)| modulo 4 for the generating forms,
because there the count is a sum over J of a product of two brackets with complementary
index sets, [J ∪ A][J ∪ P] = [J ∪ A][(E ∖ J) ∪ A], and such a sum is a determinant over ℤ
(Lemma 15.7). The interaction of two generating forms is the parity of a sum over J of a
product of three to five brackets:

- for (σ_x, σ_y): [J x u][J u v][J v y], by Proposition 15.10 (c);
- for (σ_xy, σ_zw) and (σ_xy, σ_xz): [J u v][J x y][J z w] and [J u v][J x y][J x z];
- for (σ_x, σ_yz) and (σ_x, σ_xy): [J u v][J u x][J v x][J y z] and [J u v][J u x][J v x][J x y].

For odd ρ these parities vanish for a trivial reason (no closed sets). For even ρ they are
statements of the same kind as observation (12.6), whose sum is [I a w][I b w][I a v][I b u]:
true in all samples from some ρ on, false for ρ = 4, and without a known determinantal
form. The following routes were considered for them without success. Apart from the first,
nothing was computed for them and no program was kept, so they are recorded only as routes
tried.

- A refinement of Lemma 15.7 modulo 8: the number of complementary pairs of bases is not
  divisible by 8 in general (`comp_bases.txt`).
- Passing from C to C ⊕ i₂ (i₂ = {00, 11}), which changes the parity of ρ: for u, v in V the
  set X_{ρ+1} of the sum is two copies of X_ρ(σ), so Theorem 15.8 for the sum gives only
  that |X_ρ(σ)| is even.
- A fixed-point-free involution on the closed sets of an intersection: none was found.
- Degree counts of Ax–Katz type for the brackets as polynomials in the indicator of J: no
  bound of the required strength was obtained.
- Linear relations between the numbers of extremal subcodes of the different types on five
  or six points: not completed.

*Parts 3 and 4.* They are |𝒢₂|/2 and |𝒢₁|/2 modulo 2, and for even ρ the parities of the
numbers of τ-orbits of closed sets in 𝒢₂ and in the image of 𝒢₁ (Remark 15.6). Unlike |X|,
the numbers |𝒢₂| and |𝒢₁| are not divisible by 4 without the automorphism: for random
self-dual codes with random nondegenerate forms and random a, b, u, v, the residue 2 occurs
for every ρ from 4 to 8 (`g_nosym.txt`; for example |𝒢₂| + |𝒢₁| ≡ 2 for 91 of 800 quadruples
with ρ = 5 and for 34 of 192 with ρ = 8). With an involution and m = 2, |𝒢₁| ≡ 2 occurs as
well (28 of 600 pairs for K = 10; `closed_count.txt`), so the hypothesis m ≥ 3 has to enter.
But 𝒢 contains no τ-invariant set (Proposition 15.1 (iii)), and the pair matrix, through
which m entered in sections 3 and 15, acts only on τ-invariant index sets. No way was found
to use m ≥ 3 for the orbits of the other sets. For odd ρ the set X avoids this difficulty,
because |X| ≡ 0 (mod 4) needs no automorphism at all (Theorem 15.8), and the involution is
used only in Theorem 6.

### Checks (not part of the proofs)

All programs are in
[`../experiments/2026-12-31-f-star-mod4/`](../experiments/2026-12-31-f-star-mod4/); every
recorded run ends with "all assertions passed".

- `inv_split.py` asserts Proposition 15.1 (i) to (iii), Ham ≡ 2Θ^inv + |𝒢| (mod 4), both
  formulas of Lemma 15.2 for every τ-invariant I, Q² = 0, and for odd m ≥ 3 that Φ = 0 and
  Θ^inv = 0. Recorded in `inv_split.txt`: 83,931 pairs (u, v) on graphs with L² ≡ 0 (all
  graphs of the lists (K, f) = (7, 3), (8, 2), (8, 4), (9, 3), every 20th to 400th graph of
  the lists (10, 2), (10, 4), (11, 3), (11, 5), and random graphs with K = 12 to 18; m = 2
  to 8) and 2,800 pairs on random τ-invariant graphs with a random diagonal and no condition
  on the Laplacian. With L² ≡ 0 and m ≥ 3, Θ^inv = 0, |𝒢| ≡ 0 and Ham ≡ 0 (mod 4) for all
  61,707 pairs; with m = 2 all four combinations of Θ^inv and |𝒢| mod 4 occur. Without the
  condition on L they occur for m = 2, 3 and 4.
- `pair_phi.py` asserts Lemma 15.3 and the two steps of its proof, and the formula for even
  m: all symmetric Q with Q² = 0 for m ≤ 6, random ones for m = 7 to 11 (`pair_phi.txt`).
  Φ ≠ 0 occurs for even m only.
- `closed_count.py` asserts Remark 15.6 and Corollary 15.5 for random τ-invariant self-dual
  codes with τ-invariant forms (`closed_count.txt`): all four parts vanished for all 976
  pairs with m ≥ 3 (K = 10 to 18, m = 3 to 6); for m = 2 single parts are nonzero for 6 of
  240 pairs with K = 8 and 28 of 600 with K = 10, and for none of 168 with K = 12.
- `quotient_pair_rank.py` gives the table of pair-matrix ranks (`quotient_pair_rank.txt`).
  For it `quotient_involutions.py` was reorganised so that its enumeration can be imported;
  its outputs for n = 7 to 11 were reproduced unchanged.
- `comp_bases.py` checks Lemma 15.7 (a) with exact integer determinants and (b): all binary
  matrices of size 1 × 2, 2 × 4 and 3 × 6 (262,144), and random matrices up to 7 × 14, also
  with integer entries for (a) (`comp_bases.txt`).
- `x_forms.py` asserts every step of the proofs of Theorem 15.8 and Proposition 15.10 on
  random self-dual codes with random symmetric forms, ρ = 3 to 10 (`x_forms.txt`): the rank
  of W, the description of X(σ_x) and X(σ_xy), |X(σ_x)| ≡ ρ N₃(x) and (for ρ ≥ 4)
  |X(σ_xy)| ≡ 0 (mod 4), the decomposition of σ over an information set, the formula with
  the numbers s_J, the parity of the intersections, Proposition 15.10 (c), and the count for
  X_{ρ−1}.
- `x_nosym.py` computes |X_ρ| and |X_{ρ−1}| without an automorphism and asserts Remark 15.6
  for them; for ρ ≤ 6 it compares |X| with the direct count from the minors of L
  (`x_nosym.txt`, 44 runs). For ρ = 5 to 12 both numbers were ≡ 0 (mod 4) in all 11,457
  samples (5,974 with odd ρ, where this is Theorem 15.8, and 5,483 with even ρ, where it is
  observation (15.11)); for ρ = 3 and ρ = 4 the residue 2 occurs.
- `fstar_mod4.py nosym` (the program of section 8) gives `nosym_10.txt` and `nosym_12.txt`:
  |X| ≡ 0 (mod 4) for all 1,800 pairs of 40 random graphs with K = 10 and all 660 pairs of
  10 random graphs with K = 12 (L² ≡ 0, no automorphism imposed; 14 and 3 of these graphs
  have K = 2 · rank L, for the others X is empty).
- `g_nosym.py` computes |𝒢₂| and |𝒢₁| without an automorphism (`g_nosym.txt`; no assertion).

## 16. State after the fourth part

(Added on 2027-01-01: for the researcher's review of pull request 26 and what it does and
does not establish, see the dated note in the status paragraph at the head of this record.)

**Proved in this record (AI drafts, not checked by a person).** Let G be a simple graph
with an automorphism τ of order 2 fixing u ≠ v, with m moved pairs.

- Items 1 to 4 of section 14 (Theorem H; the low-rank case; K ≡ 1 (mod 4); K ≡ 7 (mod 8) for
  m = 3 or m ≥ 5).
- New: for L² ≡ 0 (mod 2), K = 2 · rank L, K ≡ 2 (mod 4) and m = 3 or m ≥ 5: 4 | Ham(u, v)
  (Corollary 15.9; it uses Theorem 6). For these graphs |X| ≡ 0 (mod 4) for every pair
  u ≠ v, with or without an automorphism (Theorem 15.8).
- New: for L² ≡ 0 (mod 2) and m odd, m ≥ 3, or for 2 · rank Q < m − 1: the τ-invariant index
  sets contribute nothing to Θ_L, and Ham(u, v) ≡ |𝒢| (mod 4) (Theorem 15.4). For every
  graph with an involution, Θ_M = Θ^inv + |𝒢|/2 (Proposition 15.1).

So, for graphs with L² ≡ 0 (mod 2) and ρ = rank L, F\* (m ≥ 3) stands as follows.

| K and ρ | state of F\* |
|---|---|
| K − 1 > 2ρ | proved (also for m = 2) |
| K = 2ρ + 1, K ≡ 1 (mod 4) | proved (also for m = 2) |
| K = 2ρ + 1, K ≡ 7 (mod 8) | proved for m = 3 and m ≥ 5; open for m = 4 |
| K = 2ρ + 1, K ≡ 3 (mod 8) | open (statement (12.6), or z even in Proposition 8) |
| K = 2ρ, K ≡ 2 (mod 4) | proved for m = 3 and m ≥ 5 (new); open for m = 4 |
| K = 2ρ, K ≡ 0 (mod 4) | open |

**Open.**

1. K = 2 · rank L with K ≡ 0 (mod 4). This contains every open class of the hypercube
   question (K = 16, 64, 128, 256 with ρ = 8, 32, 64, 128). By Proposition 15.10 it would
   follow, for m = 3 and m ≥ 5, from the evenness of the numbers ν_ij for even ρ ≥ 6
   (observation (15.11)); in the form of section 13 it is the vanishing of parts 3 and 4,
   and of parts 1 and 2 when m is even and rank Q = m/2.
2. Exactly 8 moved vertices (m = 4) for K = 2 · rank L (both residues of K modulo 4) and for
   K = 2 · rank L + 1 with K ≡ 3 (mod 4). The hypercube classes with n = 8 have m = 4.
3. K = 2 · rank L + 1 with K ≡ 3 (mod 8): unchanged from section 14, item 2.

**No class of the hypercube question is settled by this record.** What the fourth part adds
for those classes is partial: parts 1 and 2 vanish for the involutions of n = 11 and for
half of those of n = 13 (table in section 15).

(Added on 2027-01-01: the table and the list of open cases above are superseded by section 0
of the attempt record
[`2027-01-01-conjecture-f-star-triple-form.md`](2027-01-01-conjecture-f-star-triple-form.md). By the drafts of
that record, item 1 is settled for K ≥ 12 and m = 3 or m ≥ 5, item 3 is settled, and so is
item 2 for K = 2·rank L + 1. What remains open of F\* is m = 4 for K = 2·rank L with K ≥ 14;
for K = 8 there is the exhaustive search only. For the hypercube question see the
conditional statement in that record.)

**Formalization.** Nothing of section 15 was formalized in Lean. Lemma 15.7 (a) and (b) are
short statements about integer matrices and would be natural first candidates, after the
researcher has checked them.

(Added on 2027-01-01: Theorem H, Corollary 11 (b), Theorem 6, Theorem 12.3, Theorem 15.8,
Corollary 15.9 and the case K ≡ 7 (mod 8) of F\* now have complete Lean proofs, in the project
[`symmetric-hamiltonian-paths-mod4`](../../symmetric-hamiltonian-paths-mod4/). No error was found in
these statements. Some steps are proved differently there, and Lemma 15.7 (a) and (b) were not
formalized. The table above is unchanged: no open case is settled.)

**Novelty.** Not assessed for section 15, and no literature search was made for it. The
identity of Lemma 15.7 (a) and the divisibility (b) are elementary and may be known; (T3)
is a standard consequence of Sylvester's identity. Whether Theorem 15.8 or the statements
on extremal subcodes appear in the literature on self-dual codes was not searched.
