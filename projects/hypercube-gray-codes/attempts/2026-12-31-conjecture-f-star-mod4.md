# Conjecture F\*: a modulo 4 form of the minor-product identity (2026-12-31)

**Outcome: partial result. Conjecture F\* is not proved in general.** A modulo 4 version of
the minor-product identity reduces F\* (when τ moves 6, or at least 10, vertices) to the
statement that the identity has a multiple of 4 nonzero terms modulo 2. This settles F\*
when the rank of L is small, and for odd K outside one residue class modulo 8. A second
reduction (section 10, added later the same day) uses an integer factorisation of L adapted
to τ; it extends the low-rank case to involutions moving 4 or 8 vertices and turns the case
K = 2·rank L into a statement about the code of L alone, which holds in all samples but is not
proved. The case K = 2·rank L, which is the case of the hypercube quotient graphs, therefore
remains open; so does the case of exactly 8 moved vertices at higher rank.

A third part (sections 11 to 14, added later the same day after a re-check of sections 1 to
10) gives a shorter route that does not use sections 1 to 10: for any graph with an
involution moving at least 4 vertices, Ham(u, v) ≡ 2Θ (mod 4), where Θ ∈ F₂ is a sum of
products of two minors of the Laplacian modulo 2 (Theorem H). With it, F\* is proved for
K ≡ 1 (mod 4), also for involutions moving exactly 4 or 8 vertices (Theorem 12.3). For
K ≡ 3 (mod 4) it is reduced to a statement about self-dual codes that involves no involution
(observation (12.6)), which held in all samples but is not proved. For K = 2·rank L the route
gives a formula linear in the graph (section 13) and no proof. Section 14 lists what is
proved and what is open after the third part.

**Status of everything below.** All proofs in this record were written by an AI system
(`ai-contributions.md`, AI-23, and AI-24 for sections 11 to 14). No person has checked them.
Every step was tested by the programs in
[`../experiments/2026-12-31-f-star-mod4/`](../experiments/2026-12-31-f-star-mod4/) on all
graphs of several exhaustive lists and on random samples (section 8). Those tests are not
part of the proofs. Labels: *proved* (proof given here, unreviewed), *quoted* (from a
source, with the level of checking), *observed* (computation only).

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
on Y.)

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
proved.**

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
