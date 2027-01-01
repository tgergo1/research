# Attempt: Conjecture F\* for K = 2 · rank L divisible by 4, through the triple intersection form

- **Date(s):** 2027-01-01
- **Target:** Conjecture F\* (attempt record of 2026-12-08, point 15) in the case left open
  by the record of 2026-12-31
  ([`2026-12-31-conjecture-f-star-mod4.md`](2026-12-31-conjecture-f-star-mod4.md), section
  16, item 1): L² ≡ 0 (mod 2), K = 2 · rank L, K ≡ 0 (mod 4). By Proposition 15.10 of that
  record the target is the evenness of the numbers ν_ij for even ρ ≥ 6, which is its
  observation (15.11).
- **Outcome:** partially successful. Observation (15.11) is proved for every even ρ ≥ 6
  (Theorem 1 below), and with it F\* for K = 2 · rank L, K ≡ 0 (mod 4), K ≥ 12, when the
  involution moves 6 or at least 10 vertices (Corollary 2). The same argument proves
  observation (12.6) of that record, and with it F\* for K = 2 · rank L + 1 with
  K ≡ 3 (mod 4) (Corollary 3). Not settled: involutions that move exactly 8 vertices when
  K = 2 · rank L ≥ 14. F\* is therefore still not proved in general.
- **AI involvement:** [`ai-contributions.md#ai-26`](../ai-contributions.md#ai-26)

**Status of everything below.** All proofs in this record were written by an AI system on
2027-01-01. No person has checked them, and nothing in it is formalized. Every step was
tested by the programs in
[`../experiments/2027-01-01-f-star-triple-form/`](../experiments/2027-01-01-f-star-triple-form/)
(section 6); for ρ = 6, Theorem 1 and the statement on Θ of Corollary 3 were also verified
by a complete enumeration of the 75,735 self-dual codes of length 12. The tests are not
part of the proofs. Labels: *proved* (proof given here, unreviewed), *quoted* (from the
record of 2026-12-31, with its standing), *observed* (computation only). Statements of the
record of 2026-12-31 are cited by their numbers there (sections 11, 12 and 15); its proofs
are drafts of the same kind. The results R1 to R5 of the project
[`symmetric-hamiltonian-paths-mod4`](../../symmetric-hamiltonian-paths-mod4/) are formally
verified in Lean; they correspond to Corollary 11 (b), Theorem 12.3, Corollary 15.9, a part
of Proposition 8 and Theorem 6 of that record, and their proofs include Theorem H and
Theorem 15.8 (three steps are proved differently in Lean, see `proof.md` there). Of the
other statements used below, Lemma 12.4 and Proposition 15.10 are not formalized; equation
(12.1) and Remark 15.6 are formalized only in the forms needed for R2 and R3 (Lean files
`OddOrder` and `Words`), which were not compared with the use made of them here.

The attempt was requested by the researcher on 2027-01-01 ("Yes do it", in reply to the
offer of another attempt at the open hypercube case).

## 0. Notation and statements

Throughout, C is a binary self-dual code of length 2ρ on a set V of coordinates, with ρ
even. Words are identified with their supports; 1 is the all-ones word and c̄ = 1 + c the
complement of c. As in the record of 2026-12-31: a set of coordinates is *independent* if it
contains the support of no nonzero word; for |I| = ρ, [I] = 1 if I is independent (an
information set) and [I] = 0 otherwise; for an independent set J, R(J) is the subcode of the
words vanishing on J. The following facts are quoted from there.

- (F1) [I] = [V ∖ I]. (F2) For independent J, dim R(J) = ρ − |J|, and for T disjoint from J
  with |J ∪ T| = ρ, [J ∪ T] = det(c_i(p))_{i, p ∈ T} for a basis (c_i) of R(J). (F3) 1 ∈ C, and
  all weights and all intersections of two words are even.
- (P1) For |I| = ρ, [I] ≡ #{d ∈ C : d ⊆ I} (mod 2).
- (P3) For |J| = ρ − 2 and u, v, x, y outside J,
  [J u v][J x y] + [J u x][J v y] + [J u y][J v x] = 0.

A bracket [I] vanishes whenever I contains the support of a nonzero word; this is used
constantly. For c ∈ C let C_c = {a ∈ C : a ⊆ c}.

**Minimal words of weight ρ.** 𝓜 is the set of the words d ∈ C of weight ρ with
C_d = {0, d}. For disjoint sets P, Q ⊆ V, m(P, Q̄) is the number of d ∈ 𝓜 with P ⊆ d and
d ∩ Q = ∅. For distinct coordinates p, q, r, s and disjoint sets P, Q of further coordinates,

  Γ(pq; rs | P, Q̄) = #{d ∈ 𝓜 : p, q ∈ d; r, s ∉ d; P ⊆ d; d ∩ Q = ∅; [d − p − q + r + s] = 1},

and Γ(pq; rs) is this number with P = Q = ∅. (For example Γ(xy; uv | z̄) asks for z ∉ d and
Γ(xy; uv | z) for z ∈ d.)

**The five numbers.** For distinct coordinates u, v, x, y, z, w, with J running over the
sets of ρ − 2 coordinates that avoid the coordinates named in the formula:

  N_A = #{J : [J x u][J u v][J v y] = 1},  N_B = #{J : [J u v][J x y][J z w] = 1},
  N_C = #{J : [J u v][J x y][J x z] = 1},  N_D = #{J : [J u v][J u x][J v x][J y z] = 1},
  N_E = #{J : [J u v][J u x][J v x][J x y] = 1}.

By Proposition 15.10 (c) and Steps 3 and 4 of the proof of Theorem 15.8 of the record of
2026-12-31, these are, modulo 2, the sizes of the intersections X(g) ∩ X(g′) for two of
the forms σ_x, σ_xy: N_A for (σ_x, σ_y), N_B for (σ_xy, σ_zw), N_C for (σ_xy, σ_xz), N_D for
(σ_x, σ_yz) and N_E for (σ_x, σ_xy).

**Theorem 1 (proved).** Let C be a binary self-dual code of length 2ρ with ρ even and
ρ ≥ 6. No automorphism of C is assumed.

 (i) For all distinct coordinates u, v, x, y, z, w the numbers N_A, N_B, N_C, N_D, N_E are
   even.
 (ii) For all distinct coordinates p, q, r, s, t the numbers Γ(pq; rs), Γ(pq; rs | t) and
   Γ(pq; rs | t̄) are even.
 (iii) |𝓜 ∩ U| is even for every affine subspace U of C of dimension at least ρ/2 − 1. In
   particular m(P, Q̄) is even whenever |P| + |Q| ≤ ρ/2 + 1.

For ρ = 4 all three statements fail (section 5).

**Corollary 2 (observation (15.11); proved, given Proposition 15.10 and Theorem 6).** Let C
be self-dual of length 2ρ with ρ even, ρ ≥ 6, σ a symmetric bilinear form on C and u ≠ v.
Then, in the notation of section 15 of the record of 2026-12-31,

  |X_ρ(σ)| ≡ 0 (mod 4)  and  |X_{ρ−1}(σ)| ≡ 0 (mod 4).

Consequently, if G is a simple graph with L² ≡ 0 (mod 2), K = 2 · rank L, K ≡ 0 (mod 4) and
K ≥ 12, then |X| ≡ 0 (mod 4) for every pair of vertices u ≠ v; and if τ is an automorphism
of G of order 2 that fixes u and v and has m = 3 or m ≥ 5 moved pairs (6, or at least 10,
moved vertices), then 4 | Ham(u, v).

**Corollary 3 (observation (12.6); proved, given Lemma 12.4, (12.1) and Theorem H).** Let
D⁺ be a self-dual code of length 2s with s even, s ≥ 6. Then Θ(D⁺; a, b, u, v, w) = 0 for
all five distinct coordinates. Consequently, if G is a simple graph with L² ≡ 0 (mod 2) and
K ≡ 3 (mod 4), K ≥ 11, then Θ_L(a, b) = 0 for all distinct vertices u, v, a, b, and
4 | Ham(u, v) whenever G has an automorphism of order 2 with at least two moved pairs that
fixes u ≠ v.

The proofs of the corollaries are in section 4. With them, F\* (graphs with L² ≡ 0 (mod 2),
ρ = rank L, an involution τ with m ≥ 3 moved pairs fixing u ≠ v) stands as follows; all
entries are drafts, and "Lean" marks the cases with a formal proof.

| K and ρ | state of F\* |
|---|---|
| K − 1 > 2ρ | proved, also for m = 2 (Lean) |
| K = 2ρ + 1, K ≡ 1 (mod 4) | proved, also for m = 2 (Lean) |
| K = 2ρ + 1, K ≡ 3 (mod 4) | proved, also for m = 2 when K ≥ 11 (Corollary 3, new; Lean only for K ≡ 7 (mod 8) with m = 3 or m ≥ 5) |
| K = 2ρ, K ≡ 2 (mod 4) | proved for m = 3 and m ≥ 5 (Lean); open for m = 4 |
| K = 2ρ, K ≡ 0 (mod 4), K ≥ 12 | proved for m = 3 and m ≥ 5 (Corollary 2, new); open for m = 4 |
| K = 2ρ = 8 | m = 3 is the only case; it holds by the exhaustive search of 2026-12-08 (computation, no proof) |

(For K = 7 and for K ≤ 6, F\* is empty: two fixed vertices and six moved ones need K ≥ 8.)
So what remains open of F\* is the case of exactly 8 moved vertices with K = 2 · rank L and
K ≥ 14 (for K = 10 and 12 it is covered by the exhaustive search).

**Relation to the hypercube question (conditional; no result is recorded).** By point
13 (c) of the attempt record of 2026-12-08, in a class with W⁺ = W and |W₀| odd the number
O_D is even if Ham_{Γ_odd}(U, V) ≡ 0 (mod 2|S_{UV}|) for all pairs (U, V). In the four open
classes of n = 11 and the eight open classes of n = 12 the pair stabilizers have 2-part 1
or 2 (`oddpart_classes_n11.txt`, `oddpart_classes_n12.txt` in
`../experiments/2026-12-08-top-tier-evenness/`), Γ_odd has K = 64 or 128 vertices with
K = 2 · rank L, and every involution that fixes a relevant pair moves K/2 vertices, so
m = 16 or 32 (`quotient_involutions_n11.txt`, `quotient_pair_rank.txt` in
`../experiments/2026-12-31-f-star-mod4/`). These graphs fall under Corollary 2. So **if**
the drafts are correct (points 1 to 13 of the record of 2026-12-08, the statements of the
record of 2026-12-31 used here, and the present record), **then** O_D is even in every
class of n = 11 and of n = 12, and therefore O_max(11) and O_max(12) are even; by the
relation stated at the head of the record of 2026-12-08 this would give
2^(n − ⌈log₂ n⌉) n! | a(n) for n = 11 and n = 12. The same holds for the 11 open classes of
n = 13 whose pair stabilizers have 2-part at most 2 (m = 64 or 96). It does not cover the
other 11 open classes of n = 13, which need the statement for 2-groups of order 4 and 8
(record of 2026-12-08, point 16), nor the classes of n = 8, where m = 4 (there the required
divisibility was verified by direct computation in both earlier records), nor the target
for all n, which needs the structural facts for general n. This chain has several unchecked
links; it is stated here so that it can be checked, and no statement about O_max(11),
O_max(12) or a(n) is recorded as a result of the project.

## 1. Minimal words of weight ρ, and the reductions

**Lemma 4 (proved).**
 (a) For every c ∈ C, dim C_c − dim C_c̄ = wt(c) − ρ.
 (b) 𝓜 is closed under d ↦ d̄, and for d ∈ 𝓜 the restrictions of the words of C to d are
   exactly the vectors of even weight on d.
 (c) Let d ∈ C have weight ρ, p ∈ d and q ∉ d. Then [d − p + q] = 1 if and only if d ∈ 𝓜.

*Proof.* (a) The kernel of the restriction C → F₂^c is C_c̄, so the restricted code C|_c has
dimension ρ − dim C_c̄. A vector on c is orthogonal to C|_c exactly when its extension by
zero lies in C^⊥ = C, that is, when it is a word of C_c; so dim C|_c = wt(c) − dim C_c.
(b) By (a) with wt(d) = ρ, dim C_d̄ = dim C_d = 1. And C|_d is the orthogonal complement of
{0, d} in F₂^d. (c) If d ∉ 𝓜 there is a word e ≠ 0, d inside d, and e or d + e avoids p and
lies in d − p. If d ∈ 𝓜, a nonzero word e inside d − p + q would contain q by minimality and
meet the word d̄ in the single point q, against (F3). ∎

**Lemma 5 (Cauchy–Binet; proved; it extends step (CB) of Lemma 12.4).** Let S ⊆ V,
Y ⊆ V ∖ S, and A, P ⊆ S with |A| = |P|; put Q = S ∖ (A ∪ P), t = ρ − |A| − |Y| ≥ 0, and let
T run over the t-subsets of V ∖ (S ∪ Y). Then, modulo 2,

  Σ_T [Y ∪ T ∪ A][Y ∪ T ∪ P] ≡ 0 if t > |Q|,  ≡ [Y ∪ A ∪ Q][Y ∪ P ∪ Q] if t = |Q|,
  = [Y ∪ A][Y ∪ P] if t = 0,  ≡ Σ_{q ∈ Q} [Y ∪ A ∪ q][Y ∪ P ∪ q] if t = 1.

*Proof.* If Y ∪ A or Y ∪ P is dependent, all brackets vanish. Otherwise take bases (c_i) of
R(Y ∪ A) and (c′_k) of R(Y ∪ P), both of dimension t. By (F2) and the Cauchy–Binet formula
the sum is the determinant of the t × t matrix with entries Σ_p c_i(p) c′_k(p), p running
over V ∖ (S ∪ Y). Since c_i ⊥ c′_k, c_i vanishes on Y ∪ A and c′_k on Y ∪ P, the entry equals
M_ik = Σ_{q ∈ Q} c_i(q) c′_k(q). The matrix M is a sum of |Q| matrices of rank at most 1, so
det M = 0 for t > |Q|. For t = |Q|, M is the product of the square matrices (c_i(q)) and
(c′_k(q))ᵗ, whose determinants are [Y ∪ A ∪ Q] and [Y ∪ P ∪ Q] by (F2). For t = 0 the sum has
the single term T = ∅. For t = 1, M = Σ_q c₁(q) c′₁(q) and c₁(q) = [Y ∪ A ∪ q] by (F2). ∎

**Lemma 6 (reductions; proved).** Let ρ be even, ρ ≥ 4, and u, v, x, y, z, w distinct.
Modulo 2,

 (A) N_A ≡ m(uv, x̄ȳ);
 (E) N_E ≡ m(ux, v̄ȳ) + m(vx, ūȳ);
 (C) N_C ≡ Γ(xy; uv | z̄);
 (D) N_D ≡ Γ(ux; yz | v̄) + Γ(vx; yz | ū);
 (B) N_B ≡ T₀ + T₁ + T₂ + T₃, where, with S = {u, v, x, y, z, w},
   T₁ = Σ [d − u − v + x + y][d − u − v + z + w] over the words d of weight ρ with d ∩ S = {u, v},
   T₂ = Σ [d − u + v + x + y][d − u + v + z + w] over the words d of weight ρ − 2 with d ∩ S = {u},
   T₃ is T₂ with u and v exchanged, T₀ = 0 for ρ ≥ 6 and T₀ = [x y u v][z w u v] for ρ = 4.

*Proof.* In each case S is the set of the named coordinates. One or two brackets are
replaced by (P1), the summations are exchanged, and the inner sum, over the sets J ⊇ Y for a
fixed set Y ⊆ V ∖ S, is evaluated by Lemma 5 with t = ρ − 2 − |Y|. Words have even weight.

(A) Apply (P1) to [J u v]: N_A ≡ Σ_d Σ_{J ⊇ Y} [J x u][J v y] over the words d with
d ∩ S ⊆ {u, v}, Y = d ∖ {u, v}. Here Q = ∅, so the inner sum is even unless |Y| = ρ − 2, when
it is [Y x u][Y v y]. If |Y| = ρ − 2 then d ∩ S = ∅ and Y = d, so the term vanishes, or
d ∩ S = {u, v}, wt(d) = ρ, and the term is [d − v + x][d − u + y], which is 1 exactly when
d ∈ 𝓜 (Lemma 4 (c)).

(E) Apply (P1) to [J u x] and [J v x]: N_E ≡ Σ_{(d,d′)} Σ_{J ⊇ Y} [J u v][J x y] over the
pairs of words with d ∩ S ⊆ {u, x}, d′ ∩ S ⊆ {v, x}, Y = (d ∪ d′) ∖ S. Again Q = ∅, and the
term of a pair is [Y u v][Y x y] if |Y| = ρ − 2 and even otherwise. Let the term be 1. Then
Y ∪ {u, v} and Y ∪ {x, y} contain no nonzero word. So d = 0 or d ∩ S = {u, x}, and d′ = 0 or
d′ ∩ S = {v, x}; not both are nonzero, because d + d′ would be a nonzero word inside
Y ∪ {u, v}; and not both are zero, because then Y = ∅. If d ≠ 0 = d′, then Y = d − u − x,
wt(d) = ρ, and the term is [d − x + v][d − u + y], which is 1 exactly when d ∈ 𝓜. The case
d = 0 ≠ d′ is symmetric.

(C) Apply (P1) to [J x y]: N_C ≡ Σ_d Σ_{J ⊇ Y} [J u v][J x z] over the words d with
d ∩ S ⊆ {x, y}, Y = d ∖ {x, y}. Now Q = {y}: the inner sum is even for t ≥ 2, it is
[Y u v y][Y x z y] for t = 1 and [Y u v][Y x z] for t = 0. For d = 0, t = ρ − 2 ≥ 2. For
d ≠ 0 and t = 1, |Y| is odd, so d contains exactly one of x, y, and Y ∪ {x, z, y} or
Y ∪ {u, v, y} contains d: the term vanishes. For t = 0, either d ∩ S = ∅ and Y = d, when the
term vanishes, or d ∩ S = {x, y}, wt(d) = ρ, and the term is [d − x − y + u + v][d − y + z];
the second factor is 1 exactly when d ∈ 𝓜.

(D) Apply (P1) to [J u x] and [J v x], with the pairs (d, d′) and Y as in (E); the inner
sum is Σ [J u v][J y z], with Q = {x}: even for t ≥ 2, [Y u v x][Y y z x] for t = 1,
[Y u v][Y y z] for t = 0. If a term with t = 1 is 1, then Y ∪ {u, v, x} contains no nonzero
word, so d = d′ = 0 and t = ρ − 2 ≥ 2, a contradiction. Let a term with t = 0 be 1. As in
(E), d = 0 or x ∈ d, d′ = 0 or x ∈ d′, and if both are nonzero then d + d′ lies inside
Y ∪ {u, v}, so d = d′ and d ∩ S = {x}, which makes |Y| odd; and not both are zero, because
then Y = ∅. So exactly one is nonzero, say d; |Y| = ρ − 2 is even, so d ∩ S = {u, x} and
wt(d) = ρ, and the term is [d − x + v][d − u − x + y + z], whose first factor is 1 exactly
when d ∈ 𝓜. The case d = 0 ≠ d′ gives the second number.

(B) Apply (P1) to [J u v]: N_B ≡ Σ_d Σ_{J ⊇ Y} [J x y][J z w] over the words d with
d ∩ S ⊆ {u, v}, Y = d ∖ {u, v}. Now Q = {u, v}: the inner sum is even for t ≥ 3, it is
[Y x y u v][Y z w u v] for t = 2, [Y x y u][Y z w u] + [Y x y v][Y z w v] for t = 1 and
[Y x y][Y z w] for t = 0. For d = 0, t = ρ − 2, which is at least 3 unless ρ = 4, when the
term is T₀. Let d ≠ 0. For t = 2 the set Y ∪ {u, v} contains d. For t = 1, |Y| is odd and d
contains exactly one of u, v; if it is u, the first product vanishes and the second is the
term of T₂. For t = 0, either Y = d, when the term vanishes, or d ∩ S = {u, v}, wt(d) = ρ,
and the term is that of T₁. ∎

## 2. The triple intersection form

For c ∈ C let B_c be the form on C with B_c(a, b) = |a ∩ b ∩ c| mod 2.

**Lemma 7 (proved).**
 (a) B_c is bilinear and alternating, it depends linearly on c, B_1 = 0 and B_c̄ = B_c.
 (b) The radical of B_c is C_c ⊕ C_c̄; it contains 1 and c.
 (c) For c ≠ 0, 1: rank B_c = ρ − dim C_c − dim C_c̄ ≤ ρ − 2, and rank B_c = ρ − 2 if and
   only if c ∈ 𝓜.

*Proof.* (a) B_c(a, a) = |a ∩ c| and B_1(a, b) = |a ∩ b| are even by (F3). (b) A word a lies
in the radical exactly when the vector a ∩ c is orthogonal to C, that is, a ∩ c ∈ C; then
a ∩ c ∈ C_c and a + a ∩ c ∈ C_c̄. Conversely the words of C_c and of C_c̄ lie in the radical.
(c) For c ≠ 0, 1 both summands are nonzero (they contain c and c̄), so the rank is at most
ρ − 2, with equality exactly when dim C_c = dim C_c̄ = 1; by Lemma 4 (a) this means
wt(c) = ρ and C_c = {0, c}. ∎

**Lemma 8 (alternating matrices of odd size in characteristic 2; proved).** Let R be an
integral domain of characteristic 2 and A a symmetric n × n matrix over R with zero
diagonal. For even n let pf(A) = Σ_π Π_{{i,j} ∈ π} A_ij, the sum over the perfect matchings
π of {1, …, n}.
 (a) For even n, det A = pf(A)². For odd n, det A = 0.
 (b) Let n be odd and p the vector with entries p_i = pf(A^(i)), where A^(i) is A without
   row and column i. Then A p = 0. If R is a field, p ≠ 0 if and only if rank A = n − 1.

*Proof.* (a) det A = Σ_σ Π_i A_{i,σ(i)} without signs. A permutation with a fixed point
contributes 0. The others are paired by σ ↔ σ⁻¹, with equal terms because A is symmetric;
the unpaired ones are the involutions without fixed points, that is, the perfect matchings,
and the term of π is Π A_ij². So det A = Σ_π Π A_ij² = pf(A)², and for odd n there is no
perfect matching.
(b) Work over the field of fractions F. The adjugate adj(A) is symmetric, its diagonal
entries are det A^(i) = p_i², and A · adj(A) = det(A) · 1 = 0. If rank A ≤ n − 2 then
adj(A) = 0 and p = 0. If rank A = n − 1, the kernel of A is spanned by one vector w, the
columns of adj(A) ≠ 0 lie in it, and by symmetry adj(A) = γ w wᵗ with γ ≠ 0. Then
p_i² = γ w_i², so p ≠ 0, and (Σ_i A_ki p_i)² = γ (Σ_i A_ki w_i)² = 0, so A p = 0. ∎

**Lemma 9 (proved).** Let ρ be even, ρ ≥ 6. The indicator function of 𝓜 on the F₂-vector
space C is a polynomial function of degree at most ρ/2 − 2, and it is invariant under
c ↦ c̄. Consequently statement (iii) of Theorem 1 holds.

*Proof.* Choose a basis g₁ = 1, g₂, …, g_ρ of C and put t_ijk = |g_i ∩ g_j ∩ g_k| mod 2. The
matrix of B_c for c = Σ x_k g_k has the entries Σ_k x_k t_ijk. Its first row and column
vanish and x₁ does not occur, because t_1jk = |g_j ∩ g_k| mod 2 = 0. Let R = F₂[x₂, …, x_ρ], x′ the
vector (x₂, …, x_ρ), and B′ the matrix over R with the entries Σ_{k≥2} x_k t_ijk for
i, j ≥ 2. It is symmetric with zero diagonal (t_iik = 0), of odd size ρ − 1, and

  B′ x′ = 0  in R^{ρ−1},

because (B′x′)_i = Σ_{j,k} t_ijk x_j x_k = Σ_j t_ijj x_j² + 2 Σ_{j<k} t_ijk x_j x_k and
t_ijj = 0. Let p be the vector of Lemma 8 (b) for B′; its entries are zero or homogeneous of
degree (ρ − 2)/2. Over the field of fractions F of R: if rank B′ < ρ − 2 then p = 0; put
λ = 0. Otherwise the kernel of B′ is F x′, and B′p = 0 gives p = λ x′ with λ ∈ F. Then
λ x_j = p_j ∈ R for every j; since R is factorial and there are at least two variables, the
denominator of λ divides x₂ and x₃ and is a unit. So λ ∈ R, and λ is zero or homogeneous of
degree ρ/2 − 2.
Evaluate at a point a ∈ F₂^{ρ−1}: p(a) = λ(a) · a, and p(a) is the vector of Lemma 8 (b) for
the matrix B′(a) over F₂, which is the matrix of the form induced on C/⟨1⟩ by B_c for the
two words c with coordinates (0, a) and (1, a). If a ≠ 0, then λ(a) = 1 exactly when
p(a) ≠ 0, that is, when rank B′(a) = ρ − 2, that is, when c ∈ 𝓜 (Lemma 7 (c)). If a = 0,
then c ∈ {0, 1} is not in 𝓜, and λ(0) = 0 because λ is zero or homogeneous of positive
degree; here ρ ≥ 6 is used. So c ↦ λ(x′(c)) is the indicator function of 𝓜.
A polynomial function of degree less than k on an affine space of dimension k over F₂ has
an even number of points with value 1 (every monomial misses a variable). For
|P| + |Q| = k ≥ 1 the words d with P ⊆ d and d ∩ Q = ∅ form the empty set or an affine
subspace of dimension at least ρ − k, and ρ − k > ρ/2 − 2 for k ≤ ρ/2 + 1; for k = 0 the
space is C. ∎

In what follows Λ denotes the indicator function of 𝓜, and the following consequence of the
last paragraph is used: **(G)** if f₁, f₂ are polynomial functions of degrees e₁, e₂ on an
affine subspace U of C and dim U > e₁ + e₂, then Σ_{d ∈ U} f₁(d) f₂(d) = 0 in F₂.

## 3. Bordered forms

Let ℓ, ℓ′ be linear functionals on C that vanish at 1, and H = ker ℓ ∩ ker ℓ′. For
d ∈ H ∖ {0, 1} let

  μ_{ℓ,ℓ′}(d) = 1 if the matrix [[A(d), ℓᵗ, ℓ′ᵗ], [ℓ, 0, 0], [ℓ′, 0, 0]] of size ρ + 2 has
  rank ρ, and 0 otherwise,

where A(d) is the matrix of B_d in a basis of C and ℓ, ℓ′ are written as rows in that
basis; the rank does not depend on the basis.

**Lemma 10 (proved).** Let ρ be even, ρ ≥ 6, and d ∈ H ∖ {0, 1}. Put
r = ρ − 2 − rank B_d, so that the radical C_d ⊕ C_d̄ of B_d has dimension r + 2.
 (a) If r = 0 (that is, d ∈ 𝓜), then μ_{ℓ,ℓ′}(d) = ℓ(c) for any word c with B_d(c, ·) = ℓ′;
   such a word exists. If r = 2, then μ_{ℓ,ℓ′}(d) = 1 exactly when the restrictions of ℓ and
   ℓ′ to the radical of B_d are linearly independent. If r ≥ 4, then μ_{ℓ,ℓ′}(d) = 0.
 (b) For fixed d, (ℓ, ℓ′) ↦ μ_{ℓ,ℓ′}(d) is an alternating bilinear form on the space of the
   functionals that vanish at 1 and at d. Moreover μ_{ℓ,ℓ′}(d̄) = μ_{ℓ,ℓ′}(d).
 (c) There is a polynomial function μ̃_{ℓ,ℓ′} on H, of degree at most ρ/2 − 3 and invariant
   under d ↦ d̄, with μ̃_{ℓ,ℓ′}(d) = μ_{ℓ,ℓ′}(d) for all d ∈ H ∖ {0, 1}. For ρ ≥ 8 it vanishes at
   0 and 1; for ρ = 6 it is constant.
 (d) If ℓ = ℓ₁ + ℓ₂, then μ̃_{ℓ,ℓ′} = μ̃_{ℓ₁,ℓ′} + μ̃_{ℓ₂,ℓ′} on the intersection of the three
   domains, the points 0 and 1 included; and μ̃_{ℓ,ℓ′} = μ̃_{ℓ′,ℓ}, μ̃_{ℓ,ℓ} = 0.

*Proof.* (a) Let 𝓡 be the radical of B_d and N a complement of 𝓡 in C; B_d is nondegenerate
on N, with an invertible matrix A_N. In a basis adapted to C = 𝓡 ⊕ N the bordered matrix
is [[0, 0, Φ_𝓡ᵗ], [0, A_N, Φ_Nᵗ], [Φ_𝓡, Φ_N, 0]], where Φ is the 2 × ρ matrix with the rows
ℓ, ℓ′. Subtracting Φ_N A_N⁻¹ times the middle block of rows from the last one, and the same
for columns, gives [[0, 0, Φ_𝓡ᵗ], [0, A_N, 0], [Φ_𝓡, 0, G]] with G = Φ_N A_N⁻¹ Φ_Nᵗ. The inverse
of A_N is symmetric with zero diagonal (yᵗA_N⁻¹y = zᵗA_N z = 0 for z = A_N⁻¹y), so G has the
entries 0 on the diagonal and g = ℓ_N A_N⁻¹ ℓ′_Nᵗ elsewhere. Let k be the rank of Φ_𝓡. The
rank of [[0, Φ_𝓡ᵗ], [Φ_𝓡, G]] is 2g for k = 0, it is 4 for k = 2, and it is 2 for k = 1 (after
an invertible operation on the two border rows and columns, which keeps the shape of G, the
second row of Φ_𝓡 is zero; then the rows of the upper block and the last row are multiples
of one vector). So the bordered matrix has rank ρ − 2 − r + 2g, ρ − r or ρ + 2 − r for
k = 0, 1, 2. Since ℓ and ℓ′ vanish on ⟨1, d⟩ ⊆ 𝓡, k ≤ min(2, r). For r = 0: k = 0, and the
rank is ρ exactly when g = 1; here g = ℓ(c) for the word c ∈ N with A_N c = ℓ′_Nᵗ, that is,
B_d(c, ·) = ℓ′, and c may be changed by elements of 𝓡 = ⟨1, d⟩. For r = 2 the rank is ρ
exactly when k = 2. For r ≥ 4 it is at most ρ − 2.
(b) In each of the three cases of (a) the value is an alternating bilinear function of
(ℓ, ℓ′): the form with matrix A_N⁻¹; the determinant of the 2 × 2 matrix of the values of ℓ,
ℓ′ on two words that span 𝓡 modulo ⟨1, d⟩; zero. And B_d̄ = B_d.
(c) Let h = dim H ≥ ρ − 2. Choose the basis of Lemma 9 so that g₁ = 1, g₂, …, g_h span H. Let
R = F₂[x₂, …, x_h], and let Â be the matrix of size ρ + 1 over R consisting of B′, with
x_k = 0 for k > h, bordered by the rows and columns (ℓ(g_i))_{i ≥ 2} and (ℓ′(g_i))_{i ≥ 2}, with
a zero block of size 2. It is symmetric with zero diagonal and of odd size, and the vector
x̂ = (x₂, …, x_h, 0, …, 0; 0, 0) satisfies Â x̂ = 0: the upper part is B′x′ = 0, and
ℓ · x′ = Σ_{k ≤ h} x_k ℓ(g_k) = 0. Let p̂ be the vector of Lemma 8 (b). For an index i of B′,
every perfect matching of the remaining indices joins each of the two border indices to an
index of B′, because the border block is zero; so p̂_i is zero or homogeneous of degree
(ρ − 4)/2. As in Lemma 9 (there are h − 1 ≥ ρ − 3 ≥ 2 variables), p̂ = μ̃ x̂ with μ̃ ∈ R zero or
homogeneous of degree ρ/2 − 3. For a ∈ F₂^{h−1}, a ≠ 0, that is, for d ∈ H ∖ {0, 1}: p̂(a) ≠ 0
exactly when Â(a) has rank ρ, and Â(a) is the bordered matrix of the definition without
the zero row and column of g₁; so μ̃(a) = μ_{ℓ,ℓ′}(d). For ρ ≥ 8, μ̃ is zero or homogeneous of
positive degree, so μ̃(0) = 0.
(d) The sum of the three functions is a polynomial function of degree at most ρ/2 − 3 on
the common domain modulo ⟨1⟩, a space of dimension n ≥ ρ − 4, and by (b) it vanishes
outside 0. The only nonzero function with this property is the indicator of 0, of degree
n > ρ/2 − 3. So the sum is 0. The other two identities follow in the same way. ∎

For a set A ⊆ V of even size let ℓ_A(c) = |c ∩ A| mod 2; it vanishes at 1, and it vanishes
at d when |A ∩ d| is even. Write μ_{A,A′} for μ_{ℓ_A,ℓ_A′}, and μ_{pq,rs} for pairs of points.

**Lemma 11 (values for pairs of points; proved).** Let ρ be even, ρ ≥ 6, d ∈ C ∖ {0, 1}.
 (a) If d ∈ 𝓜 and the even sets A, A′ are both contained in d, or both disjoint from d,
   then μ_{A,A′}(d) = |A ∩ A′| mod 2.
 (b) If p ≠ q lie in d and r ≠ s lie outside d, then μ_{pq,rs}(d) = 1 if and only if
   wt(d) = ρ and [d − p − q + r + s] = 1.
 (c) Let d ∉ 𝓜. If the even sets A, A′ are disjoint from d, then μ_{A,A′}(d) = 0 unless
   wt(d) = ρ − 2 and C_d = {0, d}; if they are contained in d, then μ_{A,A′}(d) = 0 unless
   wt(d) = ρ + 2. If u ∈ d and v, x, y are distinct points outside d, then μ_{vx,vy}(d) = 1
   if and only if wt(d) = ρ − 2 and [d − u + v + x + y] = 1.

*Proof.* ℓ_A vanishes on C_d̄ if A ⊆ d, and on C_d if A ∩ d = ∅. By Lemma 4 (a), r = 2 occurs
in three ways: (dim C_d, dim C_d̄) = (2, 2) with wt(d) = ρ, (1, 3) with wt(d) = ρ − 2, and
(3, 1) with wt(d) = ρ + 2; and r = 0 means d ∈ 𝓜. Lemma 10 (a) is used throughout.

(a) Let A, A′ ⊆ d. A word c satisfies B_d(c, ·) = ℓ_A′ exactly when the vector c ∩ d + A′
is orthogonal to C, that is, is a word of C_d = {0, d}: c ∩ d is A′ or d − A′. Such a word
exists by Lemma 4 (b), and ℓ_A(c) = |c ∩ d ∩ A| ≡ |A′ ∩ A|. For sets disjoint from d apply
this to d̄ ∈ 𝓜.

(b) *d ∈ 𝓜.* Let c be a word with c ∩ d = {p, q}; then μ_{pq,rs}(d) = c(r) + c(s). Let
I = d − p − q + r + s. A nonzero word e inside I meets d̄ in an even set, so in ∅ or {r, s},
and not in ∅ by minimality; then e ∩ c = c ∩ {r, s} has even size, so c(r) = c(s). Conversely
let c(r) = c(s). By Lemma 4 (b) for d̄ there is a word e₀ with e₀ ∩ d̄ = {r, s}; from
|e₀ ∩ c| ≡ 0 it follows that e₀(p) + e₀(q) = c(r) + c(s) = 0, so e₀ or e₀ + d avoids p and q
and is a nonzero word inside I. Hence [I] = c(r) + c(s).
*wt(d) = ρ, dim C_d = 2.* Let C_d = {0, e, e′, d} and C_d̄ = {0, f, f′, d̄}. The radical is
spanned by 1, d, e, f, and ℓ_pq(f) = ℓ_rs(e) = 0, so μ_{pq,rs}(d) = ℓ_pq(e) ℓ_rs(f). If e does
not separate p and q, then e or e′ lies inside d − p − q and [I] = 0. Let e separate them.
Then no nonzero word of C_d lies in d − p − q, so a nonzero word inside I meets d̄ in
{r, s}. The restriction of C to d̄ is the orthogonal complement of C_d̄, so a word g₀ with
g₀ ∩ d̄ = {r, s} exists exactly when |f ∩ {r, s}| is even. If it exists, adding e, e′ or d
makes it avoid p and q, and [I] = 0; otherwise [I] = 1. So [I] = ℓ_pq(e) ℓ_rs(f).
*wt(d) = ρ, dim C_d ≥ 3.* Then r ≥ 4 and μ = 0; and a nonzero word of C_d avoids p and q,
so [I] = 0.
*wt(d) ≠ ρ.* Then d ∉ 𝓜 and r ≥ 2; for r ≥ 4, μ = 0. If r = 2, the radical modulo ⟨1, d⟩
is C_d̄/⟨d̄⟩, on which ℓ_pq vanishes, or C_d/⟨d⟩, on which ℓ_rs vanishes; so μ = 0.

(c) Let A, A′ be disjoint from d; both functionals vanish on C_d. If r ≥ 4, μ = 0. If
r = 2 and the type is (2, 2) or (3, 1), their restrictions to the radical factor through
C_d̄/⟨d̄⟩, of dimension 1 or 0, and are dependent. This leaves the type (1, 3). The statement
for sets inside d follows by passing to d̄. For the last statement let wt(d) = ρ − 2. If
dim C_d ≥ 2, then μ = 0, and a nonzero word of C_d avoiding u lies inside
I = d − u + v + x + y, so [I] = 0. Let C_d = {0, d}; then dim C_d̄ = 3. By (F1), [I] = 1 exactly
when no nonzero word g lies inside V ∖ I = (d̄ − v − x − y) + u; such a word meets d in an
even set, hence not at all, so these are the nonzero words of C_d̄ vanishing at v, x, y. So
[I] = 1 exactly when the evaluations at v, x, y are independent on C_d̄. Since d̄ has the
value 1 at v and ℓ_vx, ℓ_vy vanish at d̄, this holds exactly when ℓ_vx and ℓ_vy are
independent on C_d̄, that is, on the radical (they vanish on C_d). ∎

## 4. Proofs of Theorem 1 and of the corollaries

*Proof of Theorem 1.* Let ρ be even, ρ ≥ 6. Statement (iii) is Lemma 9.

*Step 1 (types A and E).* By Lemma 6 (A) and (E), N_A and N_E are sums of numbers
m(P, Q̄) with |P| + |Q| = 4 ≤ ρ/2 + 1, which are even by (iii).

*Step 2 (four conditions).* Let U₄ be the set of the words d with p, q ∈ d and r, s ∉ d. It
is empty or an affine subspace of dimension at least ρ − 4, it lies in the domain of
μ̃_{pq,rs}, and it does not contain 0 or 1. By Lemma 11 (b), for d ∈ U₄ ∩ 𝓜,
μ_{pq,rs}(d) = [d − p − q + r + s]. So Γ(pq; rs) ≡ Σ_{d ∈ U₄} Λ(d) μ̃_{pq,rs}(d), and this is 0
by (G): the degrees add up to at most ρ − 5. Hence Γ(pq; rs) is even, and for every further
point t, Γ(pq; rs | t) ≡ Γ(pq; rs | t̄).

*Step 3 (type C, and statement (ii)).* Fix distinct u, v, x, y, z and write N_C(x; y, z) for
the number N_C above; it is symmetric in y and z. By Lemma 6 (C) and Step 2,

  N_C(x; y, z) ≡ Γ(xy; uv | z̄) ≡ Γ(xy; uv | z),  and also  N_C(x; y, z) ≡ Γ(xz; uv | y).

The same holds for the centres y and z. Since Γ(xy; uv | z) = Γ(yx; uv | z), the three numbers
N_C(x; y, z), N_C(y; x, z), N_C(z; x, y) are congruent to each other, and each of

  g₁ = Γ(xy; uv | z),  g₂ = Γ(yz; uv | x),  g₃ = Γ(xz; uv | y)

is congruent to them. On the other hand, for every d ∈ 𝓜 that contains x, y, z and avoids
u, v, Lemma 11 (b) and Lemma 10 (b) give

  [d − x − y + u + v] + [d − y − z + u + v] + [d − x − z + u + v] = μ_{ℓ,ℓ_uv}(d) with ℓ = ℓ_xy + ℓ_yz + ℓ_xz = 0,

so g₁ + g₂ + g₃ ≡ 0. Three congruent numbers with an even sum are even. So N_C is even,
and Γ(xy; uv | z) and Γ(xy; uv | z̄) are even for all five distinct points. With Step 2 this
is statement (ii).

*Step 4 (type D).* By Lemma 6 (D), N_D is a sum of two numbers of the form Γ(pq; rs | t̄).

*Step 5 (type B).* Let S = {u, v, x, y, z, w}, and for Z ⊆ S let U_Z be the set of the words
d with d ∩ S = Z. Each U_Z is empty or a coset of the linear subspace U_∅; 0 ∈ U_∅, and 1
lies in none of the sets used below. By Lemma 6 (B), N_B ≡ T₁ + T₂ + T₃.

(5.1) T₁ = Σ_{d ∈ U_uv} μ_{uv,xy}(d) μ_{uv,zw}(d), by Lemma 11 (b) (the words of other weights
contribute 0 on both sides).

(5.2) T₁ is even. The set U_uv ∪ U_uvzw = {d : d(u) = d(v) = 1, d(x) = d(y) = 0, d(z) = d(w)}
is empty or an affine subspace of dimension at least ρ − 5, inside the domains of μ̃_{uv,xy}
and μ̃_{uv,zw}; by (G) the sum of their product over it is 0 (the degrees add up to at most
ρ − 6). On U_uvzw the product vanishes: for d ∈ 𝓜, μ_{uv,zw}(d) = 0 by Lemma 11 (a); for
d ∉ 𝓜, μ_{uv,xy}(d) = 0 unless wt(d) = ρ (Lemma 11 (b)) and μ_{uv,zw}(d) = 0 unless
wt(d) = ρ + 2 (Lemma 11 (c)).

(5.3) Σ_{d ∈ U_u} μ_{vx,vy}(d) μ_{vz,vw}(d) = m₂ + T₂, where m₂ = |𝓜 ∩ U_u|. For d ∈ 𝓜 ∩ U_u both
factors are 1 (Lemma 11 (a): two pairs outside d with one common point). For d ∈ U_u ∖ 𝓜
the factors are [d − u + v + x + y] and [d − u + v + z + w] if wt(d) = ρ − 2, and 0 otherwise
(Lemma 11 (c)). In the same way Σ_{d ∈ U_v} μ_{ux,uy}(d) μ_{uz,uw}(d) = m₃ + T₃ with
m₃ = |𝓜 ∩ U_v|.

(5.4) The set U_∅ ∪ U_u = {d : d(v) = d(x) = d(y) = d(z) = d(w) = 0} is a linear subspace of
dimension at least ρ − 5 inside the domains of μ̃_{vx,vy} and μ̃_{vz,vw}. By (G) and (5.3),

  Σ_{d ∈ U_∅} μ̃_{vx,vy}(d) μ̃_{vz,vw}(d) ≡ m₂ + T₂,  and likewise  Σ_{d ∈ U_∅} μ̃_{ux,uy}(d) μ̃_{uz,uw}(d) ≡ m₃ + T₃.

These are sums of values of the polynomial functions, the value at the word 0 included.

(5.5) On U_∅ all the functionals ℓ_pq with p, q ∈ S vanish, and by Lemma 10 (b), (d), with
ℓ_ux = ℓ_uv + ℓ_vx, ℓ_uy = ℓ_uv + ℓ_vy and ℓ_vx + ℓ_vy = ℓ_xy,

  μ̃_{ux,uy} = μ̃_{uv,xy} + μ̃_{vx,vy},  μ̃_{uz,uw} = μ̃_{uv,zw} + μ̃_{vz,vw}.

Multiplying out and adding the two congruences of (5.4),

  m₂ + T₂ + m₃ + T₃ ≡ Σ_{d ∈ U_∅} ( μ̃_{uv,xy} μ̃_{uv,zw} + μ̃_{uv,xy} μ̃_{vz,vw} + μ̃_{vx,vy} μ̃_{uv,zw} )(d).

(5.6) Each of the three sums is evaluated by (G) on a linear subspace of dimension at least
ρ − 5 that is the union of U_∅ and one further coset:
- U_∅ ∪ U_uv = {d(x) = d(y) = d(z) = d(w) = 0, d(u) = d(v)}: the first sum is ≡ T₁ by (5.1),
  hence even by (5.2).
- U_∅ ∪ U_zw = {d(u) = d(v) = d(x) = d(y) = 0, d(z) = d(w)}: the third sum is
  ≡ Σ_{d ∈ U_zw} μ_{vx,vy}(d) μ_{uv,zw}(d) = Γ(zw; uv | x̄ȳ). Indeed for d ∈ 𝓜 ∩ U_zw the first
  factor is 1 (Lemma 11 (a)) and the second is [d − z − w + u + v] (Lemma 11 (b)); for
  d ∉ 𝓜 the second factor vanishes unless wt(d) = ρ and the first unless wt(d) = ρ − 2.
- U_∅ ∪ U_xy: in the same way the second sum is ≡ Γ(xy; uv | z̄w̄).

(5.7) Therefore N_B ≡ T₂ + T₃ ≡ m₂ + m₃ + Γ(zw; uv | x̄ȳ) + Γ(xy; uv | z̄w̄).

(5.8) By statement (ii), Γ(zw; uv | x̄ȳ) ≡ Γ(zw; uv | x̄y) ≡ Γ(zw; uv | xy) (first
Γ(zw; uv | x̄) is even, then Γ(zw; uv | y)), and likewise Γ(xy; uv | z̄w̄) ≡ Γ(xy; uv | zw). By
Lemma 11 (b) and Lemma 10 (b) the sum of these two numbers is congruent to

  Ω = #{d ∈ 𝓜 : x, y, z, w ∈ d; u, v ∉ d; μ_{A,uv}(d) = 1},  A = {x, y, z, w}.

So N_B ≡ m₂ + m₃ + Ω, and the three numbers m₂, m₃, Ω do not change when x, y, z, w are
permuted.

(5.9) By (P3), for every J the products [J x y][J z w], [J x z][J y w], [J x w][J y z] add
up to 0; multiplying by [J u v] and summing over J, the three numbers N_B for the three
splittings of {x, y, z, w} into two pairs have an even sum. By (5.8) they are congruent to
each other. So each of them is even. ∎

*Proof of Corollary 2.* If e_u + e_v ∈ C, the statement is the remark after Proposition
15.10. Otherwise let Y and σ = g₁ + … + g_n be as in that proposition. Each intersection
X(g_i) ∩ X(g_j) has the parity of one of the five numbers for suitable distinct coordinates
(for (σ_x, σ_y) by Proposition 15.10 (c); for the other four pairs of forms directly from
the descriptions of X(σ_x) and X(σ_xy) in Steps 3 and 4 of the proof of Theorem 15.8), so
it is even by Theorem 1 (i), and ν_ij is even because |X(g_i) ∩ X(g_j)| ≡ ν_ij (mod 4)
(proof of Proposition 15.10 (a)). The number N₃(x) of minimal words of weight ρ through
u, v, x is even by Theorem 1 (iii), so ρ S ≡ 0 (mod 4). Proposition 15.10 (a) and (b) give
both congruences. For the graph, C is the row space of L, ρ = K/2 is even and at least 6,
and |X| = |X_ρ(σ)| + |X_{ρ−1}(σ)| (section 15 of the record of 2026-12-31); by Theorem 6,
Ham(u, v) ≡ ± |X| (mod 4) for m = 3 or m ≥ 5. ∎

*Proof of Corollary 3.* By Lemma 12.4, Θ ≡ #𝒜 + #ℬ, and in the notation of this record
#𝒜 = Γ(aw; bu | v̄) and #ℬ = Γ(bw; av | ū) for the code D⁺, with ρ = s. Both are even by
Theorem 1 (ii). For the graph: K is odd and 2 · rank L ≤ K − 1. If 2 · rank L < K − 1, no
term of Θ_L is nonzero (proof of Corollary 11 (b)). If 2 · rank L = K − 1, then
s = (K + 1)/2 is even and at least 6, and Θ_L(a, b) = Θ(D⁺; a, b, u, v, w) = 0 by (12.1). The
divisibility follows from Theorem H. ∎

## 5. The case ρ = 4, and what cannot be improved

- For ρ = 4 the polynomial λ of Lemma 9 is a constant, and the argument fails at the words
  0 and 1 only: for the code e₈, λ = 1 and 𝓜 consists of all 14 words of weight 4. Then
  m(p) = 7 is odd, and odd values of N_A, N_B and N_C occur (182, 121 and 93 of 400 sampled
  tuples; `five_types.txt`), in agreement with observation (15.11). N_D and N_E were even in
  all 400 (observed; not examined further). Correspondingly Θ = 1 occurs for s = 4 (the
  failure of four moved vertices at K = 7), and K = 8 is not reached by the proof.
- The numbers of Theorem 1 (i) and (ii) are even but not divisible by 4 in general: for
  ρ = 6 the residue 2 modulo 4 occurs for N_A, N_B, N_C, Γ(pq; rs | t) and Θ, though not for
  N_D and N_E (`exhaustive12.txt`; the latter is observed, not examined further).
- For ρ = 6, Lemma 9 says that the indicator of 𝓜 is a linear functional on C that vanishes
  at 1, so 𝓜 is empty or the complement of a hyperplane of C, with 32 words. (If C has a
  word e of weight 2, then 𝓜 = ∅ for every even ρ ≥ 4: a word d of weight ρ contains e or
  is disjoint from it, so C_d or C_d̄ has dimension at least 2, and both have by Lemma
  4 (a).)
- The bound in (iii) is attained: with ρ/2 + 2 point conditions the number of d ∈ 𝓜 was odd
  in 281 of 3,060 samples, and the degree of the indicator of 𝓜 was exactly ρ/2 − 2 for
  codes of every ρ = 6, 8, 10, 12 (`triple_form.txt`).
- T₂ and T₃ are not even separately (odd in 35 of 616 tuples with ρ ≥ 6, `five_types.txt`).
  A first version of Step 5 claimed that they are even, using the wrong value 0 in Lemma
  11 (a) for two pairs with a common point. The computed parities of T₂ contradicted it;
  the corrected value 1 leads to the terms m₂ and m₃ and to the symmetry argument of (5.8)
  and (5.9).

## 6. Checks (not part of the proofs)

All programs are in
[`../experiments/2027-01-01-f-star-triple-form/`](../experiments/2027-01-01-f-star-triple-form/);
its README lists the commands. Codes: random self-dual codes from walks through neighbours,
with and without words of weight 2, and the codes e₈, d₁₂, d₁₆, d₂₀, d₂₄, the extended Golay
code and direct sums of these with i₂ and e₇e₇. Every recorded run ends with "all
assertions passed".

- `exhaustive12.py` lists all self-dual codes of length 12, by closing the sum of six copies
  of i₂ under the neighbour relation, and asserts that there are 75,735 of them. This is
  the number of self-dual codes of length 12: they correspond to the maximal totally
  isotropic subspaces of the symplectic space 1^⊥/⟨1⟩ of dimension 10, and the number N(n)
  of such subspaces in dimension 2n satisfies N(n) (2ⁿ − 1) = (2²ⁿ − 1) N(n − 1) (count the
  pairs of a subspace and a nonzero vector in it), so N(5) = 3 · 5 · 9 · 17 · 33. The program
  also asserts that 2,000 codes built in another way (random chains of self-orthogonal
  codes) are in the list. For every code it asserts that N_A, N_B, N_C, N_D, N_E are even
  for the coordinates 0, …, 5, that Γ(01; 23 | 4) and Γ(01; 23 | 4̄) are even, that Θ is
  even for the coordinates 0, …, 4, and that the indicator function of 𝓜 has degree at
  most 1, which for ρ = 6 is statement (iii). Since the set of all codes is invariant under
  the permutations of the coordinates, this verifies Theorem 1 and the statement on Θ of
  Corollary 3 for ρ = 6 completely, and independently of sections 1 to 4
  (`exhaustive12.txt`). In the list, the 20,790 codes of minimum weight 4 have exactly 32
  words in 𝓜 each, and the 54,945 codes with a word of weight 2 have none.
- `five_types.py` asserts the five reductions of Lemma 6, Proposition 15.10 (c), Lemma 12.4,
  and for ρ ≥ 6 the evenness of the five numbers and of Θ: 400 tuples on 12 codes for ρ = 4,
  and 616 tuples on 52 codes for ρ = 6, 8, 10, 12 (`five_types.txt`).
- `triple_form.py` asserts Lemma 4 (c), Lemma 7 (b) in the form of the rank formula, Lemma
  7 (c), the identity p = λ x′ of Lemma 9 at every word, the degree bound of Lemma 9 and
  statement (iii) for point conditions: 57 codes with ρ = 4 to 12, 42,528 words, 15,840
  counts (`triple_form.txt`).
- `bordered.py` asserts Lemma 10 (a) to (c) for pairs of functionals of three kinds (the
  degree bound on the whole domain, the three cases of (a) at every word, the identity
  p̂ = μ̃ x̂ at every word) and Lemma 11 (a) to (c) and the identity of (5.5) at every word for
  random points: 46 codes with ρ = 6 to 12, 79,468 words for Lemma 10, and 216,117
  assertions for Lemma 11 and (5.5) (`bordered.txt`).
- `chain.py` asserts the steps of the proof of Theorem 1 for ρ ≥ 6: Steps 2 to 4 and every
  numbered step (5.1) to (5.9), with the polynomial values at the word 0 as in Lemma
  10 (c): 548 tuples on 46 codes with ρ = 6 to 12 (`chain.txt`).

Earlier evidence for the two corollaries is in the record of 2026-12-31: |X_ρ| and |X_{ρ−1}|
were ≡ 0 (mod 4) in 5,483 samples with even ρ from 6 to 12 (`x_nosym.txt`), and Θ = 0 in
15,700 samples with s from 5 to 12 (`theta_direct.txt`). The exhaustive search of 2026-12-08
(record of that day, point 21) agrees with the corollaries in the cases it contains: no
count of Hamiltonian paths ≢ 0 (mod 4) for (K, moved vertices) = (11, 4), (11, 6), (11, 8),
(12, 6) and (12, 10), while such counts occur for (7, 4), where s = 4.

## 7. What remains open, and what was not done

1. **Exactly 8 moved vertices (m = 4) for K = 2 · rank L, K ≥ 14.** Corollary 2 rests on
   Theorem 6, which leaves a term for m = 4. Through Theorem H the statement would be
   Θ_L(a, τa) = 0 for K = 2ρ (section 13 of the record of 2026-12-31), where the involution
   has to be used; the present tools were not tried on it.
2. **K = 8.** Theorem 1 fails for ρ = 4, and F\* for K = 8 (six moved vertices) is known
   from the exhaustive search only.
3. **The hypercube question.** The conditional statement of section 0 concerns n = 11, 12
   and half of the open classes of n = 13. The statement for 2-groups and the structural
   facts for general n are untouched.
4. **Checking.** No person has checked the proofs. The natural next steps are a check by
   the researcher and a formalization; Lemma 8, Lemma 7 and Lemma 9 are statements of
   linear algebra over F₂ and a polynomial ring and would come first. Corollary 2 also
   depends on Proposition 15.10 and Remark 15.6, and Corollary 3 on Lemma 12.4 and (12.1);
   of these, Proposition 15.10 and Lemma 12.4 are not formalized, and the other two only in
   the forms used for R2 and R3 of `symmetric-hamiltonian-paths-mod4`.
5. **Literature.** Not searched for this record. The trilinear form |a ∩ b ∩ c| mod 2 on a
   binary code is a standard object; whether the description of the minimal words of
   weight ρ by its rank, the degree bound of Lemma 9 or Theorem 1 are known was not
   examined. No claim of novelty is made.
6. A lead from the literature search of 2027-01-01 for the project
   `symmetric-hamiltonian-paths-mod4` (the count modulo 4 is unchanged by a principal pivot
   invariant under τ; derived there by an AI system from Lemma II.3.2.9 of arXiv:1710.01783,
   not reviewed) was not pursued, because the route above closed first. It may be relevant
   for item 1.

## References

- [`2026-12-31-conjecture-f-star-mod4.md`](2026-12-31-conjecture-f-star-mod4.md): sections
  11 to 13 and 15 (Theorem H, (12.1), Lemma 12.4, Remark 15.6, Theorem 15.8, Proposition
  15.10, observations (12.6) and (15.11)).
- [`2026-12-08-top-tier-evenness.md`](2026-12-08-top-tier-evenness.md): points 13, 15, 16 and
  the exhaustive searches.
- Experiments: [`../experiments/2027-01-01-f-star-triple-form/`](../experiments/2027-01-01-f-star-triple-form/).
- Lean: none for this record. The formal proofs of the earlier cases are in
  [`../../symmetric-hamiltonian-paths-mod4/`](../../symmetric-hamiltonian-paths-mod4/).
