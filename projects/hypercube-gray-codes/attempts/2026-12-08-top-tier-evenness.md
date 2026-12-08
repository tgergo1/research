# Attempt: evenness of the number of top-tier orbits for all n

- **Date(s):** 2026-12-08
- **Target:** the open question in `metadata.yaml`: for every n ≥ 5, the number O_max(n) of
  B_n-orbits of Hamiltonian cycles of Q_n whose stabilizer has the largest possible order
  2^(⌈log₂ n⌉ + 1) (Theorem R1(4)) is even. This would give 2^(n − ⌈log₂ n⌉) n! | a(n) for all
  n ≥ 5. Known values: 2, 20, 1326, 22122320, 36777920, 186477274069155456 (n = 5, …, 10;
  Computations R2, R8, R13).
- **Outcome:** inconclusive for the target. No proof for all n. A reformulation (proved below
  for n not a power of 2), an independent recount for n = 5, 6, 7, a negative result on symmetry
  pairings for n = 6, and a parity identity from a path-exchange argument that does not close.
  A second attempt the same day found a pairing that works in some classes but not in all of
  them. A third attempt (last section) produced a proof draft of a parity theorem for
  Hamiltonian paths (Theorem T below, not yet checked by the researcher), which gives the
  evenness in every class where the normalizer acts freely on the fixed edges (all classes for
  n = 9 and n = 10, some classes for other n), and leaves the classes with "twin" coordinates
  open: these need a statement modulo 4.
- **AI involvement:** [`ai-contributions.md#ai-17`](../ai-contributions.md#ai-17)

## Setting

Let n ≥ 5 not be a power of 2, r = ⌈log₂ n⌉, N = 2^n. By Theorem R1 and Theorem R12(4), the
stabilizer of a top-tier cycle C is a dihedral group D = ⟨h, s⟩ of order 2^(r+1) acting freely
on the vertices, where h has order 2^r and rotates C by ±N/2^r positions (the minimal rotation),
and s is a reflection of C. The 2^r reflections of D form two D-conjugacy classes, {h^(2k) s}
(type A, the class of s) and {h^(2k+1) s} (type B); by Theorem R12(4) no element of N(⟨h⟩)
maps one class to the other. Write z = h^(2^(r−1)), the central involution of D, C(h, s) for
the centralizer of h and s in B_n, and G(h, s) for the set of Hamiltonian cycles with
stabilizer D on which h is the minimal rotation.

## Approach and results

**1. Reformulation (proved).** Let (h, s) be as above with s of type A.

(a) C(h, s) acts on G(h, s), and the stabilizer of every cycle is D ∩ C(h, s) = ⟨z⟩.

(b) Two cycles of G(h, s) in the same B_n-orbit are in the same C(h, s)-orbit: if gC = C′,
then gDg⁻¹ = D, ghg⁻¹ = h^(±1), and gsg⁻¹ = h^m s with m even (types are preserved), and an
element d ∈ D (a power of h, composed with s if ghg⁻¹ = h⁻¹) gives dg ∈ C(h, s) with dgC = C′.

(c) Every top-tier orbit meets G(h, s) for exactly one B_n-class of pairs (h, s) with s of type
A, since D acts transitively by conjugation on its pairs (minimal rotation, type-A reflection).

Hence the number of top-tier orbits belonging to the class of (h, s) is
O(h, s) = 2 |G(h, s)| / |C(h, s)|, and O_max(n) = Σ O(h, s) over the classes with s of type A.
So **O_max(n) is even if |C(h, s)| divides |G(h, s)| for every such class**, and this
divisibility is equivalent to the evenness of each O(h, s). The divisibility is not implied by
(a), which gives only |C(h, s)|/2 | |G(h, s)|. For n = 8, 9, 10 the per-class contributions
printed in `experiments/2026-12-06-general-quotients/high_order_results.txt` are integers and
sum to O_max(n) over all classes, as the values |G(h, s)| / |C(h, s)| do here; that they are the
same quantity was not re-derived (n = 8 is a power of 2, where (b) needs another argument).

**2. Independent recount for n = 5, 6, 7 (computation).** A new program
(`experiments/2026-12-08-top-tier-evenness/toptier.py`, no code shared with the earlier
counters) enumerates G(h, s) for every class and counts B_n-orbits by canonical transition
words. It gives O_max = 2, 20, 1326, in agreement with R2 and with
`2026-12-06-dihedral-check`, and in every class the number of orbits equals
2 |G(h, s)| / |C(h, s)| with |G(h, s)| / |C(h, s)| = 1 (n = 5); 7, 3 (n = 6);
60, 112, 219, 28, 104, 140 (n = 7). Odd ratios occur, so O(h, s) is often divisible by 2
and not by 4.

**3. No pairing by symmetries (computation, n = 6).** A cycle of G(h, s) is determined by a
path c_0, …, c_(K−1), K = N/2^(r+1), that meets each D-orbit once, with s(c_0) adjacent to c_0
and hs(c_(K−1)) adjacent to c_(K−1) (each cycle gives 2 such paths). For n = 6, the elements
g ∈ B_n with g(Paths) = Paths are exactly the elements of C(h, s), and no g ∈ B_n maps the
reversed paths onto Paths. So for n = 6 no element of B_n, with or without reversal of the
path, induces a fixed-point-free involution on the orbits; a proof must use an operation that
is not induced by an automorphism of Q_n. (For n = 5, K = 2 and such maps exist.) This extends
the earlier check, recorded in `metadata.yaml`, that no larger quotient automorphism pairs the
orbits of Q_6 of type (4−)(2−).

**4. A parity identity from Pósa rotations (proved, with one computational hypothesis).** Let
T be the set of paths c_0, …, c_(K−1) meeting each D-orbit once with s(c_0) adjacent to c_0
(no condition at the end), and N_s = {g ∈ B_n : gs = sg, g⟨h⟩g⁻¹ = ⟨h⟩}. For the end w of
P ∈ T, let λ_A(w), λ_B(w), λ_rot(w) be the numbers of type-A reflections, type-B reflections
and non-trivial rotations d ∈ D with d(w) adjacent to w. A Pósa rotation at the end (add the
edge from w to a neighbour u = d(c_j), j < K − 1, u ≠ c_(K−2), and continue with
d⁻¹(c_(K−2)), …, d⁻¹(c_(j+1)) reversed) is a symmetric relation on T, and P has exactly
n − 1 − λ_A(w) − λ_B(w) − λ_rot(w) rotations. N_s normalizes D, so it acts on T and commutes
with rotations. If N_s acts freely on T (checked by computation for n = 5, 6, 7; not proved),
the handshake lemma on the quotient graph gives, with sums over N_s-orbits of T,

  O_D = Σ λ_B ≡ (n − 1)·|T/N_s| + Σ λ_A + Σ λ_rot + F  (mod 2),

where O_D is the number of top-tier orbits with stabilizer conjugate to D (a sum of values
O(h′, s′) from point 1, and O_max(n) is the sum of the O_D), and F is the number of edge orbits
whose edge is reversed by an element of N_s. The equality O_D = Σ λ_B holds because closing P
with a type-B reflection r at w yields a top-tier cycle with stabilizer D, each cycle arises
from 4 pairs (P, r) (the endpoints of its two s-fixed edges), and [N(D) : N_s] = 2^(r−1)
(Theorem R12(4)). The identity was checked in every class for n = 5, 6, 7.

## Where it fails

The identity in point 4 transfers the question to other parities, none of which could be
controlled:

- Σ λ_A counts pairs (P, r′) with a type-A reflection r′ at the end; their closures are
  2-factors with a smaller dihedral symmetry. The involution (P, r′ = h^(2k) s) ↦
  (h^(−k) reversed P, h^(−2k) s) acts on these pairs and commutes with N_s, but it has fixed
  N_s-orbits in every class computed (between 1 and 50), so Σ λ_A is not even for a formal
  reason. Fixed orbits are "palindromic" paths, mapped to their reverse by an element of N(D).
- F is non-zero for n = 5 and n = 7.
- For even n, the parity of |T/N_s| enters, and no argument for it was found.
- The freeness of the action of N_s on T was not proved.

The demonstrated obstruction is point 3 (for n = 6): no symmetry of Q_n gives the pairing. The
failure of point 4 is a step that could not be completed, not a demonstrated obstruction.

## What was learned

- A sufficient condition, stronger than the question, is |C(h, s)| | |G(h, s)| in every class
  (equivalent to the evenness of every class contribution, not only of their sum). For n = 6,
  proving it needs an argument that does not come from an automorphism of Q_n.
- A possible continuation: the palindromic paths of point 4 are determined by their first half
  and an end condition, which suggests an induction on K that halves the path length. Tried in
  part in the second attempt below; no induction step was found.
- For n = 5, 6 the numbers λ_A, λ_B are constant over the vertices in every active class
  (computed), so every path of T can be closed. For n = 7 this holds only in the classes
  of (4−)(2−)(1+) and of the pair with h of type (4−)(1−)(1+)(1+) and
  s = (1, (0, 3, 2, 1, 4, 5, 6)); in the other classes some vertices have λ = 0 (values in
  `switch_n7.txt`; corrected in the second attempt, the first version of this record said the
  values were constant for n = 7 too). For r ≥ 4 the average of λ_B is below 1 (the
  reflections of type B have at least 2^(r−2) transpositions), so this simplification does not
  extend.

## Second attempt (same day): switching the start reflection

The researcher asked for one more attempt on the leftover terms of point 4. Computations are
modes `reversal` and `switch` of `toptier.py` (outputs `reversal_n*.txt`, `switch_n*.txt`).

**5. Reversing elements (computation, n = 5, 6, 7).** For every N_s-orbit of T and type-A
reflection h^k s (k even) at the end w with h^(−k/2)(reversed P) = gP for some g ∈ N_s, the
element φ = h^(k/2) g maps P to its reverse. In every such case (2; 10, 6; 40, 32, 50, 20, 48,
48 cases for the classes with s as in point 6 below, and 1; 10, 3; 24, 12, 50, 10, 24, 20 for
the other start), φ is an involution and ⟨h, s, φ⟩ has order 32 = 2|D| and acts freely on the
vertices. So a palindromic path is determined by its first half, a path in the quotient by a
free group of twice the order, which is what an induction would use. No statement about the
parity of these counts at the next level was found.

**6. A pairing by switching the start reflection (computation, n = 5, 6, 7).** For P ∈
Paths(h, s) let a(c_0) be the number of type-A reflections d with d(c_0) adjacent to c_0. If
a(c_0) = 2, close P with the other one, s2, instead of s (the pair (h s s2, s2) generates the
same D and h s s2 · s2 = hs, so the end condition is unchanged). The result is again a
Hamiltonian cycle with stabilizer D. In the quotient Q_n/D this changes only the semi-edge at
which the semi-path starts. The program records the induced map on B_n-orbits of cycles.

- If s is chosen so that its fixed flipped coordinate lies in the 4-cycle of h (s = (1, …) in
  the outputs), then a(c_0) = 2 for every path in the classes (4−)(1−) (n = 5), (4−)(1−)(1+)
  (n = 6), (4−)(2+)(1−), (4−)(1−)(1+)(1+), (4−)(1−)(1−)(1−) (n = 7). In each of these the map is
  well defined on orbits, is an involution and has no fixed orbit. It therefore pairs the
  orbits of the class (per class: 2; 6; 120, 224, 56, 208, 280 orbits).
- For the other start reflection, a(c_0) = 1 for every path, so the switch is not available.
- In the classes where h has a cycle of type (2−), namely (4−)(2−) (n = 6, 14 orbits) and
  (4−)(2−)(1+) (n = 7, 438 orbits), a(c_0) = 1 for both choices of start, and the
  corresponding count at the other end is 1 as well. The switch gives nothing there.

For n ≤ 7 this gives the evenness of every class without a (2−)-cycle by an explicit
involution, but its properties were verified only by computation. Two points were not proved in general: that a(c_0) is
even (or is 2) in these classes, and that the switch has no fixed orbit (a fixed orbit would
need an element of N(D) relating the two closures). For r ≥ 4 the number of type-A
reflections and the possible values of a(c_0) change, and nothing was computed.

**Block swap (failed).** Exchanging the first and second half of the transition word of a
cycle between two s-fixed edges (word operation in a scratch script, not kept) usually does
not give a Hamiltonian cycle. Where it does, it induces an involution on orbits, but one with
fixed orbits in every class for n = 7 (between 3 and 22) and for one of the two starts for
n = 5, 6. It is not the missing involution.

**7. Reduction in the (2−) classes to palindromic paths (proved, given point 4's hypothesis
and the computed values a = b = 1).** In the classes (4−)(2−) and (4−)(2−)(1+) every vertex w
has exactly one type-A reflection h^(2j) s and exactly one type-B reflection with d(w) adjacent
to w (computed). Then O_D = Σ λ_B = |T/N_s| by point 4. Define ι(P) = h^(−j)(reversed P) for
P ∈ T with end w and type-A reflection h^(2j) s at w. Since s h^(−j) = h^j s, the start
h^(−j)(w) of ι(P) is adjacent to its image under s, so ι(P) ∈ T. Also ι(ι(P)) = P, and
ι(gP) = g ι(P) for g ∈ N_s (if g h g⁻¹ = h^m then g h^(2j) s g⁻¹ = h^(2jm) s). ι(P) ≠ P because
h^(−j) cannot map c_0 to c_(K−1), which lies in another D-orbit. So ι is an involution on
T/N_s, and

  O_D ≡ number of N_s-orbits fixed by ι (mod 2).

These are the palindromic orbits of point 5 (10 for n = 6, 50 for n = 7, both even, equal to
the values in `exchange_n6.txt` and `exchange_n7.txt`). Each comes with an involution φ such
that ⟨D, φ⟩ is free of order 2|D|, so the question in these classes becomes the parity of a
count of half-length paths in the quotient by ⟨D, φ⟩. No argument for that parity was found,
and this is where the attempt stops.

## Third attempt (same day): a parity theorem for the quotient graphs

The researcher asked to continue with more effort. Programs: `parity.py` and `quotient.py` in
the experiment directory. Everything in this section is the work of the AI system and has not
been checked by the researcher. "Proved" below means that a complete argument is written
here; it does not mean a reviewed proof.

Notation. D = ⟨h, s⟩ is a maximal free dihedral group as in the Setting, K = 2^n/|D| =
2^(n−r−1), W = N(D)/D, and Γ = Q_n/D is the quotient multigraph: its vertices are the D-orbits
of vertices, and the edges at an orbit U are the n edges of Q_n at a fixed x ∈ U. An edge
{x, x ⊕ e_i} with d(x) = x ⊕ e_i for a reflection d ∈ D is a *semi-edge* of type A or B
according to the class of d; an edge with d(x) = x ⊕ e_i for a rotation d is a loop. M(U, V) is
the number of edges between U ≠ V, and λ_A(U), λ_B(U) are the numbers of semi-edges at U.

**8. Fixed-edge formula (proved in outline; totals confirmed for n = 5, …, 9).** A Hamiltonian cycle C with stabilizer D projects to a path
of Γ through all K vertices that starts with a semi-edge of one type and ends with a semi-edge
of the other type (the two classes of reflections of the dihedral action on C), and every such
"semi-path" lifts to exactly one D-invariant Hamiltonian cycle. Every D-invariant Hamiltonian
cycle has stabilizer exactly D, because D has the largest possible order. W acts freely on
these cycles. Hence, with H(U, V) the number of Hamiltonian paths of Γ from U to V counted with
edge multiplicities,

  O_D = (1/|W|) Σ_{U,V} λ_A(U) H(U, V) λ_B(V),

where O_D is the number of B_n-orbits of cycles whose stabilizer is conjugate to D, and
O_max(n) = Σ O_D over the B_n-conjugacy classes of such D. `quotient.py counts` evaluates this
and returns 2, 20, 1326, 22122320, 36777920 for n = 5, …, 9, in agreement with the known
values. (For n = 8 the class with h of type (4−)(4−) has to be included; it contributes
7387712.)

**9. Semi-edges (proved; counts confirmed by `quotient.py`).** A reflection g = (t, p) ∈ D
fixes an edge if and only if t has exactly one 1 on the fixed coordinates of p; the vertices of
the edges it fixes form an affine subspace of codimension m(g), the number of transpositions of
p. So Γ has 2^(n−m_A−2) semi-edges of type A and 2^(n−m_B−2) of type B, where m_A = m(s) and
m_B = m(hs).

**10. The quotient Laplacian squares to zero mod 2 (proved).** Let Ã be the K × K matrix with
Ã(U, V) = number of neighbours in V of a fixed vertex of U (so the diagonal counts loops and
semi-edges). Ã is the matrix of the adjacency operator A of Q_n on the D-invariant functions,
in the basis of orbit indicators; it is symmetric because all orbits have the same size. From
A² = nI + 2A_2 (A_2 the distance-2 adjacency) it follows that Ã² ≡ nI (mod 2). Let Γ_odd be the
simple graph on the same vertices in which U ≠ V are adjacent when M(U, V) is odd. Every row
of Ã sums to n, so E := Ã + nI (mod 2) is the Laplacian of Γ_odd over F_2, and
E² = Ã² + n²I ≡ 0. This uses only that D acts freely; it holds for every subgroup of B_n acting
freely on the vertices. Also H(U, V) ≡ (number of Hamiltonian U–V paths of Γ_odd) (mod 2).

**Theorem T (proof draft below; not reviewed).** Let G be a simple graph on K ≥ 5 vertices
with Laplacian L = D − A, and suppose L² ≡ 0 (mod 2). Then for any two distinct vertices u, v
the number of Hamiltonian paths of G from u to v is even.

The hypothesis says: two non-adjacent vertices have an even number of common neighbours, and
for adjacent vertices x, y the number of common neighbours is ≡ deg x + deg y (mod 2). The
4-cycle (K = 4) and the single edge (K = 2) satisfy the hypothesis and have odd counts.

*Proof.* All matrices are over F_2. Write Ham(u, v) for the number of Hamiltonian u–v paths.

(i) *Tree formula, any graph, K ≥ 3.* For Y ⊆ V let t(Y) be the number of spanning trees of G
in which every vertex outside Y is a leaf. A spanning tree T with set I(T) of non-leaves is
counted in t(Y) for exactly the Y ⊇ I(T). Summing over Y ⊆ V∖{u, v} gives
Σ_T [I(T) ⊆ V∖{u,v}] 2^(K−2−|I(T)|), which is congruent mod 2 to the number of spanning trees
whose leaves are exactly u and v, that is, to Ham(u, v). For ∅ ≠ Y ≠ V, removing the leaves
outside Y gives a spanning tree of G[Y], and each outside vertex w is attached to one of its
d_Y(w) neighbours in Y, so t(Y) = τ(G[Y]) Π_{w∉Y} d_Y(w), with τ the number of spanning trees.
t(∅) = 0. Hence

  Ham(u, v) ≡ Σ_{∅≠Y⊆V∖{u,v}} τ(G[Y]) Π_{w∉Y} d_Y(w)  (mod 2).

By the matrix-tree theorem τ(G[Y]) is odd exactly when the Laplacian of G[Y] has corank 1 over
F_2. (`parity.py tree`: the formula agrees with a direct count on 200 random graphs.)

(ii) *Which Y contribute.* Let J = I + L, so J is symmetric, J² = I and J·1 = 1. Let
∅ ≠ Y ≠ V, Z = V∖Y, and suppose t(Y) is odd. Then (L 1_Y)_w = d_Y(w) = 1 for w ∈ Z. Put
a = (L 1_Y)|_Y, so a_w ≡ d_Z(w) and the Laplacian of G[Y] is L[Y] + diag(a). The Y-rows of
L(L 1_Y) = 0 read L[Y] a + L[Y,Z] 1_Z = 0, and L[Y,Z] 1_Z = a, so (L[Y] + diag(a)) a = a + a = 0.
Since τ(G[Y]) is odd, a ∈ {0, 1_Y}. The Z-rows read L[Z,Y] a = L[Z] 1_Z = 1_Z ≠ 0, so a = 1_Y.
Hence L 1_Y = 1 (the all-ones vector), and the Laplacian of G[Y] is L[Y] + I = J[Y].
Conversely, if L 1_Y = 1 and J[Y] has corank 1, then t(Y) is odd. So

  Ham(u, v) ≡ #{ Y ⊆ V∖{u,v} : L 1_Y = 1, corank J[Y] = 1 }  (mod 2).

(iii) *Passing to the complement.* If J[Y] x = 0 then J(x, 0) = (0, z) with z = J[Z,Y] x, and
J² = I gives J[Z] z = 0 and x = J[Y,Z] z. So x ↦ z is an isomorphism ker J[Y] → ker J[Z], and
corank J[Y] = corank J[Z]. Also L 1_Z = L 1 + L 1_Y = 1. So the count in (ii) equals the number
of Z ∋ u, v with L 1_Z = 1 and corank J[Z] = 1. For such Z, the kernel of N = J[Z] contains
1_Z, and corank N = 1 if and only if det J[Z∖{u}] = 1: if ker N = ⟨1_Z⟩ and J[Z∖u] y = 0, then
N(y, 0) = c e_u, and e_u ∉ im N = (ker N)^⊥, so c = 0 and y = 0; the converse is clear.

(iv) *Parametrization.* If 1 ∉ im L, the count is 0. (This is the case whenever K is odd:
1 = L z_0 gives K ≡ 1ᵀ L z_0 = 0.) Otherwise fix z_0 with L z_0 = 1 and let C = ker L, of
dimension K − ρ, ρ = rank L ≤ K/2. The sets Z in (iii) are z_0 + k, k ∈ C, with the two affine
conditions Z_u = Z_v = 1; they form an affine subspace 𝒜 of C that is empty or of dimension
d ≥ K − ρ − 2. So Ham(u, v) ≡ Σ_{k∈𝒜} P(k) with P(k) = det J[z_0 + e_u + k].

(v) *P is a polynomial of degree ≤ ⌊ρ/2⌋ on C.* For X ⊆ V let D_X = diag(1_X). The matrix
I + L D_X has the columns of J in the positions of X and unit columns elsewhere, so
det J[X] = det(I + L D_X). Write L = U S Uᵀ with U of size K × ρ and full column rank and S
symmetric invertible of size ρ. Then det(I + U S Uᵀ D_X) = det(I + S Uᵀ D_X U) = det(S⁻¹ + G_X),
where G_X = Σ_{a∈X} u_a u_aᵀ and u_a is row a of U. G_X is additive in X, so
P(k) = det(T + G_k) with T = S⁻¹ + G_{z_0+e_u} symmetric. For k ∈ C we have Uᵀk = 0, hence
(G_k)_ii = Σ_{a∈k} u_{a,i} = 0: G_k is symmetric with zero diagonal, and its entries
g_ij(k) are linear in k. The determinant of a symmetric matrix M over F_2 is the sum over
involutions σ of Π_{σ(i)=i} M_ii Π_{2-cycles (i j)} M_ij (the other permutations cancel with
their inverses; M_ij² = M_ij), so

  P(k) = Σ_{matchings μ of {1..ρ}} Π_{i unmatched} T_ii Π_{ij∈μ} (T_ij + g_ij(k)),

a polynomial of degree at most ⌊ρ/2⌋ in k.

(vi) *Conclusion.* A polynomial function of degree < d on an affine F_2-space of dimension d
sums to 0. So Ham(u, v) is even whenever ⌊ρ/2⌋ < K − ρ − 2. With ρ ≤ K/2 this holds for all
K ≥ 9, for K = 7, for K = 8 with ρ ≤ 3 and for K = 6 with ρ ≤ 2; K = 5 is odd and covered by
(iv). The two remaining cases, (K, ρ) = (6, 3) and (8, 4), are finite: L = U S Uᵀ where the
columns of U span a self-dual code. `parity.py small` enumerates all of them (15 codes × 28
matrices S = 420 for K = 6, 135 × 448 = 60480 for K = 8) and finds no odd count. ∎

The case (8, 4) therefore rests on a computation. `parity.py steps` checks the formula of
(iv) against a direct count for random L with K = 8, 10, and the degree bound of (v) for
K up to 18; in these samples the degree was at most ⌊ρ/2⌋ − 1 when ρ = K/2, which would remove
the need for the computation at K = 8, but this was not proved.

**Lemma A (proved, given the Amitsur–Levitzki theorem; found first, now superseded for the
present purpose).** Let E be a symmetric K × K matrix over F_2 of rank ρ and G the graph of its
off-diagonal part. If K − 2 ≥ 2ρ, then Ham(u, v) is even for all u ≠ v. Proof: with
E = U S Uᵀ and M_a = u_a u_aᵀ S, the count Ham(u, v) is u_uᵀ S (Σ_π M_{π(1)} ⋯ M_{π(m)}) u_v
over the orderings π of the m = K − 2 inner vertices, which over F_2 is the standard polynomial
s_m evaluated at ρ × ρ matrices, and s_m vanishes on ρ × ρ matrices for m ≥ 2ρ. No condition
E² = 0 is needed. `parity.py al` shows the threshold is sharp in small cases. Among the
quotients Γ computed, only those of n = 9 and the class (4−)(4−) of n = 8 have rank below K/2
(rank 6, K = 16); all the others have rank exactly K/2 (6 ≤ n ≤ 13), which is why Theorem T
was needed.

**11. Consequence for the orbit count (proved, given Theorem T).** For n ≥ 7 we have K ≥ 8, so
by point 10 and Theorem T every H(U, V), U ≠ V, is even. Let W_2 be a Sylow 2-subgroup of W.
If W_2 acts freely on the semi-edges of type A, then |W_2|-orbits of cycles correspond to
semi-paths starting at one representative semi-edge per W_2-orbit, so
[W : W_2] · O_D = Σ_e Σ_V H(U_e, V) λ_B(V) over these representatives, which is even; hence
O_D is even. The same holds with A and B exchanged.

`quotient.py classes` computes N(D) and the stabilizers (one line per conjugacy class of D):

| n | classes with odd stabilizers on type-A or type-B semi-edges | classes with a stabilizer of even order on both |
|---|---|---|
| 7 | (4−)(2−)(1+) | the other 5 |
| 8 | (4−)(4−) | the other 10 |
| 9 | (8−)(1−), the only class | none |
| 10 | (8−)(1−)(1+) and (8−)(2−), the only classes | none |
| 11 | (8−)(2−)(1+) | the other 5 |
| 12 | (8−)(4−) | the other 10 |
| 13 | (8−)(4−)(1+) | the other 24 |

So Theorem T and point 11 give the evenness of O_max(9) and O_max(10) from the structure of
the quotients (K = 16 and 32) and the computed freeness, without enumerating cycles. These
values were already known to be even from Computations R8 and R13. For general n the argument
does not apply: classes with stabilizers of even order exist for n = 7, 8, 11, 12, 13.

**Where it stops.** In the remaining classes the stabilizer of a semi-edge e in W_2 is
non-trivial (on type A its order is 2 for n ≤ 12 and reaches 8 for n = 13), and the argument needs
Σ_V H(U_e, V) λ_B(V) ≡ 0 modulo 2|Stab(e)|, that is, information modulo 4 or more. The
stabilizing elements seen are transpositions of two coordinates on which D acts in the same
way ("twin" coordinates, for example two fixed coordinates of h with the same sign). Theorem T
gives only parity.

- Observation (computed, `quotient_counts_n7.txt`, `quotient_counts_n8.txt`): in every class
  with a stabilizer of even order for n = 7 and n = 8, every H(U, V) is divisible by 4. In the
  classes with free action the minimum 2-adic valuation is 1 for (4−)(2−)(1+), and 4 for
  (4−)(4−) and for n = 9.
- With two twin coordinates on which D acts trivially, Γ is a Cartesian product Γ′ □ C_4, and
  the transposition fixes two opposite levels of the C_4. A Hamiltonian path can be cut into
  its parts on the two other levels, and swapping the levels on a connected group of these
  parts gives another Hamiltonian path. This would give a factor 4 for paths with at least
  two such groups; the paths with a single group remain. This idea was not checked by
  computation and is speculative.
- The tree formula of step (i) is an identity over the integers with signs
  (Ham(u, v) = Σ_Y (−1)^(K−2−|Y|) t(Y)), so a statement modulo 4 would need t(Y) modulo 4, for
  which no method was found.

**Status of the pieces.** Points 8–10, Lemma A and Theorem T: proofs written by the AI system
in this session, checked numerically as described, not reviewed by a person; Theorem T uses a
computation for (K, ρ) = (8, 4). Novelty of Theorem T: not assessed; a brief web search (see
the research log) found no such statement. Point 11 and the table: proved given Theorem T and
the computed stabilizers. The target (evenness for all n ≥ 5) remains open.

## References

- Experiment: [`experiments/2026-12-08-top-tier-evenness/`](../experiments/2026-12-08-top-tier-evenness/).
- Theorem R1, Theorem R12(4), Computations R2, R8, R13 (`results.md`).
- A. G. Thomason, Hamiltonian cycles and uniquely edge colourable graphs, *Ann. Discrete Math.*
  3 (1978), 259–268 (the exchange-graph parity argument adapted in point 4; reference checked
  against the bibliography of arXiv:1812.05650, not against the original).
- A. S. Amitsur, J. Levitzki, Minimal identities for algebras, *Proc. Amer. Math. Soc.* 1
  (1950), 449–463, doi:10.1090/S0002-9939-1950-0036751-9 (used in Lemma A; bibliographic data
  checked on the AMS page, the theorem is quoted in its standard form and the paper was not
  read).
- Related technique, not used: A. Björklund, P. Kaski, I. Koutis, Directed Hamiltonicity and
  out-branchings via generalized Laplacians, arXiv:1607.04002 (abstract page read only:
  Hamiltonian cycles counted through determinants of Laplacian-like matrices). A paper titled
  "Parity results on connected f-factors" (listed under K. A. Berman, *Discrete Math.*, 1986)
  appears to treat parities of spanning trees with prescribed degrees; its bibliographic data
  and content could not be verified from here.
