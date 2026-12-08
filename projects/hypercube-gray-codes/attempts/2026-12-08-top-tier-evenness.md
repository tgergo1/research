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
  open: these need a statement modulo 4. A fourth attempt (last section) corrects point 11 (one
  class of n = 8 was claimed without justification), reduces the parity of each class count to
  the odd part of the quotient graph, which settles further classes (all of n = 7; 6 of 11 for
  n = 8; 2 of 6, 3 of 11, 3 of 25 for n = 11, 12, 13), and states the missing statement
  modulo 4 as a conjecture with numerical evidence. No proof for all n. A follow-up
  found counterexamples to that conjecture in the form first stated (symmetries that move
  only four vertices), states a corrected form and a form for 2-groups, both supported by
  sampling only, and lists further approaches. A revision of the proof of Theorem T, with two
  arguments of the researcher, removes its two computational cases. Exhaustive searches (the
  researcher's, reproduced and extended) confirm the corrected conjecture for all graphs on
  at most 12 vertices (last sections).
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

**Theorem T (proof draft below, revised on 2026-12-08, see the last section; not reviewed).** Let G be a simple graph on K ≥ 5 vertices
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

*The bound improves to ⌊(ρ−1)/2⌋* (argument of the researcher, from the review of 2026-12-08, see the
last section). Since S is invertible and Uᵀ is onto, im L = im U and ker L = ker Uᵀ. In the
case at hand 1 ∈ im L, so there is q ≠ 0 with U q = 1. For k ∈ C,

  G_k q = Uᵀ diag(k) U q = Uᵀ diag(k) 1 = Uᵀ k = 0,

so q is a common kernel vector of all G_k, k ∈ C. Let B be an invertible ρ × ρ matrix with
last column q. Then G′_k = Bᵀ G_k B is again symmetric with zero diagonal (its diagonal
entries are bᵀ G_k b = 0 for the columns b of B) and with entries linear in k, its last row
and column vanish, and P(k) = det(T + G_k) = det(BᵀTB + G′_k) because det B = 1. In the
matching expansion of the right-hand side every pair containing the index ρ has a constant
weight, so the degree of each term is at most the number of pairs among the first ρ − 1
indices: deg P ≤ ⌊(ρ−1)/2⌋.

(vi) *Conclusion.* A polynomial function of degree < d on an affine F_2-space of dimension d
sums to 0. So Ham(u, v) is even whenever ⌊(ρ−1)/2⌋ < K − ρ − 2. By (iv) only even K with
1 ∈ im L remain, and ρ ≤ K/2. For K ≥ 8 we have ⌊(ρ−1)/2⌋ ≤ (K−2)/4 < K/2 − 2 ≤ K − ρ − 2.
For K = 6 the inequality holds for ρ ≤ 2 and fails only for ρ = 3.

*The case (K, ρ) = (6, 3)* (argument of the researcher, same review). Here im L ⊆ ker L have the
same dimension 3, and ker L = (im L)^⊥ because L is symmetric, so C = im L is a self-dual
code of length 6. All its words have even weight and 1 ∈ C; the six other words are three of
weight 2 and their complements. Two different words of weight 2 are orthogonal, so their
supports are disjoint: C is spanned by the indicators of three disjoint pairs {a, a′}, and
every word of C is constant on each pair. The columns of L lie in C, hence, L being
symmetric, the rows a and a′ of L are equal: a and a′ have the same neighbours among the
other four vertices, and the transposition (a a′) is an automorphism of G. Given u ≠ v, one
of the three pairs contains neither. Its transposition fixes u and v and maps Hamiltonian
u–v paths to Hamiltonian u–v paths; it fixes none of them, since a and a′ occupy different
positions on a path. So Ham(u, v) is even. ∎

The proof contains no computational case. Until this revision the cases (6, 3) and (8, 4)
were settled by enumeration; that enumeration is kept as an independent check (`parity.py
small`: L = U S Uᵀ with the columns of U spanning a self-dual code, 15 codes × 28 matrices
S = 420 for K = 6, 135 × 448 = 60480 for K = 8, no odd count; all 420 graphs for K = 6 consist
of three twin pairs, and 47040 of the 60480 for K = 8 of four). `parity.py steps` checks the
formula of (iv) against a direct count for random L with K = 6, 8, 10, and the degree bound
of (v) for K up to 18.

*Remark (rank K/2, ρ odd; AI system, same status as the proof).* If ρ = K/2, then
C = ker L = im U, so every k ∈ C has the form U q_k, and G_k q_k = Uᵀ diag(k) k = Uᵀ k = 0.
Also Uᵀ U = 0 (im U ⊆ ker Uᵀ), so G_k = 0 for k ∈ {0, 1}, and for the other k the vectors q
and q_k are independent. Hence the block G″_k of G′_k on the first ρ − 1 indices is singular
for every k ∈ C. If ρ ≥ 3 is odd, the part of the matching expansion of degree (ρ−1)/2 is
(BᵀTB)_ρρ · Pf(G″_k), which therefore vanishes as a function on C, and P agrees on 𝒜 with a
polynomial of degree at most (ρ−3)/2. For (K, ρ) = (6, 3) this gives degree 0 < 1 ≤ d, a
second proof of that case, by the method of (v) alone. The bound (ρ−3)/2 is asserted in
`parity.py steps` for the sampled matrices with ρ = K/2 odd (K = 6, 10, 14, 18).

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

**11. Consequence for the orbit count (proved, given Theorem T; hypothesis added on
2026-12-08 in the fourth attempt, see point 12).** For n ≥ 7 we have K ≥ 8, so
by point 10 and Theorem T every H(U, V), U ≠ V, is even. Assume that no element of N(D)
exchanges the two classes of reflections of D, so that W maps semi-edges of type A to
semi-edges of type A. Let W_2 be a Sylow 2-subgroup of W.
If W_2 acts freely on the semi-edges of type A, then |W_2|-orbits of cycles correspond to
semi-paths starting at one representative semi-edge per W_2-orbit, so
[W : W_2] · O_D = Σ_e Σ_V H(U_e, V) λ_B(V) over these representatives, which is even; hence
O_D is even. The same holds with A and B exchanged.

`quotient.py classes` computes N(D) and the stabilizers (one line per conjugacy class of D):

| n | classes with odd stabilizers on type-A or type-B semi-edges | classes with a stabilizer of even order on both |
|---|---|---|
| 7 | (4−)(2−)(1+) | the other 5 |
| 8 | none to which point 11 applies: (4−)(4−) has odd stabilizers, but an element of N(D) exchanges the reflection classes (point 12) | the other 10 |
| 9 | (8−)(1−), the only class | none |
| 10 | (8−)(1−)(1+) and (8−)(2−), the only classes | none |
| 11 | (8−)(2−)(1+) | the other 5 |
| 12 | (8−)(4−) | the other 10 |
| 13 | (8−)(4−)(1+) | the other 24 |

So Theorem T and point 11 give the evenness of O_max(9) and O_max(10) from the structure of
the quotients (K = 16 and 32) and the computed freeness, without enumerating cycles. These
values were already known to be even from Computations R8 and R13. For general n the argument
does not apply: classes with stabilizers of even order exist for n = 7, 8, 11, 12, 13.
(The first version of this table listed (4−)(4−) for n = 8 as settled; see point 12.)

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
in this session, checked numerically as described, not reviewed by a person; in its first form
the proof of Theorem T used a computation for (K, ρ) = (6, 3) and (8, 4), which the revision of
2026-12-08 (last section) removes. Novelty of Theorem T: not assessed; a brief web search (see
the research log) found no such statement. Point 11 and the table: proved given Theorem T and
the computed stabilizers. The target (evenness for all n ≥ 5) remains open.

## Fourth attempt (same day): reduction to the odd part of Γ, and a correction

Notation. W⁺ ⊆ W is the subgroup of the classes of those g ∈ N(D) with g s g⁻¹ ∈ ⟨h²⟩ s (they
preserve the two classes of reflections of D, hence the types of the semi-edges). W_0 is the
kernel of the action of W on the vertices of Γ. Γ_odd is the simple graph on the vertices of Γ
with U ~ V when M(U, V) is odd; A_odd and B_odd are the sets of vertices with λ_A odd and with
λ_B odd. A *vertex path* is a sequence π = (π_1, …, π_K) of all vertices of Γ with
M(π_i, π_{i+1}) > 0; its weight w(π) = λ_A(π_1) · Π M(π_i, π_{i+1}) · λ_B(π_K) is the number
of semi-paths from a type-A to a type-B semi-edge over π. By point 8,
T := Σ_π w(π) = Σ λ_A(U) H(U, V) λ_B(V) = |W| · O_D.

**12. Correction to point 11.** The third attempt used point 11 without the hypothesis that W
preserves the types of the semi-edges. An element of N(D) that exchanges the classes of s and
hs maps a semi-path from e to f to a semi-path from g(f) to g(e); W_2 then does not act on
the type-A semi-edges, the count gives [W : W_2] · O_D = ½ Σ_e N(e) over representatives e of
the orbits of W_2 ∩ W⁺ on the type-A semi-edges (N(e) = number of semi-paths starting with
e), and the evenness of the N(e) gives no information on the parity of O_D.
`oddpart.py` computes W⁺: W⁺ = W in every class for n = 6, …, 13 except the class (4−)(4−) of
n = 8, where |W| = 8 and |W⁺| = 4. The claim of the third attempt for that class is
withdrawn; its count 7387712 is even by computation only. The claims for n = 9, 10 and for
the classes (4−)(2−)(1+), (8−)(2−)(1+), (8−)(4−), (8−)(4−)(1+) are not affected.

**13. Reduction to the odd part (proof draft by the AI system, not reviewed; consistent with
the counts for n = 6, …, 9).** Assume W⁺ = W. Let W_2 be a Sylow 2-subgroup of W,
W_{0,2} = W_0 ∩ W_2 and k_0 = v_2(|W_0|).

(a) W_2 acts on the vertex paths through W_2/W_{0,2}, and this action is free: an element that
fixes a sequence of all vertices fixes every vertex. (Here W⁺ = W is used: the direction of a
path is preserved.) The weight is constant on orbits. W_{0,2} maps the semi-paths over π to
semi-paths over π and acts freely on them, because W acts freely on the D-invariant cycles
(point 8). Hence |W_{0,2}| divides w(π), and

  [W : W_2] · O_D = T / |W_2| = Σ w(π) / |W_{0,2}|  over the orbits of vertex paths.

So O_D ≡ (number of orbits of vertex paths π with v_2(w(π)) = k_0) (mod 2).

(b) If Γ_odd has c connected components, a vertex path uses at least c − 1 edges of even
multiplicity, so v_2(w(π)) ≥ (c − 1) + [A_odd = ∅] + [B_odd = ∅] for every π. If this number
exceeds k_0, then O_D is even. Theorem T is not needed here.

(c) If |W_0| is odd, the vertex paths of odd weight are exactly the Hamiltonian paths of
Γ_odd from a vertex of A_odd to a vertex of B_odd. With
T_odd = Σ_{U ∈ A_odd, V ∈ B_odd} Ham_{Γ_odd}(U, V) this gives

  O_D ≡ T_odd / |W_2| = Σ Ham_{Γ_odd}(U, V) / |S_{UV}|  (mod 2),

the last sum over representatives (U, V) of the W_2-orbits on A_odd × B_odd, where S_{UV} is
the pointwise stabilizer of {U, V} in W_2 (it acts freely on the Hamiltonian paths from U to
V). By point 10, E is the Laplacian of Γ_odd over F_2. Hence, for K ≥ 5: if no element of
even order of the image of W in Sym(V(Γ)) fixes a vertex of A_odd and a vertex of B_odd, then
all S_{UV} are trivial and O_D is even by Theorem T. In general O_D is even if
Ham_{Γ_odd}(U, V) ≡ 0 (mod 2|S_{UV}|) for all pairs.

So for |W_0| odd the parity of O_D depends only on Γ_odd, A_odd, B_odd and the action of W.

`oddpart.py` evaluates these criteria (one verdict per class; outputs `oddpart_check_n6.txt`
… `oddpart_check_n9.txt`, `oddpart_classes_n10.txt` … `oddpart_classes_n13.txt`):

| n | classes | point 11 and Theorem T | point 13(b) | point 13(c) and Theorem T | not covered (W⁺ ≠ W) | open |
|---|---|---|---|---|---|---|
| 6 | 2 | 0 | 1 | 0 | 0 | 1 (K = 4, Theorem T does not apply) |
| 7 | 6 | 1 | 5 | 0 | 0 | 0 |
| 8 | 11 | 0 | 5 | 1: (4−)(1−)(1−)(2−) | 1: (4−)(4−) | 4: (4−)(1+)(1+)(2−) twice, (4−)(2+)(2−) twice |
| 9 | 1 | 1 | 0 | 0 | 0 | 0 |
| 10 | 2 | 2 | 0 | 0 | 0 | 0 |
| 11 | 6 | 1 | 0 | 1: (8−)(1−)(1−)(1−) | 0 | 4 |
| 12 | 11 | 1 | 0 | 2: (8−)(1+)(1−)(1−)(1−), (8−)(1−)(1−)(2−) | 0 | 8 |
| 13 | 25 | 1 | 0 | 2: (8−)(1+)(1−)(1−)(2−), (8−)(1−)(2−)(2−) | 0 | 22 |

- The classes of point 13(b) all have |W_0| = 2, A_odd = ∅ and Γ_odd with two components;
  they occur for n ≤ 8 only (for n = 9, …, 13, W_0 is trivial in every class). With point 11
  for the class (4−)(2−)(1+) this gives the evenness of O_max(7) = 1326 from the structure of
  the quotients, as for n = 9 and n = 10. (All three values were known to be even.)
- `oddpart.py check` (n = 6, …, 9; path counts modulo 2^64): T ≡ 0 and T_odd ≡ 0 modulo
  2|W_2| in all 20 classes, as point 13 requires where it applies.
- In the four open classes of n = 8 the pairs (U, V) with a stabilizer of order 2 have
  Ham_{Γ_odd}(U, V) ≡ 0 (mod 4) (minimum 2-adic valuation 2), which is what point 13(c) needs.

**Conjecture F (numerical evidence only; not proved; refuted in this form later the same
day, see the follow-up section: it fails when τ moves exactly four vertices).** Let G be a simple graph on K ≥ 10
vertices whose Laplacian L satisfies L² ≡ 0 (mod 2), let τ ≠ 1 be an automorphism of G of
order 2, and let u ≠ v be vertices fixed by τ. Then the number of Hamiltonian paths from u to
v is divisible by 4. (Equivalently, the number of τ-orbits of these paths is even; τ acts
freely on them, since a path with fixed ends that is mapped to itself is fixed pointwise.)

- Evidence (`fixedpairs.py`, `fixedpairs.txt`): no exception among 1400 sampled τ-invariant
  graphs with L² = 0 for K = 10, 12, 14 (2, 4 or 6 fixed vertices; all ranks up to K/2, many
  of the samples have low rank). For K = 8 the statement is false: 12 of 300 sampled graphs
  with 4 fixed vertices have a count ≡ 2 (mod 4), and in Q_3 there are 6 Hamiltonian paths
  between two antipodal vertices, which are fixed by a transposition of coordinates. So a
  proof has to use K ≥ 10 and cannot be a formal consequence of L² = 0 and the symmetry.
- If Conjecture F holds, point 13(c) gives the evenness of O_D in every class with W⁺ = W,
  |W_0| odd and pair stabilizers of 2-part at most 2: the four open classes of n = 8 and of
  n = 11, the eight of n = 12, and 11 of the 22 of n = 13. The other 11 open classes of n = 13
  have pair stabilizers of 2-part 4 or 8 and would need the analogous statement for a 2-group
  S of automorphisms fixing u and v (divisibility by 2|S|); this was not tested, because the
  random generator did not produce graphs of high rank with a symmetry group of order 4.
- Even with Conjecture F and its analogue, the target for all n would need a proof, for
  general n, of the structural facts that are here computed class by class (W⁺ = W or a
  treatment of the classes with W⁺ ≠ W, the order of W_0, the classes with |W_0| even).

**What was tried for the statement modulo 4, and why it did not work.**

- *Counting on the affine space of step (iv).* The parity argument of Theorem T sums a
  polynomial of degree ≤ ⌊ρ/2⌋ over an affine space of dimension ≥ K − ρ − 2. Summing over
  the free τ-orbits instead (or a divisibility of the number of points by 4, in the manner of
  Ax's theorem) needs roughly K − ρ − 2 > 2⌊ρ/2⌋, that is, rank ρ below about K/2 − 1. In
  the quotient graphs the rank is K/2 for n ≥ 10. No argument was found at rank K/2.
- *Integer weights with L_w² ≡ 0 (mod 4).* By point 13 the counts modulo 2|S| depend only on
  Γ_odd, so the multiplicities could be replaced by other integer weights of the same parity.
  The diagonal of L_w² is d_w(u)² + Σ_v w(u,v)² ≡ [d odd] + d (mod 4) for a vertex of degree d
  in Γ_odd, so L_w² ≡ 0 (mod 4) forces every degree to be ≡ 0 or 3 (mod 4). The degrees of
  Γ_odd include 6 or 10 in all six classes of n = 11 (`oddpart_classes_n11.txt`).
- *Swapping parts of a path.* When D acts trivially on two twin coordinates, the parts of a
  Hamiltonian path outside the fixed levels can be swapped in groups whose vertex sets are
  closed under τ; this gives a second involution only for paths with at least two such
  groups, and the paths with one group remain (the idea noted in the third attempt).
- *The fixed subgraph.* L preserves the space of τ-invariant vectors and its subspace spanned
  by the vectors e_x + e_{τx}; on the quotient it induces the Laplacian of the subgraph G[F]
  induced on the fixed vertices (a fixed vertex has an even number of moved neighbours). So
  the Laplacian of G[F] also squares to zero mod 2 (proved by this remark). No use of this
  was found.
- *The tree formula modulo 4.* Grouping the pairs (tree, set of marked leaves) of step (i)
  into τ-orbits only gives back identities that hold trivially by the symmetry.

**Status of the fourth attempt.** Point 12 is a correction. Point 13 is a proof draft by the
AI system, not reviewed by a person; it relies on point 8 and, in (c), on Theorem T, which is
itself an unreviewed draft. The table rests on the normalizers and actions computed by
`oddpart.py` (and on the enumeration of the groups D in `quotient.py`, which is not proved
complete). Conjecture F is supported by sampling only. The target (evenness of O_max(n) for
all n ≥ 5) remains open; the request to complete the proof was not met.

## Follow-up (same day): literature, a counterexample to Conjecture F, and further approaches

The researcher asked for a check of recent work and for new ideas. Nothing in this section is
a proof of the target.

**14. Literature (web search, 2026-12-08; abstract pages and one HTML full text read through
an automated summary, not the papers themselves).**

- A. Björklund, T. Husfeldt, The parity of directed Hamiltonian cycles, arXiv:1301.7250
  (FOCS 2013). According to the summary of the ar5iv text, their Theorem 3 expresses the
  number of Hamiltonian cycles of a digraph modulo K, for every K ≥ 2, through local
  out-degrees d_v(X): (1/K) Σ (−1)^{|V∖Z|} Π_{z∈Z} d_z(V∖Z) Π_k Π_{y∈Y_k} d_y(Y_k) over the
  partitions (Z, Y_1, …, Y_K) of V. The exact statement was not checked against the paper. The
  identity behind it is easy to verify (verified here): expanding the products into choices of
  one out-neighbour per vertex, all terms cancel except the cycle covers with Z = ∅, which
  are counted K^(number of cycles) times; so the sum is (−1)^{|V|} Σ K^{c} over the cycle
  covers. With K = 4 this is a formula for path counts modulo 4. Not yet exploited.
- V. Arvind, S. Chakraborty, S. Datta, A. Khan, Fast exact algorithms via the Matrix Tree
  Theorem, arXiv:2512.08600. According to the summary, their equation (5) is
  #HamPaths(G, s, t) = 2^{−n} Σ_{x ∈ {±1}^n} x_s x_t det(L_x^{(s)}), where L_x is the Laplacian
  with edge weights x_u x_v. (The same sieve as step (i) of Theorem T, in a symmetric form:
  det(L_x^{(s)}) = det((L − 2Δ_X)^{(s)}), Δ_X the diagonal matrix of the numbers of neighbours
  across the cut X = {x = 1}; remark made here, not checked further.)
- A. Björklund, P. Kaski, I. Koutis, arXiv:1607.04002 (already listed): counts Hamiltonian
  cycles modulo prime powers p^k with k growing with n, by an algorithm.
- H. Li, arXiv:2609.11982, and T. Koana, S. Kumabe, arXiv:2609.39062 (2026): algorithms for the
  parity of directed Hamiltonian cycles and for directed Hamiltonicity, building on the two
  papers above. Abstracts only; no structural parity theorem is stated there.
- J. Baligacs, S. Brenner, A. Lutz, L. Volk, Symmetry classes of Hamiltonian cycles,
  arXiv:2506.21337: Hamiltonian cycles up to automorphisms, Cayley graphs of abelian groups
  (abstract only). It does not count orbits by stabilizer and does not mention hypercube
  counts.
- No statement of Theorem T, of point 13 or of the conjectures below was found. The search
  remains shallow (eight queries today in total); novelty is still unassessed.

**15. Conjecture F is false as stated (computation; one counterexample checked by an
independent direct count).** `fixedpairs.py` had sampled only involutions with 2 or 4 fixed
vertices for K = 10. With 6 fixed vertices (τ moves 4 vertices) it finds counts ≡ 2 (mod 4):
33 of 300 sampled graphs for K = 10 and 5 of 300 for K = 12 with 8 fixed vertices
(`fixedpairs_more.txt`). Example: K = 10, τ = (6 7)(8 9), edges 0-4 0-5 0-6 0-7 1-3 1-4 1-5
1-6 1-7 2-4 2-5 2-8 2-9 3-4 3-5 3-6 3-7 4-6 4-7 5-8 5-9 6-8 7-9; L² ≡ 0 (mod 2) and there are
42 Hamiltonian paths from 1 to 4. In all samples the failures occur exactly when τ moves four
vertices (also the failures for K = 8):

| vertices moved by τ | sampled (K, fixed) | graphs | with a count ≢ 0 (mod 4) |
|---|---|---|---|
| 2 | (8,6), (10,8), (12,10) | 800 | 0 |
| 4 | (8,4), (10,6), (12,8), (14,10) | 1050 | 50 |
| 6 | (8,2), (10,4), (12,6), (14,8) | 1300 | 0 |
| 8 or more | (10,2), (12,2), (12,4), (14,4), (14,6), (16,8) | 1160 | 0 |

**Conjecture F\* (corrected form; sampling evidence only).** As Conjecture F, with the
hypothesis K ≥ 10 replaced by: τ moves at least 6 vertices. (In the quotient graphs the
twin transpositions move K/2 ≥ 8 vertices.) Why two moved pairs are exceptional is not
understood; 4 is also the size of the exception C_4 of Theorem T, which may indicate that the
parity of the number of orbits is governed by a statement of the type of Theorem T on the
moved part (speculative).

**16. The form for 2-groups (computation, K = 16).** Statement tested: if L² ≡ 0 (mod 2) and
P is a 2-group of automorphisms fixing u ≠ v, then 2|P| divides Ham(u, v); equivalently, the
number of P-orbits of Hamiltonian u–v paths is even. This is what point 13(c) needs when the
pair stabilizers have order 4 or 8 (n = 13).

- `groupform.py cayley`: every Cayley graph Cay(Z_2^4, S) satisfies A² ≡ |S| I (mod 2). For
  all 43 classes of connection sets with |S| ≥ 3 and all v ≠ 0, Ham(0, v) is divisible by
  twice the 2-part of the group of linear maps fixing S and v (2-parts 2 to 64; 645 pairs, no
  failure). Cayley graphs have further symmetries (translations, and path reversal combined
  with the translation by v), so this alone is weak evidence.
- `groupform.py perturbed 1 600`: 600 graphs obtained from Cayley graphs by toggling cliques
  on P-orbits of kernel vectors of L (574 of them no longer translation invariant), with
  |P| = 2, 4, 8, 16: no failure; the bound is attained (slack 0) for every order.
- In these tests every non-trivial element of P moves at least 8 vertices. By point 15 a
  hypothesis on the moved vertices is needed; its right form for groups is not known.

**17. A split into two statements (identity proved; vanishing observed).** For τ, u, v as in
Conjecture F, group the sets Y of step (i) of Theorem T into τ-orbits. Then, modulo 4,

  Ham(u, v) ≡ 2 · free + I_4,

where free is the number of pairs {Y, τY}, Y ≠ τY, with t(Y) odd, and I_4 = Σ (−1)^{K−|Y|} t(Y)
over the τ-invariant Y. Moreover I_4 = Σ_T 2^{q(T)} over the spanning trees T of G whose
leaves among the fixed vertices are exactly u and v, where q(T) is the number of moved pairs
{x, τx} both of whose vertices are leaves of T. (Proof: t(Y) counts the spanning trees in
which every vertex outside Y is a leaf; for a tree T the invariant sets S = V∖Y of leaves of
T containing u, v contribute Π (1 − 1) over the other fixed leaves times Π (1 + 1) over the
leaf pairs. Checked on 168 pairs of 8-vertex graphs by listing spanning trees, scratch.)
`split.py` (`split.txt`): in all sampled pairs with at least three moved pairs (K = 10, 12,
14; 1460 pairs (0, v)) both terms vanish separately: free is even and I_4 ≡ 0 (mod 4). With two
moved pairs either can fail (45 of 1440 pairs). So Conjecture F\* splits into two statements. The first is a sum
of the polynomial of step (v) over free τ-orbits of an affine space, which the method of step
(vi) handles when the dimension exceeds the degree by more than the rank of 1 + τ on the
space (true for rank ρ < K/2 − 1 by a crude count; at ρ = K/2 the count misses by one, so
a sharper degree bound or the use of the fixed vertices is needed). The second is a count of
spanning trees with restricted leaves in a graph with an involution, for which the
Laplacian splits into a symmetric and an antisymmetric part. Neither was proved.

**18. Hidden symmetries of Γ_odd (computation, n = 7, 8).** By point 13(c) only the graph
Γ_odd matters, and its automorphism group is larger than the image of W: orders 384 against
32, 4608 against 96, 256 against 8 in some classes of n = 8 (`hidden_n8.txt`). The pointwise
stabilizers of the relevant pairs (U, V) do not grow enough in general (2-part 2 in the open
classes), but there are automorphisms exchanging U and V. Such a g acts on the Hamiltonian
U–V paths by π ↦ reverse(gπ); the paths fixed by this are symmetric about their middle edge
and correspond to paths on the quotient by g with half the vertices. With the twin involution
this gives a group of order 4 acting on the paths, and Ham(U, V) ≡ 0 (mod 4) would follow
from a congruence between two counts of such symmetric paths. This is the palindromic count
of the second attempt, now for automorphisms of Γ_odd that need not come from B_n. Not
pursued further; no general description of Aut(Γ_odd) is known.

**19. Other directions, not tested.**

- The identity of point 14 with K = 4, or the signed-tree formula, as a starting point for a
  direct formula modulo 4 in place of the tree formula of step (i).
- An induction on the order of P through a central involution, which would need an object
  whose "Hamiltonian paths" are the τ-orbits of Hamiltonian paths and which again satisfies a
  condition of the type L² ≡ 0 (the quotient by τ with sheet data on the edges).
- Every Cayley graph on Z_2^k, hence every quotient of Q_n by a group of translations, has
  A² ≡ |S| I (mod 2); Theorem T therefore applies to all of them for k ≥ 3. This gives a
  large family of test cases with large symmetry groups, and a possible first case for a
  proof of the 2-group form.

**Status of the follow-up.** Point 15 is a refutation by computation (one counterexample
recounted by a direct search). Conjecture F\* and the 2-group form are supported by sampling
only, on graphs with at most 16 vertices. The identity of point 17 is proved; the vanishing
of its two terms is observed, not proved. The target remains open.

## Revision of the proof of Theorem T (same day): no computational case

On 2026-12-08 the researcher supplied a written review of this record (of the state of
commit 454f1c5). Asked on the same day who wrote the review and whether an AI system was used
in preparing it, the researcher answered: "I wrote it." (see `ai-contributions.md`, AI-21).
It proposed two arguments that remove the enumerations from the proof of Theorem T:

1. *Common kernel vector.* When 1 ∈ im L there is q with U q = 1, and G_k q = 0 for all
   k ∈ C, so the degree bound of step (v) improves from ⌊ρ/2⌋ to ⌊(ρ−1)/2⌋. This covers
   (K, ρ) = (8, 4).
2. *Twin pairs.* For (K, ρ) = (6, 3) the code C is the sum of three repetition codes of
   length 2, the graph has three pairs of twins, and a transposition of twins away from u, v
   acts freely on the Hamiltonian u–v paths.

Both arguments were checked by the AI system of this session, line by line and by
computation, and were found correct; they are now part of the proof above (step (v), second
half, and step (vi)). The statement of Theorem T is unchanged. Details added in the check:
im L = im U and ker L = ker Uᵀ; the congruence by B keeps the zero diagonal; the inequality
⌊(ρ−1)/2⌋ < K − ρ − 2 for all even K ≥ 8; the weight distribution of a self-dual code of
length 6. The remark after the proof (rank K/2 with ρ odd, degree at most (ρ−3)/2) was found
during the check and gives a second argument for (6, 3).

Computational checks: `parity.py steps` now asserts the improved bounds on every sampled
matrix with 1 ∈ im L (K = 6, 8, 10, 12, 14, 18; 411 matrices, no violation). The bound
⌊(ρ−1)/2⌋ is attained for ρ = 1, …, 6 and ρ = 8 (for ρ = 7 there is one sample outside the
case of the remark), and the bound (ρ−3)/2 of the remark for ρ = 3, 5, 7, 9, so neither can
be lowered in general. `parity.py small` reports that all 420 graphs with (K, ρ) = (6, 3)
consist of three twin pairs.

What this changes and what it does not. Theorem T now has a proof without machine
enumeration, which matters for a later formalization and for presenting it separately from
this project. It remains a draft that no person has confirmed, and its novelty is not
assessed (the review proposes a systematic literature review; the searches so far are the
eight web queries recorded above). For the target the situation is unchanged: 23 of the 62
classes for 7 ≤ n ≤ 13 are settled (table of point 13), and the open classes need the
statement modulo 4 (Conjecture F\*) or its form for 2-groups. The common kernel vector does
not by itself give such a statement: the sum of a polynomial over an affine space modulo 2
carries no information on the count modulo 4, and no lift of P to Z/4 with a comparable
degree bound is known (compare "What was tried" in the fourth attempt).

## Exhaustive searches for Conjecture F\*, and further literature (same day)

After the revision above the researcher decided (2026-12-08) to treat the work as two
parallel lines: (T) Theorem T: check of the analytical proof, formalization, assessment of
novelty; (F) Conjecture F\*: systematic falsification, stronger divisibility statements, and
the application to the hypercube question. The researcher also reported exhaustive searches
and a literature search of their own; both are recorded here together with the checks made
by the AI system of this session.

**20. Exhaustive search (researcher's computation, reproduced).** The researcher wrote an
enumerator (C++: all graphs invariant under a fixed involution, one representative per cycle
type; test of L² ≡ 0; Hamiltonian paths between all pairs of fixed vertices by depth-first
search) and reported: no count ≢ 0 (mod 4) for (K, moved vertices) = (8, 6), (9, 6), (10, 8),
(10, 6): 169,934,848 graphs examined, 189,568 with L² ≡ 0 (1,408; 4,864; 53,248; 130,048),
849,536 pairs of fixed vertices, 363,000 nonzero counts; and, as a control, counterexamples
for involutions moving exactly four vertices (counts 2 for K = 8 and 14 for K = 10). The
program text received with the report was incomplete, so that program is not in the
repository.

The AI system wrote a second program with a different method (`exhaust.c`): the rows of L
are completed one vertex orbit at a time; the conditions r_i · r_j = 0 against the completed
rows are linear in the unknown entries of the new row, and r_a · r_τ(a) = 0 reduces to "a has
an even number of fixed neighbours", so only solutions of linear systems are visited. Every
graph reached is tested again in full (symmetric, τ-invariant, L² = 0), and paths are counted
by a dynamic program over vertex subsets instead of a search. For (8, 6) and (9, 6) the
program was also run in a mode that goes through all invariant graphs (65,536 and 2,097,152).
All of the researcher's numbers are reproduced exactly, including the 363,000 nonzero counts
(400 + 2,160 + 21,392 + 339,048).

**21. Extension to all cases with K ≤ 12 and at least 6 moved vertices, and the complete
picture for K ≤ 10, with (11, 4) (computation, `exhaust.txt`, `exhaust_k12.txt`).** "Pairs" are pairs of
fixed vertices over all graphs; v_2 is the least 2-adic valuation of a nonzero count.

| K | moved | graphs with L² ≡ 0 | pairs | nonzero counts | counts ≢ 0 (mod 4) | least v_2 |
|---|---|---|---|---|---|---|
| 5 | 2 | 20 | 60 | 0 | 0 | – |
| 6 | 2 | 176 | 1,056 | 288 | 168 | 1 |
| 6 | 4 | 80 | 80 | 20 | 0 | 2 |
| 7 | 2 | 752 | 7,520 | 0 | 0 | – |
| 7 | 4 | 240 | 720 | 72 | 48 | 1 |
| 8 | 2 | 13,568 | 203,520 | 71,160 | 0 | 2 |
| 8 | 4 | 3,584 | 21,504 | 7,560 | 672 | 1 |
| 8 | 6 | 1,408 | 1,408 | 400 | 0 | 3 |
| 9 | 2 | 104,960 | 2,204,160 | 372,960 | 0 | 2 |
| 9 | 4 | 18,432 | 184,320 | 18,240 | 0 | 2 |
| 9 | 6 | 4,864 | 14,592 | 2,160 | 0 | 2 |
| 10 | 2 | 3,838,976 | 107,491,328 | 53,561,648 | 0 | 2 |
| 10 | 4 | 558,080 | 8,371,200 | 3,829,800 | 184,320 | 1 |
| 10 | 6 | 130,048 | 780,288 | 339,048 | 0 | 2 |
| 10 | 8 | 53,248 | 53,248 | 21,392 | 0 | 3 |
| 11 | 4 | 5,145,600 | 108,057,600 | 26,008,416 | 0 | 2 |
| 11 | 6 | 750,592 | 7,505,920 | 945,360 | 0 | 3 |
| 11 | 8 | 224,256 | 672,768 | 171,792 | 0 | 2 |
| 12 | 6 | 40,910,848 | 613,662,720 | 350,754,720 | 0 | 2 |
| 12 | 8 | 9,846,784 | 59,080,704 | 33,734,688 | 0 | 2 |
| 12 | 10 | 3,571,712 | 3,571,712 | 1,808,112 | 0 | 4 |

Consequences (all by computation, subject to the correctness of the two programs):

- Conjecture F\* holds for every graph on at most 12 vertices. (An involution with fewer than
  two fixed vertices gives no pair; all other cycle types with at least 6 moved vertices are
  in the table.)
- The failures are confined to (K, moved) = (6, 2), (7, 4), (8, 4), (10, 4) among the cases
  computed. In particular a transposition of twins fails for K = 6 but not for K = 8, 9, 10,
  and four moved vertices fail for K = 7, 8, 10 but not for K = 6, 9, 11. Cases not computed:
  (11, 2), (12, 2), (12, 4) (the sampling of point 15 found failures with 4 moved vertices
  for K = 12). For four moved vertices the failures seen for K ≥ 8 are thus all at even K.
- For K = 5 and K = 7 with a transposition of twins all counts between fixed vertices
  vanish.
- The least valuation is not monotone in K or in the number of moved vertices (3 for
  (8, 6), (10, 8), (11, 6); 4 for (12, 10); 2 in the other cases without failures), so the data do not suggest a
  simple stronger bound of the form 2^k | Ham(u, v) in terms of the number of moved vertices
  alone.

**22. Literature (researcher's search, with the checks made here).** The researcher listed
the following; the last column states what was checked in this session and how.

| Work | Relevance | Checked here |
|---|---|---|
| Thomason 1978 | exchange-graph parity argument | already in the references (not read) |
| Berman 1986, Parity results on connected f-factors | parity of the number of spanning trees with prescribed degrees | statement taken from slides of K. Cameron (below), through an automated summary; volume and pages not confirmed |
| Kocik 2012, Harmonic evolutions on graphs, arXiv:1201.1355 | Laplacian over Z_2 as an operator on vertex states | automated summary of the full text: the operator is split into a nilpotent part and an invertible part; no condition L² = 0 and no Hamiltonian paths appear |
| Björklund–Husfeldt 2013, arXiv:1301.7250 | count of Hamiltonian cycles modulo K as a signed sum over partitions into K + 1 classes (their Theorem 3) | automated summary of the full text; the formula was not transcribed (the identity re-derived in point 14 is of this type) |
| Björklund–Kaski–Koutis 2017, arXiv:1607.04002 | Hamiltonian cycles modulo prime powers via generalized Laplacians | abstract only (earlier) |
| Cameron 2021, A parity theorem about trees with specified degrees, *Discrete Appl. Math.* 305, 48–55, doi:10.1016/j.dam.2021.08.017 | generalization of Berman's theorem by exchange graphs | bibliographic data from a bibliography database (researchr.org); paper not read |
| Arvind–Chakraborty–Datta–Khan 2025, arXiv:2512.08600 | signed determinant sum for Hamiltonian paths | identity proved below |

*Statements as given in Cameron's slides "Parity theorems about cycles and trees" (NORCOM
2019; read through an automated summary, quoted, not checked against the papers).* Berman
(1986): if G has a spanning tree T such that every vertex has odd degree in G − E(T), then
the number of spanning trees of G with the same degree as T at every vertex is even.
Cameron–Edmonds (1999): it suffices that the vertices that are not leaves of T have odd
degree in G − E(T).

*Consequence for the scope of Theorem T (derived here).* A Hamiltonian u–v path is a
spanning tree with degree 1 at u, v and 2 elsewhere, and the spanning trees with these
degrees are exactly the Hamiltonian u–v paths. So by the Cameron–Edmonds form, in any graph
in which every vertex other than u and v has odd degree, Ham(u, v) is even, with no
condition on L. (This is the classical statement behind Thomason's argument.) Theorem T
gives something new, if at all, only for graphs with vertices of even degree; its hypothesis
replaces the degree condition by the algebraic condition L² ≡ 0. The quotient graphs Γ_odd of
this project have vertices of even degree in 57 of the 64 classes for 6 ≤ n ≤ 13 (degree
lists in the outputs of `oddpart.py`), so the classical theorems do not apply to them; in the
other 7 classes (one each for n = 6, 7, 10, 12, three for n = 8) every degree is odd and the
evenness of all H(U, V), U ≠ V, already follows from the classical statement. The researcher found no statement of Theorem T; the search
is described by the researcher as preliminary, and the novelty remains unassessed.

*The signed determinant sum (proved; the idea is that of arXiv:2512.08600 as reported by the
researcher).* For x ∈ {−1, 1}^V let L_x be the Laplacian of G with edge weights x_i x_j, and
L_x^{(u)} the matrix with row and column u removed. Then

  Ham(u, v) = 2^{−K} Σ_x x_u x_v det L_x^{(u)}.

Proof: by the matrix-tree theorem det L_x^{(u)} = Σ_T Π_i x_i^{deg_T(i)} over the spanning
trees T. The sum over x of x_u x_v Π_i x_i^{deg_T(i)} is 2^K if deg_T(u), deg_T(v) are odd and
all other degrees are even, and 0 otherwise. In a tree the degrees are positive with sum
2K − 2, so that case is deg_T(u) = deg_T(v) = 1 and all other degrees 2: a Hamiltonian u–v
path. ∎ Unlike the formula of step (i) of Theorem T this is an identity over the integers
with all terms of one kind, which makes it a candidate starting point for statements modulo
4 (not pursued yet: the factor 2^{−K} means that the sum has to be controlled modulo 2^{K+2}).

**Status of this section.** Points 20 and 21 are computations (two independent programs for
the cases of point 20; one program, with a full re-test of every graph, for the rest).
Conjecture F\* remains a conjecture. The literature of point 22 is the researcher's search;
only the items marked as checked were looked at here, mostly through automated summaries.
The target remains open.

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
- Read on 2026-12-08 through automated summaries of the arXiv pages only (see point 14):
  arXiv:1301.7250 (Björklund, Husfeldt), arXiv:2512.08600 (Arvind, Chakraborty, Datta, Khan),
  arXiv:2609.11982 (Li), arXiv:2609.39062 (Koana, Kumabe), arXiv:2506.21337 (Baligacs,
  Brenner, Lutz, Volk). Authors and titles as shown on those pages; the statements attributed
  to the first two were not checked against the full texts.
- From the researcher's literature search of 2026-12-08 (point 22, with the level of checking
  stated there): J. Kocik, Harmonic evolutions on graphs, arXiv:1201.1355; K. Cameron, A parity
  theorem about trees with specified degrees, *Discrete Appl. Math.* 305 (2021), 48–55,
  doi:10.1016/j.dam.2021.08.017; K. Cameron, Parity theorems about cycles and trees, slides,
  NORCOM 2019 (source of the statements of Berman and of Cameron–Edmonds quoted in point 22).
