# Proofs

Human-readable proofs of the results in `results.md`. Each proof begins with an HTML anchor
`<a id="proof-of-<result-id>"></a>` and the statement being proved.

**Status of these proofs.** Both proofs were written by an AI system
([`ai-contributions.md`](ai-contributions.md)); two arguments in the proof of R1 are the
researcher's. Neither proof has been checked in full by the researcher, and neither has been
reviewed independently. The statement of R1 also has a complete Lean proof, which differs from the
written one in some steps (section "The formal proof of R1"); R1 is `FORMALLY_VERIFIED` on the
strength of that proof and of the researcher's review of its statement. No gap is known in the
written proofs. R2 stays at `EXPLORATORY` until the researcher's check is recorded.

<a id="proof-of-r1"></a>
## Proof of R1

**Statement.** Let G be a simple graph on K ≥ 5 vertices with Laplacian L = D − A, and suppose
L² ≡ 0 (mod 2). Then for any two distinct vertices u, v the number of Hamiltonian paths of G
from u to v is even.

Notation: V is the vertex set; for Y ⊆ V, G[Y] is the induced subgraph, 1_Y the indicator
vector, d_Y(w) the number of neighbours of w in Y, and M[Y] the principal submatrix of a
matrix M on Y; τ(H) is the number of spanning trees of H.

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
F_2.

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

*The bound improves to ⌊(ρ−1)/2⌋* (argument of the researcher, 2026-12-08). Since S is invertible and Uᵀ is onto, im L = im U and ker L = ker Uᵀ. In the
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

*The case (K, ρ) = (6, 3)* (argument of the researcher, 2026-12-08). Here im L ⊆ ker L have the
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

**Remark (rank K/2, ρ odd).** If ρ = K/2, then
C = ker L = im U, so every k ∈ C has the form U q_k, and G_k q_k = Uᵀ diag(k) k = Uᵀ k = 0.
Also Uᵀ U = 0 (im U ⊆ ker Uᵀ), so G_k = 0 for k ∈ {0, 1}, and for the other k the vectors q
and q_k are independent. Hence the block G″_k of G′_k on the first ρ − 1 indices is singular
for every k ∈ C. If ρ ≥ 3 is odd, the part of the matching expansion of degree (ρ−1)/2 is
(BᵀTB)_ρρ · Pf(G″_k), which therefore vanishes as a function on C, and P agrees on 𝒜 with a
polynomial of degree at most (ρ−3)/2. For (K, ρ) = (6, 3) this gives degree 0 < 1 ≤ d, a
second proof of that case, by the method of (v) alone.

**Numerical checks of the steps** (programs and outputs in
[`../hypercube-gray-codes/experiments/2026-12-08-top-tier-evenness/`](../hypercube-gray-codes/experiments/2026-12-08-top-tier-evenness/),
`parity.py`). The tree formula of (i) agrees with a direct count on 200 random graphs. The
formula of (iv) agrees with a direct count for random L with K = 6, 8, 10, and the degree
bounds of (v) and of the remark hold on all 411 sampled matrices with 1 ∈ im L (K = 6 to 18).
The cases (K, ρ) = (6, 3) and (8, 4), which an earlier form of the proof settled by
enumeration, show no odd count among all 420 and 60480 matrices. These checks are not part of
the proof.

### The formal proof of R1

The Lean proof (2026-12-31, `Research/Projects/SquareZeroLaplacianParity/`) proves the same
statement and follows the argument above, with these differences.

- *Steps (i) to (iii)* are replaced by a variant that uses the sets S with v ∈ S, u ∉ S and needs
  neither the count of spanning trees by their leaves nor the passage to the complement. A
  Hamiltonian path from u to v is the same as a map p : V → V with p(v) = v and w ~ p(w) for
  w ≠ v under which every vertex reaches v and p(V∖{v}) = V∖{u}. For S ⊆ V∖{u} let N_S be the
  matrix over F_2 with row Σ_{b∈S} L_wb (e_w + e_b) for w ≠ v and row e_v for v. Expanding by
  rows, det N_S is the number, modulo 2, of maps p with p(v) = v, values in S off v, L_{w,p(w)} = 1
  for w ≠ v, and every vertex reaching v: the determinant of a single map is 1 if every vertex
  reaches v, and otherwise 0, because the indicator of the vertices that do not reach v is in the
  kernel. Summing over S ⊆ V∖{u} gives Ham(u, v) ≡ Σ_S det N_S, since the number of S that
  contain p(V∖{v}) is even unless p(V∖{v}) = V∖{u}.
- If v ∉ S, the vector 1 + e_v is in the kernel of N_S. If v ∈ S and det N_S ≠ 0, put s = L 1_S.
  For w ∉ S the column w of N_S is s_w e_w, so s_w = 1; then L² = 0 gives N_S (s + s_v 1) = 0,
  so s is constant, and s_u = 1 gives L 1_S = 1. In that case det N_S = det(I + L D_{S∖v}). So
  Ham(u, v) ≡ Σ det(I + L D_{S∖v}) over the S with L 1_S = 1, v ∈ S, u ∉ S. This is the sum of
  (iv) with the condition Z_u = Z_v = 1 replaced by S_v = 1, S_u = 0.
- *Steps (v) and (vi)* are as above. The basis of im L is chosen to contain 1, so that the common
  kernel vector q is a coordinate vector from the start. The case of odd K is not treated
  separately: the inequality ⌊(ρ−1)/2⌋ < K − ρ − 2 holds for all K ≥ 5 with ρ ≤ K/2 except
  (K, ρ) = (6, 3).
- *The case (6, 3)* is proved as in the remark on rank K/2 (the function P is constant on 𝒜), not
  with twin pairs.

So the Lean proof confirms the statement of R1, steps (v) and (vi), and the remark for
(6, 3). It does not check steps (i) to (iii) or the twin-pair argument in the form written above.

<a id="proof-of-r2"></a>
## Proof of R2

**Statement.** Let E be a symmetric K × K matrix over F_2 of rank ρ, and let G be the simple
graph on {1, …, K} in which i ≠ j are adjacent when E_ij = 1. If K − 2 ≥ 2ρ, then for any two
distinct vertices u, v the number of Hamiltonian paths of G from u to v is even.

*Proof.* Choose a set I of ρ rows of E that form a basis of its row space. By symmetry the
columns in I form a basis of the column space, so E[I, I] is invertible and
E = U S Uᵀ with U = E[·, I] and S = E[I, I]⁻¹, a symmetric ρ × ρ matrix. Let u_a be row a of U,
so E_ab = u_aᵀ S u_b. The number of Hamiltonian u–v paths is the sum, over the orderings
a_1, …, a_m of the m = K − 2 other vertices, of E_{u a_1} E_{a_1 a_2} ⋯ E_{a_m v} (only
off-diagonal entries occur). Each product equals u_uᵀ S M_{a_1} M_{a_2} ⋯ M_{a_m} u_v with the
ρ × ρ matrices M_a = u_a u_aᵀ S. Hence

  Ham(u, v) ≡ u_uᵀ S ( Σ_π M_{π(1)} ⋯ M_{π(m)} ) u_v  (mod 2),

the sum over all orderings π. Over F_2 this sum is the standard polynomial s_m evaluated at
the m matrices (the signs disappear). By the Amitsur–Levitzki theorem (quoted in its
standard form: s_{2ρ} vanishes on ρ × ρ matrices over a commutative ring, and therefore so
does s_m for every m ≥ 2ρ) the sum is 0. ∎

The diagonal of E plays no role in the definition of G, so it may be chosen to make the rank
small. No condition E² = 0 is needed. In samples with ρ = 2, 3, 4 odd counts occur for
K − 2 = 2ρ − 1 (`parity.py al`, same directory), so the threshold cannot be lowered in
general.
