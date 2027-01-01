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

<a id="alternative-proof-of-r1"></a>
## Alternative proof of R1 from a published identity

**Status.** Found by an AI system on 2026-12-31 during the literature search
([`ai-contributions.md#ai-6`](ai-contributions.md#ai-6)), checked by two further AI passes and by
programs, and not checked by the researcher or any other person. The Lean proof
of R1 does not check this argument. It does not depend on the proof above. It starts from Theorem II.3.2.2 of Knezevic, Cohen and Domanskaya [@KnezevicEtAl2017], proved
in Step 0, and uses otherwise only standard linear algebra (the Cauchy–Binet formula, Cramer's rule,
Laplace expansion, the three-term Plücker relation). Case 1 is R2 for Laplacians.

**Notation.** W = V∖{u, v}, and r is the rank of L over F₂.

All arithmetic is over F₂. The determinant of the empty matrix is 1. Subsets of V are identified with their indicator vectors, and **1** = V. For a matrix M, M[I;J] is the submatrix with rows I and columns J, and M[I] = M[I;I].

**Step 0. The identity.** For an n×n matrix M with n ≥ 2, let ham(M) be the sum of ∏ m_{i,π(i)} over all n-cycles π. Theorem II.3.2.2 states

(0) ham(M) = Σ_{I ⊆ {2,…,n}} det M[I] · det M[Iᶜ].

*Proof.* In characteristic 2, det is the sum over permutations without signs. A permutation π with t cycles appears on the right once for each union I of cycles avoiding the element 1, that is, 2ᵗ⁻¹ times. This is odd only for t = 1. ∎

**Step 1. Application to paths.** Let N be L with row v and column u deleted, where row u and column v receive one common index m. An n-cycle on W ∪ {m}, n = K−1, read from m, is an order y₁,…,y_{K−2} of W with weight L_{u y₁} L_{y₁y₂} ⋯ L_{y_{K−2} v}. Only off-diagonal entries of L occur, so ham(N) ≡ Ham(u,v). With distinguished index m and I′ = W∖I, identity (0) gives

(1) Ham(u,v) = Σ_{I ⊆ W} det L[I] · det L[I′∪u ; I′∪v].

The two minors in each term have sizes |I| and |I′| + 1, with sum K − 1.

**Step 2. Factorization.** If L = 0 there are no paths, so let r ≥ 1. Let C be the row space of L and B an r×K matrix whose rows form a basis of C. Choose F with BF = I. The rows of L lie in C, so L = XB with X = LF. By symmetry L = BᵀXᵀ, hence X = BᵀS with S = XᵀF = FᵀLF, and

L = BᵀSB, with S symmetric of size r, and invertible because rank L = r.

From L² = 0 we get BᵀS(BBᵀ)SB = 0. Multiplying by Fᵀ on the left and F on the right gives **BBᵀ = 0**. From L**1** = 0 we get B**1** = 0. Hence C ⊆ C^⊥ = ker B and **1** ∈ C^⊥; all words of C have even weight; and r ≤ K − r, so r ≤ ⌊K/2⌋.

Write b_x for column x of B. For a list X of r indices put [X] = det(b_x : x ∈ X), which is 0 if an index repeats. The order is irrelevant over F₂, and [X]² = [X]. A word of C^⊥ supported in X is the same as a linear relation among the columns b_x, x ∈ X. Since det S = 1,

(2) det L[I;J] = [I][J] for |I| = |J| = r, and det L[I;J] = 0 for |I| = |J| > r.

**Step 3. Case 1: r < ⌊K/2⌋.** Then K − 1 > 2r, so in every term of (1) one minor has size greater than r and vanishes. Ham(u,v) = 0.

**Step 4. Counting lemma.** *Let Z ⊆ V be nonempty with Z ∈ C^⊥ and **1** + Z ∈ C∖{0}. Then the number of sets X ⊇ Z with |X| = r + 1 and rank B_X = r is even.*

*Proof.* Let U be the span of the b_z, z ∈ Z, and q = r − dim U. For X as counted, the relations among the columns of X form a one-dimensional space, which contains Z and so equals {0, Z}. Hence dim U = |Z| − 1; if this equality fails, no such X exists. If it holds, then |X∖Z| = q, and X is counted iff the images of the b_y, y ∈ X∖Z, form a basis of F₂ʳ/U. Let P be a q×r matrix of rank q with kernel U, and let B̄ consist of the columns P b_y, y ∉ Z. The number of X is Σ_Y (det B̄_Y)² over the q-subsets Y of V∖Z, because each determinant is 0 or 1. By Cauchy–Binet this is det(B̄B̄ᵀ). Since P b_z = 0 for z ∈ Z, B̄B̄ᵀ = P BBᵀ Pᵀ = 0. It remains to see that q ≥ 1. The word **1** + Z is λᵀB for some λ ≠ 0 and vanishes on Z, so λ is orthogonal to U and U ≠ F₂ʳ. ∎

**Step 5. A remark used repeatedly.** Let |X| = r + 1 and let x₁,…,x_s ∈ X. All of [X∖x₁],…,[X∖x_s] equal 1 iff rank B_X = r and the unique nonzero relation Z ⊆ X contains x₁,…,x_s.

**Step 6. Case 2: K = 2r + 1.** The sizes in (1) sum to 2r, so only |I| = r contributes. By (2) the term is [I][I′∪u][I′∪v]. Put X = I′ ∪ {u,v} = V∖I, so |X| = r + 1. By Step 5, [I′∪u] = [I′∪v] = 1 iff rank B_X = r and its relation Z contains u and v.

*Claim: in that case [I] = 1 iff |Z| is odd.* We have [I] = 1 iff no nonzero word of C^⊥ is supported in I, that is, iff the restriction C^⊥ → F₂^X is injective. As dim C^⊥ = r + 1 = |X|, this holds iff the restriction is onto. The restriction of C to X is the row space of B_X; it has dimension r and is orthogonal to Z, so it is Z^⊥ in F₂^X. Since K is odd, **1** ∉ C, so C^⊥ = C ∪ (**1** + C). The restriction of C^⊥ is therefore all of F₂^X iff **1**|_X ∉ Z^⊥, that is, iff |Z| is odd. ∎

Words of C are even and words of **1** + C are odd, so |Z| is odd iff **1** + Z ∈ C. Hence Ham(u,v) is the sum, over all Z ∈ C^⊥ with u,v ∈ Z, |Z| ≤ r + 1 and **1** + Z ∈ C, of the number of X ⊇ Z with |X| = r + 1 and rank B_X = r. Here Z ≠ V because r + 1 < K. The lemma makes every summand even, so Ham(u,v) = 0.

**Step 7. Case 3: K = 2r, so r ≥ 3.** Now C = C^⊥, by dimension, and **1** ∈ C. For an r-set Y, [Y] = 1 iff no nonzero word of C is supported in Y, iff the restriction of C to V∖Y is injective, iff [V∖Y] = 1. So

(3) [Y] = [V∖Y], and if [Y] = 1 then every vector on Y extends to a unique word of C.

Define σ(Lx, Ly) = xᵀLy on C. This is well defined and symmetric because L is symmetric. If x = Bᵀλ and y = Bᵀμ, then σ(x,y) = λᵀS⁻¹μ = xᵀMy with M = F S⁻¹Fᵀ, a fixed symmetric K×K matrix. The sizes in (1) sum to 2r − 1, so only |I| = r − 1 and |I| = r contribute.

*(7a) Terms with |I| = r − 1.* By (2) the second factor is [I′∪u][I′∪v]. By Step 5 it equals 1 iff X = I′ ∪ {u,v} has rank r and its relation Z contains u and v; here Z ∈ C^⊥ = C. Then J = I ∪ v is the complement of I′u, so [J] = 1 by (3) and det L[J] = 1. Let s be supported on J with L[J]s_J = e_v. The word Ls ∈ C is 0 on I and 1 at v. So is Z, because Z ⊆ X = V∖I. By (3), Ls = Z. By Cramer's rule det L[I] = (L[J]⁻¹)_{vv} = s_v = sᵀLs = σ(Z,Z), which depends only on Z. The terms with |I| = r − 1 therefore sum to Σ_Z σ(Z,Z) · #{X ⊇ Z : |X| = r + 1, rank B_X = r}, over Z ∈ C with u,v ∈ Z and |Z| ≤ r + 1. Here **1** + Z ∈ C, and Z ≠ V because r + 1 < 2r. By the lemma the sum is 0.

*(7b) Terms with |I| = r.* Put T = I′, |T| = r − 2, and Y = T ∪ {u,v} = V∖I. By (2) and (3), det L[I] = [I] = [Y] = [Tuv]. Suppose [Y] = 1. Let c_u, c_v ∈ C be the words that restrict on Y to e_u and e_v. As in (7a), c_u = Ls and c_v = Lt with s, t supported on Y, and by Cramer's rule det L[Tu;Tv] = (L[Y]⁻¹)_{uv} = σ(c_u, c_v). Expanding b_i in the basis (b_y : y ∈ Y) gives, again by Cramer, c_u(i) = [Tvi] and c_v(i) = [Tui] for all i ∈ V. So the sum of these terms is Σ_i M_ii P_i + Σ_{i<j} M_ij P_ij, where T runs over the (r−2)-subsets of W and

P_i = Σ_T [Tuv][Tui][Tvi],  P_ij = Σ_T [Tuv]([Tvi][Tuj] + [Tvj][Tui]).

*P_i = 0.* If i ∈ {u,v}, a factor has a repeated index. Otherwise only T not containing i matters. By Step 5 the product is 1 iff X = T ∪ {u,v,i}, of size r + 1, has rank r and its relation Z ∈ C contains u, v and i. For each such Z the number of X is even by the lemma, where Z ≠ V as in (7a).

*P_ij = 0.* The three-term Plücker relation is [Tuv][Tij] + [Tui][Tvj] + [Tuj][Tvi] = 0. (If the b_t, t ∈ T, are dependent, all terms are 0; otherwise pass to the two-dimensional quotient by their span.) With [Tuv]² = [Tuv] it gives P_ij = Σ_T [Tuv][Tij]. Here T may run over all (r−2)-subsets of V, since [Tuv] = 0 when T meets {u,v}. Expand both determinants by Laplace along the columns of T. For (r−2)-sets R, R′ of rows this gives

P_ij = Σ_{R,R′} g_R h_{R′} Σ_T det B[R;T] det B[R′;T] = Σ_{R,R′} g_R h_{R′} det (BBᵀ)[R;R′],

where g_R and h_{R′} are the complementary 2×2 minors of (b_u,b_v) and (b_i,b_j), and the last equality is Cauchy–Binet. Since r − 2 ≥ 1 and BBᵀ = 0, every term vanishes.

So Ham(u,v) = 0 in all cases with K ≥ 5. ∎

**Where K ≥ 5 is used.** For K = 4 and r = 2, the last minor has size 0 and equals 1, so P_ij can be odd. This agrees with the 4-cycle, where adjacent vertices are joined by exactly one Hamiltonian path. For odd K the argument works from K = 3.
