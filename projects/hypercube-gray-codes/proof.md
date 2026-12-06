# Proofs

Human-readable proofs of the results in `results.md`. Each proof begins with an HTML anchor
`<a id="proof-of-<result-id>"></a>` and the statement being proved.

Conventions:

- State every lemma that is used, with a proof or a citation.
- Mark any step that is incomplete or relies on an unverified claim with
  **Gap:** and a description, and do not set the result's status beyond
  `EXPLORATORY` while a gap remains.
- If a step was suggested by an AI system, the proof must nevertheless be complete
  and checked by the researcher; record the contribution in `ai-contributions.md`.

The proofs below were written by an AI system (`ai-contributions.md#ai-1`) and have not yet
been checked by the researcher.

**Quoted fact.** B_n = Aut(Q_n) consists of the maps g(x) = P(x) ⊕ t, where P permutes the
coordinates and t ∈ {0,1}^n, and |B_n| = 2^n n! (see `background.md`).

<a id="proof-of-r1"></a>
## Proof of Theorem R1

*Part 1.* Let g ∈ Stab(C). Then g maps the edge set of C onto itself, so its restriction to
the vertex set is an automorphism of the cycle C (a cycle of length N ≥ 4). Since C passes
through every vertex of Q_n, g is determined by this restriction. So restriction is an
injective homomorphism from Stab(C) into Aut(C), which is the dihedral group of order 2N.
As 2N = 2^(n+1), |Stab(C)| is a power of 2.

*Part 2.* In the dihedral group, the rotations form a cyclic subgroup of index 2, so
R = Stab(C) ∩ (rotations) is cyclic and has index at most 2 in Stab(C). Let g generate R;
its order is |R|, a power of 2. Write g(x) = P(x) ⊕ t. Then g^k(x) = P^k(x) ⊕ t_k for some
t_k, so the order of P divides the order of g, and every cycle of the coordinate permutation
P has a length that is a power of 2 and at most n. Let 2^r be the largest of these lengths;
2^r ≤ 2^⌊log₂ n⌋. Then P^(2^r) is the identity, so g^(2^r) is a translation x ↦ x ⊕ t',
whose square is the identity. Hence the order of g is at most 2^(r+1) ≤ 2^(⌊log₂ n⌋ + 1), and
|Stab(C)| ≤ 2|R| ≤ 2^(⌊log₂ n⌋ + 2).

*Part 3.* By the orbit–stabilizer theorem, a(n) is the sum over the orbits O of B_n on the
Hamiltonian cycles of |B_n| / |Stab(C_O)| for any C_O ∈ O. Each |Stab(C_O)| is a power of 2
(part 1) and at most 2^(⌊log₂ n⌋ + 2) (part 2), so it divides 2^(⌊log₂ n⌋ + 2), and each
term is divisible by 2^n n! / 2^(⌊log₂ n⌋ + 2). For n = 7: 2^7 · 7! / 2^4 = 8 · 5040 = 40320
= 8!. ∎

*Part 4 (using a quoted lemma).* Let n ≥ 3 and let R be the group of rotations in Stab(C)
(part 2); restricted to C it is the subgroup of order k of the cyclic group of rotations of
C, so it contains the rotation by N/k positions (a given generator of R may act as the
rotation by jN/k positions with j odd), and C is k-symmetric in the sense of [`GregorMerinoMutze2022`]. By their Lemma 3.2
(quoted, `background.md`, item 4), k = 2^i < 2n, that is, i < 1 + log₂ n, which for an integer
i means i ≤ ⌈log₂ n⌉. So |Stab(C)| ≤ 2|R| ≤ 2^(⌈log₂ n⌉ + 1), and, as in part 3, every term
|B_n|/|Stab(C_O)| is divisible by 2^n n!/2^(⌈log₂ n⌉ + 1) = 2^(n − ⌈log₂ n⌉ − 1) n!. For n = 2,
B_2 has order 8 and fixes the unique Hamiltonian cycle (the whole of Q_2), so the bound of
part 4 does not hold there. ∎

<a id="proof-of-r3"></a>
## Proof of Corollary R3

Write |B_7| = 2^11 · 315 and, for each orbit O, |Stab(C_O)| = 2^s(O) with s(O) ≤ 4 (R1,
part 2). Orbit–stabilizer gives

    a(7) = Σ_O 2^(11 − s(O)) · 315,   so   a(7) / 8! = a(7) / (2^7 · 315) = Σ_O 2^(4 − s(O)).

Modulo 4 only the orbits with s(O) = 4 and s(O) = 3 contribute:

    a(7) / 8! ≡ #{O : s(O) = 4} + 2 · #{O : s(O) = 3}   (mod 4).

By R2 these numbers are 1326 and 4166525, so a(7)/8! ≡ 1326 + 8333050 = 8334376 ≡ 0
(mod 4), that is, 4 · 8! divides a(7). Finally a(7)/2520 = 16 · a(7)/8!, which is divisible
by 64. ∎

**Why R2 finds every cycle with |Stab| ≥ 8** (used by the computation, recorded here because
the completeness of the search rests on it). By R1, Stab(C) is a subgroup of the dihedral
group of order 2N, of order 8 or 16. A subgroup of order 16 has rotation subgroup of order 8
(it has order 8 or 16, and 16 is excluded by R1, part 2). A subgroup of order 8 is either
cyclic, and then consists of rotations, or dihedral with a rotation subgroup of order 4. So
every such C is invariant under a free cyclic group of order 8 acting on C by rotations (the
first search), or has stabilizer exactly a dihedral group ⟨h, σ⟩ of order 8 in which h
rotates C by N/4 positions and σ is a reflection (the second search). In a dihedral group of
order 8 whose rotation h has order 4, the four reflections are σ, σh, σh², σh³; since N/4 is
even, they are all of the same kind as σ (fixing two vertices of C, or fixing two edges).

<a id="proof-of-r5"></a>
## Proof of Corollary R5

As in the proof of R3, a(7)/8! = Σ_O 2^(4 − s(O)) with s(O) ≤ 4, and modulo 8 only the orbits
with s(O) ≥ 2 contribute:

    a(7) / 8! ≡ #{O : s(O) = 4} + 2 · #{O : s(O) = 3} + 4 · #{O : s(O) = 2}   (mod 8).

Write A = O_8^(C8), B = O_8^(D4), D = O_16 (notation below) and let T be the sum of the two
sums in the formula behind R4, so that O_4 = T − A/2 − 3B/2 − 5D/4. Substituting,

    a(7) / 8! ≡ D + 2A + 2B + 4 O_4 = 4T − 4B − 4D   (mod 8);

the count A cancels. Since 4T = 4 O_4 + 2A + 6B + 5D is an integer, 8 · 8! divides a(7) if and
only if T − B − D ∈ 2Z_(2) (Z_(2): rationals with odd denominator). By R2, B = 3840334 and
D = 1326 are even, and T ≡ 0 (mod 2) by the certificate of the section on exactness below
(it uses only the 46 counts of R4 modulo 2^10). Hence 8 · 8! divides a(7). Finally
a(7)/2520 = 16 · a(7)/8!, which is divisible by 128. ∎

So R5 needs only three parities: of B, of D and of T. This reduction, which eliminates the
count A and the exact value of O_4, was suggested in the review of 2026-12-06 (revision 6;
`research-log.md`) and checked here. As a consistency check, the full values of R2 and R4
(1326, 4166525 and 5524199587634) give a(7)/8! ≡ 1326 + 8333050 + 22096798350536 ≡ 6 + 2 + 0
≡ 0 (mod 8).

**The formula behind R4** (the completeness of the count rests on it). Let O_t^X be the number
of orbits whose stabilizer has order t and, inside the dihedral group of the cycle, type X.
By R1, a stabilizer of order 4 is either C = ⟨ρ^(N/4)⟩ (ρ the rotation by one position) or
a Klein group K = {1, ρ^(N/2), τ, τρ^(N/2)} with τ a reflection; a stabilizer of order 8 is
cyclic (C8) or dihedral (D4); one of order 16 is dihedral (D8). For a subgroup H of B_n
let F(H) be the number of cycles C with H ≤ Stab(C), with H acting on C in a prescribed way
(for a Klein group: with a prescribed element as the half-turn). Let k_c(L) be the number of
cyclic subgroups of order 4 of L and k_V(L) the number of Klein groups in L that contain the
half-turn: k_c = 1 for C4, C8, D4 and D8 (0 otherwise), and k_V = 1 for K, 2 for D4, 4 for D8
(0 otherwise).

*Cyclic kind.* Counting the pairs (C, H) with H ≤ Stab(C) cyclic of order 4 (such H act by
rotations, without fixed vertex by Lemma Q0) gives Σ_H F(H) = Σ_O |B_n| k_c(L_O)/|L_O|;
grouping the H into conjugacy classes of size |B_n|/|N(H)| gives
Σ_[H] 4 F(H)/|N(H)| = Σ_O 4 k_c(L_O)/|L_O|.

*Klein kind* (ordered pairs, so that no normalizer of a marked group is needed; this
derivation replaces an earlier one in terms of |N(K)|, as asked in the review of 2026-12-06,
revision 6). For a fixed-point-free involution g and an involution s ∈ C(g) \ {1, g} with s and
sg fixed-point-free, let F(g, s) be the number of cycles on which g acts as the half-turn and
s as a reflection. For a cycle C, the pairs (g, s) with this property are: g the half-turn of
C (the only rotation of order 2) and s any reflection in Stab(C), provided that Stab(C)
contains the half-turn (the half-turn commutes with every reflection, and no element ≠ 1 of
Stab(C) has a fixed vertex, Lemma Q0). Each reflection lies in exactly one Klein group with the
half-turn, so there are 2 k_V(Stab(C)) such pairs. Hence
Σ_(g,s) F(g, s) = Σ_O |B_n| · 2 k_V(L_O)/|L_O|, and grouping the pairs by the conjugacy class
of g (of size |B_n|/|C(g)|; conjugation permutes the pairs and preserves F),
Σ_[g] (2/|C(g)|) Σ_s F(g, s) = Σ_O 4 k_V(L_O)/|L_O|, where g is a fixed representative of its
class and s runs over the involutions above. Each marked Klein group appears twice, as (g, s)
and (g, sg).

Together the two sums count every orbit with stabilizer L with weight
w(L) = 4 (k_c(L) + k_V(L))/|L|: 1 for C4 and K, 1/2 for C8, 3/2 for D4, 5/4 for D8, and 0 if
|L| ≤ 2. Hence

    O_4 = Σ_[H cyclic] 4 F(H)/|N(H)| + Σ_[g] (2/|C(g)|) Σ_s F(g, s) − O_8^(C8)/2 − O_8^(D4)/2
          − O_16/4 − O_8^(D4) − O_16,

the formula evaluated by `combine4.py` (`experiments/2026-12-05-order-four/README.md`).
The reflections in K reverse an edge of the cycle: a reflection that fixes a vertex x of C
is an involution of B_n fixing x, and such an involution fixes at least 2^⌈n/2⌉ > 2 vertices,
all of them on C, while a reflection of C fixes at most two vertices of C.

<a id="quotients"></a>
## The quotient correspondences behind R4 (and the Burnside check)

This section proves the correspondences used by `prep4.py`, `prep2.py`, `count4.c` and
`fdp.cpp`. Throughout, n ≥ 3, N = 2^n, and a Hamiltonian cycle C of Q_n is written by
positions, C = (c_0, …, c_(N−1)) with indices modulo N. Every g ∈ Stab(C) acts on C as an
element of the dihedral group of the N-cycle (proof of R1): a rotation c_t ↦ c_(t+k) or a
reflection c_t ↦ c_(k−t).

**Lemma Q0.** Let g ∈ B_n be an involution with a fixed vertex. Then g fixes no Hamiltonian
cycle of Q_n.

*Proof.* Write g(x) = P(x) ⊕ t with P a coordinate permutation; P is linear over GF(2) and
P² = 1. If g(x₀) = x₀, then g(x₀ ⊕ y) = x₀ ⊕ P(y), so the fixed vertices of g are x₀ ⊕ ker(P − 1),
a set of size 2^(n−c) ≥ 2^⌈n/2⌉ ≥ 4, where c ≤ ⌊n/2⌋ is the number of transpositions of P.
If g ∈ Stab(C), g acts on C as a rotation or a reflection of order 2. A non-trivial rotation
of C fixes no vertex of C, and a reflection fixes at most two; since C contains every vertex,
g fixes at most two vertices, a contradiction. ∎

Consequently every non-trivial element of a stabilizer that acts on C as a rotation is fixed-
point-free on V(Q_n), and so is every reflection in a stabilizer (n ≥ 3).

**Quotients.** Let H ≤ B_n be a subgroup of order m whose non-trivial elements have no fixed
vertex. The quotient Q_n/H is the multigraph whose vertices are the H-orbits of vertices
(M = N/m of them) and whose edges are the H-orbits of those edges of Q_n that join two
different vertex orbits. If {x, y} is such an edge and h{x, y} = {x, y} with h ∈ H, then
hx = x (hx = y is impossible, as x and y lie in different orbits), so h = 1: every such edge
orbit has m edges, and each vertex of the orbit of x lies on exactly one of them. Edges inside
one vertex orbit are not edges of the quotient. Choose a representative r_i in every vertex
orbit i.

**Lemma Q1 (rotations).** Let H = ⟨h⟩ be cyclic of order m ∈ {2, 4}, acting freely on the
vertices. For an edge orbit e between vertex orbits i ≠ j let λ_i(e) ∈ Z_m be defined by
{r_i, h^(λ_i(e)) r_j} ∈ e; then λ_j(e) = −λ_i(e). The holonomy of a cycle D of Q_n/H, traversed
in one direction, is the sum of the λ along it; whether it generates Z_m (that is, whether it
is odd) does not depend on the direction or the starting vertex. Then C ↦ {H-orbits of the
edges of C} is a bijection from the Hamiltonian cycles C of Q_n such that H ≤ Stab(C) and h
acts on C as a rotation, onto the Hamiltonian cycles of Q_n/H with odd holonomy.

*Proof.* Lifting: if a walk in Q_n is at h^a r_i and follows the edge of e at that vertex, it
arrives at h^(a + λ_i(e)) r_j (apply h^a to {r_i, h^(λ_i(e)) r_j}). Hence the lift from r_i of a
closed walk of the quotient ends at h^u r_i, u its holonomy.

Let C be as stated. h acts as a rotation of order m, by kN/m positions with k a unit modulo
m. The vertex orbits are {c_t, c_(t + N/m), …}, so c_0, …, c_(M−1) lie in distinct orbits and
meet all of them. The edge {c_t, c_(t+1)} joins different orbits, since c_(t+1) = h^j c_t would
give 1 ≡ jkN/m (mod N), impossible because N/m ≥ 2. Its orbit is {{c_(t + jN/m), c_(t+1 + jN/m)}}
⊂ C. So the edge set of C is the union of the M edge orbits of the edges {c_t, c_(t+1)},
0 ≤ t < M, which are distinct, and their images form a closed walk through each vertex of the
quotient exactly once, a Hamiltonian cycle D (we assume M ≥ 3, which holds for n ≥ 3 when
m = 2 and for n ≥ 4 when m = 4). Lifting D from c_0 gives c_0, …, c_M, and
c_M = h^u c_0 with h^u the rotation by N/m, a generator of H; so the holonomy is odd.

Conversely, let D be a Hamiltonian cycle of the quotient with odd holonomy u. Lift it from a
vertex x: after M steps the walk is at h^u x, after jM steps at h^(ju) x; since u generates
Z_m the walk first closes after mM = N steps. In round j it visits h^(ju) times the vertices of
round 0, one from each orbit, so the N vertices are distinct and the walk is a Hamiltonian
cycle C. Its edges are the h^(ju)-images of the edges of round 0, that is, the union of the
edge orbits of D. So C is H-invariant, h^u shifts it by M positions (a rotation), and h is a
power of h^u. The two maps are inverse to each other, since C is the union of the orbits of
its edges and D is recovered from C as that set of orbits. ∎

For m = 4 every subgroup of order 4 of the dihedral group that is cyclic consists of
rotations, so Lemma Q1 counts all cycles with H ≤ Stab(C); for m = 2 it counts the cycles on
which h is the half-turn.

**Counting with signs (count4.c).** A Hamiltonian cycle of the quotient with M ≥ 3 vertices
gives two closed walks of length M from a fixed vertex that visit every vertex. With the
weights 1 and χ(e) = (−1)^(λ(e)) on the directed edges, the walk sums W_1 and W_χ are therefore
2(#even + #odd) and 2(#even − #odd), and F(H) = #odd = (W_1 − W_χ)/4. `fdp.cpp` instead counts
the Hamiltonian cycles of the quotient directly, keeping the parity of the number of edges
with odd λ.

**Lemma Q2 (one reflection).** Let g ∈ B_n be a fixed-point-free involution and A the set of
vertex orbits {x, g(x)} with x ~ g(x). Then the Hamiltonian cycles of Q_n on which g acts as a
reflection correspond bijectively to the Hamiltonian paths of Q_n/⟨g⟩ (unoriented) whose two
end vertices lie in A.

*Proof.* Let g act on C as a reflection; it has no fixed vertex, so after renumbering
g(c_t) = c_(1−t), and g fixes exactly the edges {c_0, c_1} and {c_(N/2), c_(N/2+1)}. The orbits are
{c_t, c_(1−t)}, represented by c_1, …, c_(N/2) without repetition, and the edges {c_t, c_(t+1)},
1 ≤ t < N/2, join different orbits and lie in different edge orbits (the orbit of such an edge
is {it, its image {c_(1−t), c_(−t)}}). So they project to a Hamiltonian path of the quotient from
[c_1] to [c_(N/2)], and both ends lie in A, as c_1 ~ c_0 = g(c_1) and c_(N/2) ~ c_(N/2+1) = g(c_(N/2)).
Conversely, let [v_1], …, [v_M] (M = N/2) be a Hamiltonian path of the quotient with both ends
in A. The property x ~ g(x) is constant on an orbit, so v_1 ~ g(v_1) for the lift v_1, …, v_M
of the path from any v_1 in its orbit, and also v_M ~ g(v_M). Then v_1, …, v_M, g(v_M), …,
g(v_1) is a Hamiltonian cycle of Q_n reversed by g, its edge set is the union of the edge
orbits of the path and the two g-invariant edges {v_1, g(v_1)}, {v_M, g(v_M)}, and lifting from
g(v_1) gives the same cycle. The cycle determines the path as the set of edge orbits of its
edges that join different orbits. ∎

`prep2.py` writes this as a count of paths with both ends in A, in which every unoriented path
is counted once in each direction; the number of cycles is half of it.

**Lemma Q3 (Klein groups).** Let V = {1, g, s, sg} ≤ B_n be a Klein group whose three
involutions have no fixed vertex, and let A_s = {[x] : x ~ s(x)}, A_sg = {[y] : y ~ sg(y)}
(vertex orbits of V). Then the Hamiltonian cycles of Q_n on which g acts as the half-turn and s
as a reflection correspond bijectively to the Hamiltonian paths of Q_n/V oriented from a
vertex in A_s to a vertex in A_sg.

*Proof.* Let C be such a cycle; after renumbering s(c_t) = c_(1−t) and g(c_t) = c_(t + N/2), so
sg(c_t) = c_(1 − N/2 − t). Then s fixes the edges {c_0, c_1}, {c_(N/2), c_(N/2+1)}, and sg fixes
{c_(N/4), c_(N/4+1)}, {c_(3N/4), c_(3N/4+1)}. The orbit of c_t is {c_t, c_(1−t), c_(t+N/2),
c_(1−t+N/2)}; for 1 ≤ t ≤ N/4 these four index sets are [1, N/4], [1 − N/4, 0], [N/2 + 1, 3N/4],
[N/4 + 1, N/2] modulo N, disjoint, so c_1, …, c_(N/4) represent all orbits once. As in Lemma Q2
the path c_1, …, c_(N/4) projects to a Hamiltonian path of Q_n/V from [c_1] ∈ A_s to
[c_(N/4)] ∈ A_sg. The orientation is determined by C: the first end is the orbit containing the
s-invariant edges of C, the last the orbit containing the sg-invariant edges.

Conversely, let [v_1], …, [v_M] (M = N/4) be such an oriented path and v_1, …, v_M a lift. The
conditions x ~ s(x) and x ~ sg(x) are constant on orbits (V is abelian), so v_1 ~ s(v_1) and
v_M ~ sg(v_M). The sequence

    v_1, …, v_M,  sg(v_M), …, sg(v_1),  g(v_1), …, g(v_M),  s(v_M), …, s(v_1)

is a closed walk: consecutive blocks are joined by the edges {v_M, sg(v_M)},
{sg(v_1), g(v_1)} = sg{v_1, s(v_1)}, {g(v_M), s(v_M)} = g{v_M, sg(v_M)} and {s(v_1), v_1}. It visits
each orbit four times, once in each block, at four different points, so it is a Hamiltonian
cycle. Its positions are 1, …, M, then M + 1, …, 2M, and so on; g maps position i to
position i + N/2, and s maps position i to position 1 − i. Its edge set is the union of the
edge orbits of the path and the V-orbits of {v_1, s(v_1)} and {v_M, sg(v_M)}, so it does not
depend on the lift. The two constructions are inverse to each other. ∎

If V ≤ Stab(C), exactly one of g, s, sg acts as the half-turn (the half-turn is the only
rotation of order 2) and the other two as reflections, which have no fixed vertex by Lemma Q0.
This is why the formula for R4 sums over the marked groups (V, g) with g the half-turn, and why
`prep4.py` omits the pairs in which s or sg has a fixed vertex.

**Completeness of the conjugacy classes.** `prep4.py` and `prep2.py` take one representative
of every signed cycle type of B_n and compute normalizers and centralizers by running over
all of B_n. That every signed cycle type is a single conjugacy class is standard; we did not
rely on a reference but checked it for 4 ≤ n ≤ 7 (`classcheck.py`: for each of the 20, 36,
65 and 110 types, the conjugacy class of the representative, generated by breadth-first
search with generators of B_n, has exactly as many elements as the type). The pieces of the
C(g)-orbits on the involutions s in `prep4.py` need not be whole orbits; since F(g, s) is
constant on each orbit, the weighted sum over pieces is the sum over all s.

<a id="exactness"></a>
## Exactness of the counts of R4, and why R5 needs no bound on them

`count4.c` computes W_1 and W_χ modulo 2^64 and then divides W_1 − W_χ by 4, so it determines
F(H) modulo 2^62; the path counts are determined modulo 2^64. These residues alone already
prove R5, with no bound on the size of the counts. Write the formula of R4 as

    O_4 = Σ_j q_j F_j − R,

where F_j are the 46 counts, q_j ∈ Q are the coefficients 4/|N(H)| and 2w/|C(g)|, and R is
the term from R2. Every |N(H)| and |C(g)| divides |B_7| = 2^11 · 3² · 5 · 7, so the denominator
of each q_j is 2^(e_j) times an odd number, with e_j ≤ 11. Let ℓ_j be the residue computed for F_j
and Z_(2) the rationals with odd denominator. Then F_j = ℓ_j + 2^62 k_j with k_j an integer, and

    O_4 − (Σ_j q_j ℓ_j − R) = Σ_j q_j 2^62 k_j ∈ 2^(62 − 11) Z_(2).

Hence O_4 modulo 2^51 is determined by the residues: two integers that are both congruent in
Z_(2) to Σ_j q_j ℓ_j − R modulo 2^51 are congruent modulo 2^51. In particular O_4 is even,
which is all that R5 uses.

Much less suffices for R5, which needs only the parity of T = Σ_j q_j F_j (proof of R5). The
46 coefficients q_j have 2-adic valuation at least −9 (computed from the jobs; `combine4.py`
prints the bound), so if r_j = F_j mod 2^10, then T − Σ_j q_j r_j = Σ_j q_j (F_j − r_j) ∈
2Z_(2), and the counts modulo 2^10 determine the parity of T. For n = 7,
Σ_j q_j r_j = 154 (`certificate.py`, output `certificate_n7.txt`, which lists every q_j and
r_j), so T is even. An independent check of R5 therefore needs the 46 counts only modulo
2^10. (Before the review of revision 6, the argument went through O_4: for n = 7,
R = #O8(C8)/2 + 3 #O8(D4)/2 + 5 #O16/4 = 5925254 is even, so O_4 ≡ T (mod 2) and O_4 is even;
the reduction to residues modulo 2^10 was pointed out in the review of 2026-12-06.)

<a id="zero-counts"></a>
**Zero counts.** Let H = ⟨h⟩ be cyclic of order 4 acting freely, h(x) = P(x) ⊕ t. If t has
odd weight, then F(H) = 0. Proof: Q_n is bipartite with colour classes the vertices of even
and of odd weight, and the positions of a Hamiltonian cycle C = (c_0, …, c_{N−1}) alternate
between them, so c_i and c_j have the same colour if and only if i ≡ j (mod 2). The map h
changes the parity of the weight of every vertex, since P preserves weight and t has odd
weight. If H ≤ Stab(C), then h acts on C as a rotation by kN/4 positions (Lemma Q1; every
element of order 4 of a dihedral group is a rotation), an even number since N/4 = 2^(n−2) is
even for n ≥ 3, so c_i and h(c_i) = c_{i+kN/4} have the same colour, a contradiction. ∎
The parity of the weight of t is the parity of the number of negative cycles of the signed
cycle type of h: the weight of t is the sum over the cycles of P of the weight of t on the
cycle, whose parity is the sign of the cycle. For n = 7 exactly 11 of the 22 cyclic classes
have an odd number of negative cycles, and these are exactly the 11 jobs with F = 0
(`combine4.py` checks the implication for n = 4 to 7). For the Klein-group jobs no such
case arises: a P job has non-empty start and end sets, so x ~ s(x) for some x, which forces s
(and likewise sg) to exchange the colour classes, that is, to have odd weight, and then g =
s · sg has even weight, as a half-turn (rotation by N/2 positions) must.

The exact value of O_4 in R4 needs the counts themselves. They are determined by a second
residue and a trivial bound. Let d ≤ n be the largest degree of the quotient multigraph,
counted with multiplicities (a vertex orbit is joined to other orbits by at most n edges at
its representative) and M ≤ 32 its number of vertices. A C count is at most the number of
Hamiltonian cycles of the quotient, which is at most the number of closed walks of length M
from vertex 0, at most d^M; a P count is at most the number of walks of length M − 1 from the
start set, at most M d^(M−1). For n = 7 both are below 32 · 7^31 < 2^93. `count4.c` compiled
with `-DMODP` gives the counts modulo the prime p = 2^61 − 1 (the division by 4 becomes
multiplication by the inverse of 4); together with the residues modulo 2^62 or 2^64 the
Chinese remainder theorem gives each count modulo 2^62 p > 2^122 > 2^93, hence exactly
(`crt4.py`). Independently, `fdp.cpp` computes counts as sums of non-negative integers with a
check on every addition, so its results are exact; where it completed, it agrees
(`results.md#r4`).

<a id="burnside"></a>
## The Burnside check

By Burnside's lemma the number of orbits of B_n on Hamiltonian cycles is
(1/|B_n|) Σ_g Fix(g). By Lemma Q0 and R1, Fix(g) = 0 unless g = 1, g is a fixed-point-free
involution (the first sum, over its conjugacy classes [g]), or g has order 4 or 8 and acts
by rotations (the other sums, over conjugacy classes [H] of the cyclic groups; order 16 is
excluded for n ≤ 7 by R1, part 2, which bounds the rotations by 2^(⌊log₂ n⌋ + 1) = 8). Hence

    |B_n| · #orbits = a(n) + Σ_[g] |[g]| (F_half(g) + F_refl(g))
                      + Σ_{[H] : |H| = 4} 2 (|B_n|/|N(H)|) F(H) + Σ_{[H] : |H| = 8} 4 (|B_n|/|N(H)|) F(H),

with F_half and F_refl the counts of Lemmas Q1 (m = 2) and Q2, the order-4 counts of R4's
computation, and the order-8 counts of R2. (Every element of B_n is conjugate to its odd
powers, since they have the same signed cycle type, so a class of cyclic subgroups of order
4 or 8 contains 2 or 4 generators of each subgroup.) Knowing the numbers of orbits with
stabilizers of order 4, 8 and 16, the same sum also gives the number of orbits with
stabilizer of order 2, since Σ_(g ≠ 1) Fix(g) = |B_n| Σ_O (|Stab(O)| − 1)/|Stab(O)|.
`burnside.py` evaluates this.
