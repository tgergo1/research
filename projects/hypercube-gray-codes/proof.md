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

The proofs of R1 to R6 below were written by an AI system (`ai-contributions.md#ai-1` and
later entries) and checked by the researcher on 2026-12-06 (`research-log.md`). The proofs of
R7 to R17 were written by an AI system (`ai-contributions.md#ai-7` to `#ai-10`). The researcher
checked them on 2026-12-07: the proof of R14 was found complete; the gaps found in the proofs of
R7, R9, R11, R12, R15 and R17 were corrected the same day (`ai-contributions.md#ai-13`,
`research-log.md`), and the researcher re-checked the corrected proofs the same day.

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

*Part 4 (self-contained proof; bound first proved by [`GregorMerinoMutze2022`], Lemma 3.2).* Let
n ≥ 3 and let R be the group of rotations in Stab(C), of order |R| = 2^k (part 2). By part 2,
k ≤ ⌊log₂ n⌋ + 1. If n is not a power of 2, then ⌊log₂ n⌋ + 1 = ⌈log₂ n⌉ and there is nothing
more to prove. Suppose therefore that n = 2^m with m ≥ 2 (since n ≥ 3), so ⌊log₂ n⌋ + 1 = m + 1
and ⌈log₂ n⌉ = m; we must rule out k = m + 1, that is, |R| = 2^(m+1) = 2n.

Assume for a contradiction that R contains a generator g(x) = P(x) ⊕ t of order 2^(m+1) = 2n.
Every cycle of the coordinate permutation P has a 2-power length l_i ≤ n = 2^m. If every cycle of
P had length at most 2^(m−1), then P^(2^(m−1)) = 1, so g^(2^(m−1)) would be a pure translation
and g^(2^m) = 1, contradicting ord(g) = 2^(m+1). Since Σ l_i = n = 2^m, P must consist of a single
cycle of length n = 2^m. Because P permutes all n coordinates transitively in one cycle, every
coordinate of g^n(x) equals the corresponding coordinate of x plus Σ_(j=1)^n t_j (modulo 2). If
t had even Hamming weight, g^n would be the identity, again contradicting ord(g) = 2^(m+1); hence
t has odd Hamming weight, so g reverses the Hamming-weight parity of every vertex of Q_n.

On the other hand, g acts on C = (c_0, …, c_(N−1)) as a rotation by jN/(2n) = j · 2^(n − m − 1)
positions for some odd integer j. Because m ≥ 2, n = 2^m ≥ m + 2 > m + 1, so 2^(n − m − 1) is an
even integer. Along any Hamiltonian cycle of the bipartite graph Q_n, consecutive vertices have
opposite Hamming-weight parity, so c_i and c_(i + s) have the same Hamming-weight parity whenever
s is even. Thus c_0 and g(c_0) = c_(j · 2^(n − m − 1)) have the same Hamming-weight parity,
contradicting that g reverses Hamming-weight parity. Therefore k ≤ ⌈log₂ n⌉, |Stab(C)| ≤ 2|R| ≤
2^(⌈log₂ n⌉ + 1), and as in part 3 every orbit size |B_n|/|Stab(C_O)| is divisible by
2^n n! / 2^(⌈log₂ n⌉ + 1) = 2^(n − ⌈log₂ n⌉ − 1) n!. For n = 2 (m = 1), n − m − 1 = 0 so N/(2n) = 1
is odd, and indeed B_2 of order 8 fixes the unique 4-cycle Q_2. ∎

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

<a id="proof-of-r7"></a>
## Proof of Theorem R7: general quotient correspondences, wreath-product normalizers, and Möbius recurrences

Throughout, let n ≥ 3 and N = 2^n.

*1. Free vertex action of stabilizers.* Let C be a Hamiltonian cycle of Q_n and H ≤ Stab(C). By
Theorem R1, part 1, H is a 2-group. Suppose h ∈ H \ {1} fixed a vertex x ∈ V(Q_n). Since ord(h) =
2^a with a ≥ 1, the element g = h^(2^(a−1)) ∈ H has order 2 and also fixes x, contradicting
Lemma Q0. Hence every subgroup H ≤ Stab(C) acts freely on V(Q_n).

*2. Arbitrary cyclic rotation subgroups (Lemma Q1′).* Let H = ⟨h⟩ ≤ B_n be cyclic of order m = 2^r
(r ≥ 1) acting freely on V(Q_n), with M = N/m = 2^(n−r) ≥ 3. The proof of Lemma Q1 uses about m
only that N/m ≥ 2, M ≥ 3, and that the generators of Z_m are the odd residues (since m = 2^r is a
power of 2, u ∈ Z_(2^r) generates Z_(2^r) if and only if gcd(u, 2^r) = 1, that is, u ≡ 1 (mod 2)).
Hence C ↦ {H-orbits of edges of C} is a bijection from the Hamiltonian cycles C of Q_n with
H ≤ Stab(C) on which h acts as a rotation, onto the Hamiltonian cycles of Q_n/H whose Z_(2^r)-
holonomy is odd. Because parity in Z_(2^r) is detected by the single character χ(e) = (−1)^(λ(e)),
the identity F(C_(2^r); H) = (W_1 − W_χ)/4 holds unchanged for every r ≥ 1 with M ≥ 3. Moreover, by
Theorem R1, part 4, if H ≤ Stab(C) then r ≤ ⌈log₂ n⌉ ≤ n − 1 (as n ≥ 3), so N/m = 2^(n−r) is always
even; the bipartition argument of `zero-counts` therefore implies F(C_(2^r); H) = 0 whenever the
translation part t of h has odd Hamming weight.

*3. Arbitrary dihedral subgroups (Lemma Q3′).* Let r ≥ 2 and let h, s ∈ B_n satisfy ord(h) = 2^r,
s² = 1, shs = h^(−1), such that D = ⟨h, s⟩ has order 2^(r+1), all involutions of D (namely
z = h^(2^(r−1)) and sh^j for 0 ≤ j < 2^r) have no fixed vertex in V(Q_n), and M = N/2^(r+1) ≥ 2.
First, every non-identity element of D has an involution power, so D acts freely on V(Q_n). Next,
let C be an unoriented Hamiltonian cycle of Q_n such that D ≤ Stab(C) with h acting as a rotation
of order 2^r by ±2M positions (2M = N/2^r). Because r ≥ 2, 2M ≢ −2M (mod N), so a unique
orientation C = (c_0, …, c_(N−1)) satisfies h(c_i) = c_(i + 2M). In that orientation, s reverses
exactly two opposite edges of C, exchanged by the central half-turn z = h^(2^(r−1)) (which shifts
indices by N/2). Choosing {c_0, c_1} to be either of those two edges with s(c_0) = c_1 gives
s(c_i) = c_(1−i) for all i, and therefore (hs)(c_M) = h(c_(1−M)) = c_(M+1). The D-orbit of c_i is
{c_(i+2Mj), c_(1−i+2Mj) : j ∈ Z}; for 1 ≤ i, i′ ≤ M, i′ ≡ i (mod 2M) forces i′ = i, and
i′ ≡ 1 − i (mod 2M) is impossible since 2 ≤ i + i′ ≤ 2M. Thus (v_1, …, v_M) =
(c_1, …, c_M) is a walk in Q_n visiting each of the M D-orbits once, with v_1 ~ s(v_1) and
v_M ~ (hs)(v_M); the two choices of s-reversed edge give two such walks (v_1, …, v_M) and
(zv_1, …, zv_M).

Conversely, for any walk (v_1, …, v_M) in Q_n visiting each D-orbit once with v_1 ~ s(v_1) and
v_M ~ (hs)(v_M), concatenating the 2^r blocks

    h^j(v_1), …, h^j(v_M), (h^(j+1) s)(v_M), …, (h^(j+1) s)(v_1)    (0 ≤ j < 2^r)

produces a closed walk of length 2^r · 2M = N: consecutive entries within each half-block are
adjacent because h^j, h^(j+1) s ∈ B_n; the middle step joins h^j(v_M) to h^j((hs)(v_M)), adjacent
since v_M ~ (hs)(v_M); the step from block j to block j + 1 joins h^(j+1)(s(v_1)) to h^(j+1)(v_1),
adjacent since s(v_1) ~ v_1; and the N vertices are the disjoint D-orbits D · v_i (1 ≤ i ≤ M),
hence distinct. On the resulting cycle C, h shifts by +2M and s maps position i to 1 − i. Passing
to the central half-turn quotient Q̃ = Q_n/⟨z⟩ (whose vertices have size 2, since z is central in D:
szs = sh^(2^(r−1))s = h^(−2^(r−1)) = z) identifies each pair (v_1, …, v_M) and (zv_1, …, zv_M) into
a single walk of the multigraph Q̃ from {[x]_z : x ~ s(x)} to {[y]_z : y ~ (hs)(y)} visiting each
D-orbit once. Walks in Q̃ are edge-walks (sequences of vertices together with the edges used): Q̃ has
parallel edges whenever d_H(x, z(x)) = 2 (for example h = (2−)(1+)(1−) on Q_4), and the two lifts
of an edge of Q̃ are distinct edges of Q_n. Note that x ~ s(x) forces dist(x, s(x)) = 1, so s (and likewise hs) must have
signed cycle type with exactly one `(1−)` cycle (and zero `(L−)` cycles for L ≥ 2).

*4. Wreath-product centralizers and normalizers.* Identify B_n ≅ Z_2 ≀ S_n. Every element h ∈ B_n
decomposes the coordinate set {1, …, n} into disjoint signed cycles of types (L, s) ∈ Z_+ × {0, 1},
with multiplicity μ_(L,s). Two elements are conjugate in B_n if and only if they have the same
multiset of signed cycle types. Any b ∈ C_(B_n)(h) must map each cycle of type (L, s) of h to a
cycle of the same type (L, s). On a single positive cycle (L, 0), the centralizer in B_L consists
of the L powers of the cycle permutation together with the L compositions with the all-ones bit
flip on that cycle, of order 2L; on a single negative cycle (L, 1), h restricted to the block has
order 2L and generates its own centralizer in B_L, again of order 2L. Across μ_(L,s) blocks of
type (L, s), C_(B_n)(h) acts as the wreath product of that block centralizer with S_(μ_(L,s)),
giving

    |C_(B_n)(h)| = Π_(L,s) (2L)^(μ_(L,s)) · (μ_(L,s))!.

If ord(h) = 2^r (r ≥ 1), every odd power h^u (u ∈ (Z/2^r Z)^×, 2^(r−1) choices) has the same
signed cycle type as h (raising a cycle (L, s) with L = 2^a to an odd power u preserves both its
length L and its sign s·u mod 2 = s), so h is conjugate in B_n to all 2^(r−1) generators of ⟨h⟩.
The conjugation homomorphism N_(B_n)(⟨h⟩) → Aut(⟨h⟩) ≅ (Z/2^r Z)^× is therefore surjective with
kernel C_(B_n)(h), yielding |N_(B_n)(⟨h⟩)| = 2^(r−1) |C_(B_n)(h)|.

*5. Recursive Möbius formulas.* Let r ≥ 2. Here F(C_(2^r); H) denotes the number of Hamiltonian
cycles C of Q_n with H ≤ Stab(C) on which h acts as a rotation (by part 2 it equals (W_1 − W_χ)/4
when M = 2^(n−r) ≥ 3, that is, r ≤ n − 2). For h with ord(h) = 2^r and s ∈ B_n, let W(h, s) be the
number of unoriented Hamiltonian cycles C of Q_n with ⟨h, s⟩ ≤ Stab(C) on which h acts as a rotation
by ±2M positions (2M = N/2^r), if s² = 1 and ⟨h, s⟩ ≅ D_(2^r) acts freely on V(Q_n), and W(h, s) = 0
otherwise. By part 3, W(h, s) = W_Q̃(h, s), the walk count in Q̃ = Q_n/⟨z⟩, whenever
M = N/2^(r+1) ≥ 2, that is, r ≤ n − 2. Define

    Σ_(C_(2^r))(n) = Σ_([H] ≅ C_(2^r)) 2^r F(C_(2^r); H) / |N_(B_n)(H)|,
    Σ_(D_(2^r))(n) = Σ_([h] : ord(h) = 2^r, ⟨h⟩ free) (1 / |C_(B_n)(h)|) Σ_(s ∈ β_(−1) C_(B_n)(h)) W(h, s),

where β_(−1) h β_(−1)^(−1) = h^(−1). Only the involutions s of the coset with ⟨h, s⟩ free contribute;
the coset may contain elements of order 4 or 8 (for example, in B_4 with h = (2−)(1+)^2, 8 of its 32
elements have order 4), and these contribute 0. (Corrected 2026-12-07 after the researcher's review:
the earlier text summed the walk count of part 3 over the whole coset, where it is undefined for
non-involutions, and did not cover r ≥ n − 1, where M < 2. The dihedral job generator
`prep_gen.py` already enumerates only involutions s, with ⟨h⟩ free and a single `(1−)` cycle in s
and in hs, so the computed counts are unaffected.)
Fix an orbit O of B_n on Hamiltonian cycles with stabilizer L.
- In Σ_(C_(2^r))(n): if L is cyclic C_(2^t) (t ≥ r, |L| = 2^t) or dihedral D_(2^t) (t ≥ r,
  |L| = 2^(t+1)), L contains a unique cyclic rotation subgroup of order 2^r, so O is counted with
  weight 2^r / |L| (namely 2^(r−t) for C_(2^t) and 2^(r−t−1) for D_(2^t)), and 0 otherwise.
  Comparing the coefficients at r and r + 1 gives

      Σ_(C_(2^r))(n) − (1/2) Σ_(C_(2^(r+1)))(n) = O_(2^r)^(C_(2^r))(n) + (1/2) O_(2^(r+1))^(D_(2^r))(n).

- In Σ_(D_(2^r))(n): if L is cyclic or |L| ≤ 2^r, no reflection or rotation of order 2^r exists in
  L, so weight is 0. If L ≅ D_(2^t) with t ≥ r (|L| = 2^(t+1)), then for each C ∈ O there are
  exactly 2 elements h̃ ∈ L shifting C by ±2M (one for each orientation of C) and 2^t reflections
  s̃ ∈ L, hence 2 · 2^t = |L| pairs (h̃, s̃) in L. Across all |B_n|/|L| cycles C ∈ O, there are
  (|B_n|/|L|) · |L| = |B_n| triples (C, h̃, s̃). All elements h̃ fall into one conjugacy class [h]
  of size |B_n|/|C_(B_n)(h)|, so a fixed representative h participates in |C_(B_n)(h)| pairs
  (C, s), contributing |C_(B_n)(h)| / |C_(B_n)(h)| = 1 to Σ_(D_(2^r))(n). Thus

      Σ_(D_(2^r))(n) = Σ_(t ≥ r) O_(2^(t+1))^(D_(2^t))(n),

  and subtracting at r + 1 gives O_(2^(r+1))^(D_(2^r))(n) = Σ_(D_(2^r))(n) − Σ_(D_(2^(r+1)))(n). ∎

<a id="proof-of-r9"></a>
## Proof of Theorem R9: valuation bifurcation of a(7), Q_7 involution reductions, and modular Cut-and-Count compression

*1. Exact modulo-16 bifurcation of a(7)/8!.* By Theorem R1, |Stab(C)| = 2^s with 0 ≤ s ≤ 4 for
every Hamiltonian cycle C of Q_7, and |B_7| = 2^7 · 7! = 16 · 8!. Grouping orbits by stabilizer
order gives

    a(7) / 8! = O_16(7) + 2 O_8(7) + 4 O_4(7) + 8 O_2(7) + 16 O_1(7).

Substituting the values O_16(7) = 1326 (R2), O_8(7) = 4166525 (R2), and O_4(7) = 5524199587634 (R4)
yields

    O_16(7) + 2 O_8(7) + 4 O_4(7) = 1326 + 8333050 + 22096798350536
                                  = 22096806684912 = 16 · 1381050417807 ≡ 0 (mod 16).

Hence a(7)/8! ≡ 8 O_2(7) (mod 16). Since v_2(8!) = 7:
- if O_2(7) is odd, then a(7)/8! ≡ 8 (mod 16), so v_2(a(7)) = 7 + 3 = 10 (exact valuation);
- if O_2(7) is even, then 16 · 8! = |B_7| = 645120 divides a(7), so v_2(a(7)) ≥ 11, and
  a(7)/|B_7| ≡ 1381050417807 + O_2(7)/2 + O_1(7) (mod 2).

*2. Classification and structural reductions of the Q_7 involution classes.* An involution g ∈ B_n
has signed cycles only of types `1+`, `1−`, and `2+` (since `(2−)` has order 4); write f, k, c for
their multiplicities, with f + k + 2c = n. Such g fixes a vertex of Q_n if and only if k = 0 (a
`1−` coordinate is flipped at every vertex; for k = 0 a conjugate of g fixes 0), so by Lemma Q0
only classes with k ≥ 1 can lie in a stabilizer; for n = 7 there are 16 classes with k ≥ 1.
- *Half-turn (`C`) jobs:* By `zero-counts` (m = 2, n ≥ 3), F_half(g) = 0 unless k is even. For
  n = 7, k ∈ {2, 4, 6} leaves 6 classes: `(5,2,0)`, `(3,4,0)`, `(1,6,0)`, `(3,2,1)`, `(1,4,1)`,
  `(1,2,2)`.
- *Reflection (`P`) jobs:* By Lemma Q2, F_refl(g) = 0 unless x ~ g(x) for some x ∈ V(Q_n). On each
  `1−` coordinate x and g(x) differ, so dist(x, g(x)) ≥ k; hence k = 1 is necessary (and
  sufficient, taking equal bits on each `2+` pair). For n = 7, f + 2c = 6 leaves 4 classes:
  `(6,1,0)`, `(4,1,1)`, `(2,1,2)`, `(0,1,3)`. The remaining 6 free involution classes (`k ∈ {3,5,7}`,
  including the antipodal map `(0,7,0)`) have F_half(g) = F_refl(g) = 0.

For `(n−2, 2, 0)` (type `(1+)^(n−2)(1−)^2`, n ≥ 3), taking orbit representatives with last bit 0
identifies V(Q_n/⟨g⟩) with V(Q_(n−1)); every edge along coordinate n − 1 is doubled into one even-
holonomy and one odd-holonomy edge, while all other edges of Q_(n−1) are single with even holonomy.
Any Hamiltonian cycle of Q_n/⟨g⟩ (M = 2^(n−1) ≥ 4, excluding 2-cycles) projects to a unique
Hamiltonian cycle D of Q_(n−1) crossing the coordinate-(n−1) cut an even number m(D) ≥ 2 times, and
of the 2^(m(D)) choices of parallel edges along D, half (2^(m(D)−1)) have odd total holonomy. Thus

    F_half((1+)^(n−2)(1−)^2) = Σ_(D ∈ H(Q_(n−1))) 2^(m(D) − 1),

and every cycle with m(D) ≥ 12 contributes a multiple of 2^11. For `(n−1, 1, 0)` (type
`(1+)^(n−1)(1−)`), V(Q_n/⟨g⟩) = V(Q_(n−1)) is the simple (n−1)-cube with A = V(Q_(n−1)), so the `P`
count equals the number of directed Hamiltonian paths of Q_(n−1) (OEIS A091299(n−1)); for n = 7,
fixing the initial 2-edge path (0, 1, 3) under B_6 gives A091299(6) = 64 · 6 · 5 · h_(0→1→3)(Q_6) =
2^7 · 15 · h_(0→1→3)(Q_6), so F_refl = 2^6 · 15 · h_(0→1→3)(Q_6).

*3. 2-bit Cut-and-Count parity reduction and F_2 rank of H_s.* Let G = (V, E) be a multigraph on
M ≥ 3 vertices with root r_0 ∈ V and edge parities λ(e) ∈ {0, 1}. For any 2-factor F ⊆ E with c(F)
connected components, a cut (V_0, V_1) of V with r_0 ∈ V_0 is consistent with F (no edge of F joins
V_0 to V_1) if and only if every component of F lies wholly in V_0 or wholly in V_1. Since the
component of r_0 must lie in V_0 and each of the remaining c(F) − 1 components has 2 choices, there
are 2^(c(F)−1) consistent cuts for F: 1 if c(F) = 1 (F is a Hamiltonian cycle) and an even number
if c(F) ≥ 2. Summing (−1)^0 = 1 modulo 2 over pairs (F, (V_0, V_1)) with odd total holonomy
Σ_(e ∈ F) λ(e) ≡ 1 (mod 2) therefore yields the exact parity of odd-holonomy Hamiltonian cycles.

Parallel edges of equal holonomy cancel in pairs. Let e ≠ e′ join the same two vertices with
λ(e) = λ(e′). Exchanging e and e′ is an involution without fixed points on the pairs (F,
(V_0, V_1)) in which F contains exactly one of e, e′; it preserves the total holonomy and the
consistency of the cut, so these pairs contribute 0 modulo 2. If F contains both, then {e, e′} is a
2-cycle component of F and, since M ≥ 3, c(F) ≥ 2, so F has an even number 2^(c(F)−1) of consistent
cuts. Hence deleting e and e′ does not change the count modulo 2, and in every bundle of parallel
edges the edges of each holonomy may be reduced modulo 2 before elimination. Edges of different
holonomy do not cancel: on a 4-cycle with one edge doubled into parallel edges of holonomy 0 and 1,
there is exactly one odd-holonomy Hamiltonian cycle, while deleting the pair leaves none.

In dynamic programming over an edge elimination order, an active frontier vertex v needs only 4
states (2 bits): `0` (degree 0 so far), `1` (degree 1 in V_0), `2` (degree 1 in V_1), and `3`
(degree 2, saturated). Indeed, every vertex must leave the frontier in state `3`, so it takes two
incident edges; choosing v's cut side at the moment of its first chosen edge (forced to V_0 if
v = r_0, forced to match its partner if the partner already has degree 1, and branching over V_0,
V_1 if both endpoints have degree 0) and discarding the cut side upon reaching degree 2 (since no
further incident edge can be chosen) is in bijection with consistent pairs (F, (V_0, V_1)).

Finally, for the (2s−1)!! × (2s−1)!! matching-gluing matrix H_s(M_1, M_2) = 1_[c(M_1 ∪ M_2) = 1] on
S′ = {0, …, 2s−1} (r_0 = 0), applying the same identity modulo 2 expresses H_s mod 2 as

    H_s(M_1, M_2) ≡ Σ_(U ⊆ S′ \ {0}) I(M_1 respects U) · I(M_2 respects U)   (mod 2),

which immediately gives rank_(F_2)(H_s) ≤ 2^(2s−1) (and hence rank_(F_2)(B_s) ≤ 2^(2s−1) for its
K_(s,s) submatrix). This factorization through the indicator matrix A_s(M, U) = I(M respects U)
does not give the sharper bound 2^(s−1): already rank_(F_2)(A_2) = 3 (the columns U = {1,2},
{1,3}, {2,3} form a permutation matrix). The sharper bound is a theorem of Cygan, Kratsch and
Nederlof (*J. ACM* **65** (2018), no. 3, 12:1–12:46, doi:10.1145/3148227; arXiv:1211.1506,
Corollary 3.5): H_s is their matchings connectivity matrix H_(2s), whose rank over F_2 is exactly
2^(s−1); since B_s is a principal submatrix, rank_(F_2)(B_s) ≤ 2^(s−1). Independently,
`snf_gluing.py` shows that rank_(F_2)(H_s) = rank_(F_2)(B_s) = 2^(s−1) and
rank_Q(H_s) = (2s−1)!! for 1 ≤ s ≤ 5. (Corrected 2026-12-07: an earlier version derived the
bound 2^(s−1) from a rank bound for A_s attributed to Bodlaender–Cygan–Kratsch–Nederlof (2015);
that rank bound for A_s is false.) ∎

<a id="proof-of-r11"></a>
## Proof of Corollary R11 (divisibility of a(8) and a(9))

*1. Case n = 8.* By Theorem R1, part 4 (`n = 8 ≥ 3`, `⌈log₂ 8⌉ = 3`), every Hamiltonian cycle C of
Q_8 has stabilizer order dividing 2^(3 + 1) = 16, i.e. |Stab_(B_8)(C)| ∈ {1, 2, 4, 8, 16}. Since
|B_8| = 2^8 · 8! = 16 · (16 · 8!), partitioning H(Q_8) into B_8-orbits gives

    a(8) = (16 · 8!) · (O_16(8) + 2 O_8(8) + 4 O_4(8) + 8 O_2(8) + 16 O_1(8)).

By Computation R8, O_16(8) = 22,122,320 = 16 · 1,382,645 ≡ 0 (mod 16). Therefore

    a(8) / (16 · 8!) ≡ 2 O_8(8)   (mod 4),

which is even regardless of O_8(8), so 2 · (16 · 8!) = 32 · 8! = 1,290,240 divides a(8). Moreover,
since O_8^(C_8)(8) = 88,261,561,764,984 = 8 · 11,032,695,220,623 by Computation R8, we have
2 O_8^(C_8)(8) ≡ 0 (mod 16), so a(8) / (16 · 8!) ≡ 2 O_8^(D_4)(8) (mod 4).

*2. Case n = 9.* By Theorem R1, part 4 (`n = 9 ≥ 3`, `⌈log₂ 9⌉ = 4`), every Hamiltonian cycle C of
Q_9 has stabilizer order dividing 2^(4 + 1) = 32, i.e. |Stab_(B_9)(C)| ∈ {1, 2, 4, 8, 16, 32}. Since
|B_9| = 2^9 · 9! = 32 · (16 · 9!), partitioning H(Q_9) into B_9-orbits gives

    a(9) = (16 · 9!) · (O_32(9) + 2 O_16(9) + 4 O_8(9) + 8 O_4(9) + 16 O_2(9) + 32 O_1(9)).

By Computation R8, O_32(9) = 36,777,920 = 64 · 574,655 ≡ 0 (mod 64). Therefore

    a(9) / (16 · 9!) ≡ 2 O_16(9)   (mod 4),

which is even regardless of O_16(9), so 2 · (16 · 9!) = 32 · 9! = 11,612,160 divides a(9). Moreover,
since O_16^(C_16)(9) = 4,114,368,379,228,704 = 32 · 128,574,011,850,897 by Computation R8, we have
2 O_16^(C_16)(9) ≡ 0 (mod 64), so a(9) / (16 · 9!) ≡ 2 O_16^(D_8)(9) (mod 4). ∎

In both cases the splittings O_8(8) = O_8^(C_8)(8) + O_8^(D_4)(8) and
O_16(9) = O_16^(C_16)(9) + O_16^(D_8)(9) use that, by Theorem R1, every stabilizer is a subgroup of a
dihedral group, and a subgroup of order 2^k ≥ 4 of a dihedral group is cyclic or dihedral (as in the
proof of Corollary R3). (Corrected 2026-12-07 after the researcher's review: the factorization of
O_16^(C_16)(9) was given as 512 · 8,035,875,740,681, which is false; v_2(O_16^(C_16)(9)) = 5. The
conclusion needs only that O_16^(C_16)(9) is even.)

<a id="proof-of-r12"></a>
## Proof of Theorem R12 (Hamiltonian path identities, reflection bijection, and dihedral dichotomy)

*1. Path-cycle and prefix-divisibility identities.* Every edge of Q_n changes Hamming-weight parity by 1
modulo 2; since a Hamiltonian path of Q_n (`n ≥ 1`) has `2^n − 1` edges (an odd integer), `wt(p(2^n − 1)) ≡
wt(p(0)) + 1 (mod 2)`, so paths starting at `0` end at odd Hamming weight (`parityV_end_eq_one_of_start_zero`).
The translation subgroup `{x ↦ x ⊕ v : v ∈ F_2^n}` of order `2^n` acts freely and transitively on starting
vertices while preserving cube adjacency, giving `A091299(n) = 2^n h_{0 -> *}(Q_n)`
(`dirPaths_eq_two_pow_mul_from_zero`). Two bijections `p_1, p_2 : Fin(2^n) ≃ V(Q_n)` determine the same
unordered path edge set iff `p_1⁻¹ ∘ p_2` has steps constantly `+1` or constantly `−1` (`pathEdgesOf_eq_iff`),
i.e., `p_2 = p_1` or `p_2 = p_1 ∘ rev` (distinct since `2^n ≥ 2`), giving `A091299(n) = 2 · A284673(n)`
(`dirPaths_eq_two_mul_undirPaths`). Partitioning `dirHamPaths(n)` (`n ≥ 2`) according to whether
`p(2^n − 1)` and `p(0)` are adjacent identifies adjacent-endpoint directed paths bijectively with cyclic
Hamiltonian sequences `c : ZMod(2^n) ≃ V(Q_n)`, of which each undirected cycle `C ∈ hamCycles(n)` admits
`2^(n+1)` (`2^n` starting vertices times `2` orientations since `2^n ≥ 4`, `card_isHamSeq_eq_two_pow_succ_mul_a`),
giving `A091299(n) = A006070(n) + 2^(n+1) a(n)` (`dirPaths_eq_nonCycleDirPaths_add`). Finally, for `n ≥ 2`
(`2^n ≥ 4`), the first two edges `(0, p(1))` and `(p(1), p(2))` flip distinct coordinates `(i_1, i_2)`
(`i_1 ≠ i_2` since `p(2) ≠ 0`), and coordinate permutations `S_n ≤ B_n` fixing `0` act transitively on the
`n(n − 1)` ordered pairs of distinct coordinates, partitioning `h_{0 -> *}(Q_n)` into `n(n − 1)` fibers of
equal cardinality (`mul_pred_dvd_dirPathsFromZero`).

*2. Universal `(1+)^n(1−)` coordinate-reflection bijection.* Let `n ≥ 2` (`n + 1 ≥ 3`) and let
`reflZero(n) : (b, x) ↦ (1 + b, x)` on `V(Q_(n+1))`. For any directed Hamiltonian path `p` of `Q_n`,
reflected Gray-code doubling `doubleHamSeq(p)` traverses `(0, p(0)), …, (0, p(2^n − 1)), (1, p(2^n − 1)), …,
(1, p(0))`, which is a valid Hamiltonian cycle of `Q_(n+1)` (`doubleDirHamPath_isHamSeq`) stabilized by
`reflZero(n)` (`edgesOf_doubleHamSeq_fixed_reflZero`), whose `x_0 = 0` facet edges equal `pathEdgesOf(p)`
(`zeroFacetEdges_doubleHamSeq`), and reversing `p` yields the same cycle edge set (`edgesOf_doubleHamSeq_rev`).
Conversely, if `C ∈ hamCycles(n + 1)` is fixed by `reflZero(n)`, then `reflZero(n)` has odd translation
parity (`wt = 1`), so it acts on `C` as a fixed-point-free reflection `c(z) ↦ c(2m + 1 − z)`
(`exists_dirHamPath_of_fixed_reflZero`). Shifting indices so `reflZero(n)(c_2(z)) = c_2(−1 − z)` and
`(c_2(0))_0 = 0`, no step `j -> j + 1` with `j + 1 < 2^n` can flip coordinate `0`: otherwise `c_2(j + 1)` and
`c_2(j)` agree on `Fin.tail` and differ in coordinate `0`, forcing `c_2(j + 1) = reflZero(n)(c_2(j)) =
c_2(−1 − j)` and hence `2(j + 1) ≡ 0 (mod 2^(n+1))`, impossible for `0 < 2(j + 1) < 2^(n+1)`. Thus `c_2(0), …,
c_2(2^n − 1)` stay in the `x_0 = 0` facet and form `(0, p(0)), …, (0, p(2^n − 1))` for a directed Hamiltonian
path `p` of `Q_n` with `C = edgesOf(doubleHamSeq(p))`, proving `card_fixed_reflZero_eq_undirPaths`.

*3. Dihedral reflection dichotomy and dual walk equality.* Write `h = affine(t_h, π_h)` (`ord(π_h) = 2^a`) and
`s = affine(t_s, π_s)` with `s² = (hs)² = 1`, `negFixedCoords(s) = {i_0}`, `negFixedCoords(hs) = {i_1}`.
- If `i_0 = i_1`, then `π_s(i_0) = i_0` and `(π_h π_s)(i_0) = i_0` give `π_h(i_0) = i_0`, while `t_s(i_0) = 1`
  and `t_h(i_0) + t_s(π_h⁻¹(i_0)) = 1` in `ZMod 2` give `t_h(i_0) = 0` (`same_negFixedCoord_imp_posFixed_of_mul`).
- If `i_0 ≠ i_1` and `i_1 = π_h^k(i_0)` for some `k ∈ Z`, then `π_s π_h^k π_s⁻¹ = π_h^(−k)` and `π_s(i_0) = i_0`
  give `(π_h π_s)(i_1) = π_h^(1−k)(i_0)`. Equating with `i_1 = π_h^k(i_0)` gives `π_h^(2k−1)(i_0) = i_0`. Since
  `2k − 1` is odd and `ord(π_h) = 2^a`, `gcd(|2k − 1|, 2^a) = 1`, so Bézout's identity yields `π_h(i_0) = i_0`
  and hence `i_1 = π_h^k(i_0) = i_0`, contradicting `i_0 ≠ i_1` (`disjoint_orbit_of_ne_fixed_dihedral`).
- Suppose further that `h` has a negative cycle `O` of length `2^b ≥ 2` (`Σ_(j ∈ O) t_h(j) = 1`) preserved by
  `π_s`. Identifying `O ≅ Z / 2^b Z` so `π_h(j) = j + 1`, `π_s` acts as `j ↦ c − j` and `π_h π_s` as
  `j ↦ (c + 1) − j`. Exactly one of `c, c + 1` is even (`= 2m mod 2^b`); let `u ∈ {s, hs}` be that reflection,
  fixing `m` and `m + 2^(b−1)` on `O`. From `h u h = u`, evaluating translations at `j ∈ O` gives
  `t_u(j) − t_u(j − 1) = t_h(j) + t_h(2m + 1 − j)` in `ZMod 2`. Summing over `j = m + 1, …, m + 2^(b−1)`
  telescopes the left-hand side to `t_u(m + 2^(b−1)) + t_u(m)` while `j` and `2m + 1 − j` partition `O`, so the
  right-hand side equals `Σ_(k ∈ O) t_h(k) = 1`. Hence `u` has a `(1−)` coordinate inside `O`, ruling out
  `i_0 = i_1 ∉ O`.
- For the dual walk identity, consider first `s'' = h⁻¹ s = s h`, which satisfies `h s'' = s` and
  `hs = h s'' h⁻¹` (`h ∈ C_(B_n)(h)`). Since `s` commutes with `z = h^(2^(r−1))` and belongs to `D`,
  `ψ([x]_z) = [s(x)]_z` is a `D`-orbit-preserving graph automorphism of `Q̃ = Q_n/⟨z⟩`. For any `x ∈ V(Q_n)`,
  `s(x) ~ (hs)(s(x)) = h(x)` holds iff `x ~ (sh)(x) = s''(x)`, so `ψ` maps `Ã_(s'')` bijectively onto `Ã_(hs)`
  and `Ã_s` onto `Ã_s`. Reversing a walk `(u_1, …, u_M)` from `Ã_s` to `Ã_(hs)` and applying `ψ` yields
  `(ψ(u_M), …, ψ(u_1))` from `Ã_(s'')` to `Ã_s = Ã_(h s'')`, proving `W_Q̃(h, s'') = W_Q̃(h, s)`. Conjugating by
  `h ∈ C_(B_n)(h)` carries `(h, s'')` to `(h, hs)` via the `D`-orbit-preserving cube automorphism `[x]_z ↦ [h(x)]_z`,
  giving `W_Q̃(h, hs) = W_Q̃(h, s'') = W_Q̃(h, s)`. Finally, every `c ∈ C_(B_n)(h)` commutes with `h`, so
  `c s c⁻¹ = s` if and only if `c (hs) c⁻¹ = hs`; thus `s` and `hs` have the same centralizer in
  `C_(B_n)(h)` and `|[hs]_(C_(B_n)(h))| = |[s]_(C_(B_n)(h))|`. (Corrected 2026-12-07 after the
  researcher's review: the conjugation by `h` gives only `|[hs]_(C_(B_n)(h))| = |[s'']_(C_(B_n)(h))|`.)

*4. Universal non-self-duality in non-power-of-2 dimensions.* Let `2^(r−1) < n < 2^r` (`r ≥ 2`) and `ord(h) = 2^r`.
Since every cycle of `π_h` has 2-power length `≤ n < 2^r` and `ord(h) ≤ 2 ord(π_h)`, `ord(π_h) = 2^(r−1)` and
`π_h` has a unique orbit `O_max` of cardinality `2^(r−1)` (as `2 · 2^(r−1) = 2^r > n`). Every orbit of size
`2^b ≤ 2^(r−2)` is traversed an even number `2^(r−1−b)` of times in `h^(2^(r−1))`, contributing `0` to its
translation; since `h^(2^(r−1)) ≠ 1`, `O_max` must be a negative cycle (`Σ_(j ∈ O_max) t_h(j) = 1`). Because
`π_s π_h π_s⁻¹ = π_h⁻¹`, `π_s` permutes `⟨π_h⟩`-orbits preserving cardinality, hence `π_s(O_max) = O_max`. By
the telescoping calculation of part 3 on `O = O_max`, the even-shift reflection among `{s, hs}` has its unique
`(1−)` coordinate in `O_max` (`|orb| = 2^(r−1)`), while the odd-shift reflection has no fixed point on `O_max`,
so its `(1−)` coordinate lies outside `O_max` (`|orb| ≤ n − 2^(r−1) < 2^(r−1)`). By
`orbit_card_eq_of_conj_dihedral` and `non_self_dual_maximal_dihedral` (and unconditionally without the
`h_ordπ`/`h_orb_max` premises in `non_self_dual_maximal_dihedral_unconditional`), any `g ∈ N_(B_n)(⟨h⟩)`
conjugating `s` to `hs` maps `i_0` to `i_1` and normalizes `⟨π_h⟩`, forcing
`|orb(i_0)| = |orb(i_1)| = 2^(r−1)` on two disjoint orbits, contradicting `2^(r−1) + 2^(r−1) = 2^r > n`. ∎

<a id="proof-of-r14"></a>
## Proof of Corollary R14 (divisibility of a(10) beyond the stabilizer bound)

By Theorem R1, part 4 (`n = 10 ≥ 3`, `⌈log₂ 10⌉ = 4`), every Hamiltonian cycle C of Q_10 has stabilizer order
dividing 2^(4 + 1) = 32, i.e., |Stab_(B_10)(C)| ∈ {1, 2, 4, 8, 16, 32} (and no cycle has a cyclic rotation
subgroup of order 32 since |R| divides 2^4 = 16). Since |B_10| = 2^10 · 10! = 32 · (32 · 10!), partitioning
H(Q_10) into B_10-orbits gives (`a_ten_eq_orbit_sum`)

    a(10) = (32 · 10!) · (O_32(10) + 2 O_16(10) + 4 O_8(10) + 8 O_4(10) + 16 O_2(10) + 32 O_1(10)).

In particular, 32 · 10! = 116,121,600 divides a(10) unconditionally (`thirty_two_mul_factorial_ten_dvd_a_ten`),
and 64 · 10! divides a(10) if and only if O_32(10) is even (`sixty_four_mul_factorial_ten_dvd_a_ten_iff`). By
Computation R13,

    O_32(10) = O_32^(D_16)(10) = 21,662,984,878,886,816 + 164,814,289,190,268,640
             = 186,477,274,069,155,456 = 128 · 1,456,853,703,665,277 ≡ 0 (mod 128).

Therefore (`a_ten_div_thirty_two_mul_factorial_ten_mod_four`)

    a(10) / (32 · 10!) ≡ 2 O_16(10)   (mod 4),

which is even regardless of O_16(10), so 2 · (32 · 10!) = 64 · 10! = 232,243,200 divides a(10) (equivalently,
2^7 = 128 divides A091302(10) = a(10) / (10!/2)). ∎

---

<a id="proof-of-r15"></a>
## Proof of Theorem R15 (stabilizer dichotomy, orbit-sum divisibility, and path-quotient reduction)

1. **Path stabilizer dichotomy (`card_stabilizer_undirHamPath_dvd_two`, `path_stabilizer_involution_negFixed_eq_one`).**
   For `n ≥ 1`, let `P` be an undirected Hamiltonian path of `Q_n` realized by `p : Fin (2^n) ≃ V n`.
   Every `g ∈ Stab_{B_n}(P)` satisfies either `g ∘ p = p` or `g ∘ p = p ∘ rev` (the endpoint reversal
   `revFinEquiv p`, `pathEdgesOf_eq_iff`), since an undirected path determines its vertex ordering up to
   reversal. Because `p` is bijective, `g ∘ p = p` implies `g = 1`. Thus the map `Stab_{B_n}(P) → Fin 2` distinguishing `p` from `revFinEquiv p` is injective,
   proving `|Stab_{B_n}(P)| ∣ 2`.
   If `g ∈ Stab_{B_n}(P)` and `g ≠ 1`, then `g` reverses `P`, acting as `k ↦ 2^n - 1 - k` along `p`, so `g² = 1`
   and `g` has no fixed point on `V n` (if `p(k) = p(2^n - 1 - k)` then `2k = 2^n - 1`, impossible). Writing
   `g = affine t π`, `g² = 1` implies `π² = 1`, so `π` partitions `Fin n` into `f` fixed `1`-cycles and `c`
   `2`-cycles (`f + 2c = n`), with `t(i) = t(π(i))` on every `2`-cycle. Letting `{x, g(x)}` with
   `x = p(2^(n-1) - 1)` and `g(x) = p(2^(n-1))` be the unique midpoint edge of `P`, we have `hammingDist x (g x) = 1`.
   On each `2`-cycle `{i, j}` of `π`, `g(x)_i ≠ x_i` iff `x_i ≠ x_j + t_i` iff `x_j ≠ x_i + t_j` iff `g(x)_j ≠ x_j`,
   contributing `0` or `2` to `hammingDist x (g x)`. Meanwhile every positive fixed coordinate (`1^+`) contributes `0`,
   and every negative fixed coordinate (`1^-`) in `negFixedCoords t π` contributes `1` for every vertex. Thus
   `#(negFixedCoords t π) ≤ hammingDist x (g x) = 1` and `#(negFixedCoords t π) ≡ 1 (mod 2)`, forcing
   `#(negFixedCoords t π) = 1`. Every non-identity stabilizer element therefore lies in a reflection
   conjugacy class `(1^+)^f (1^-)^1 (2^+)^c` (`f + 1 + 2c = n`).

2. **Orbit-sum decompositions and universal path divisibility (`undirPaths_eq_orbit_sum`,
   `dirPaths_eq_orbit_sum`, `two_pow_pred_mul_factorial_dvd_undirPaths`, `two_pow_mul_factorial_dvd_dirPaths`,
   `factorial_dvd_dirPathsFromZero`, `two_pow_mul_factorial_dvd_nonCycleDirPaths`).**
   Partitioning `UndirHamPath n` into `B_n`-orbits where `|Stab_{B_n}(P)| ∈ {1, 2}` and `|B_n| = 2^n n!` yields:
   - `A284673(n) = |UndirHamPath n| = 2^{n-1} n! · (P_2(n) + 2 P_1(n))`,
   - `A091299(n) = 2 · |UndirHamPath n| = 2^n n! · (P_2(n) + 2 P_1(n))`.
   Hence `2^{n-1} n! ∣ A284673(n)`, `2^n n! ∣ A091299(n)`, and dividing by `2^n` (`dirPaths_eq_two_pow_mul_from_zero`)
   gives `n! ∣ h_{0 → *}(Q_n)` (`OEIS A003043(n)`). Subtracting `2^{n+1} a(n)` (`n ≥ 3`, where by Theorem R1(4)
   `2^{n+1} · 2^{n - ⌈log_2 n⌉ - 1} n! = 2^{2n - ⌈log_2 n⌉} n!`, and `⌈log_2 n⌉ + 1 ≤ n` for `n ≥ 3` gives
   `2^n n! ∣ 2^{n+1} a(n)`) proves `2^n n! ∣ A006070(n)`.

3. **Sharp 2-adic parity criterion (`two_pow_mul_factorial_dvd_undirPaths_iff`,
   `two_pow_succ_mul_factorial_dvd_dirPaths_iff`).**
   Since `A284673(n) / (2^{n-1} n!) = P_2(n) + 2 P_1(n) ≡ P_2(n) (mod 2)`, we obtain
   `2^n n! ∣ A284673(n) ↔ 2^{n+1} n! ∣ A091299(n) ↔ Even(P_2(n))`.

4. **Simple quotient-graph walk reduction (`prep_paths.py`).**
   For `g = (1^+)^f (1^-)^1 (2^+)^c ∈ B_n`, every `x ∈ V(Q_n)` satisfies `d_H(x, g(x)) = 1` (bridge edge) iff
   `x_i = x_{π(i)} + t_i` for every `2^+`-cycle of `π`, giving `2^{f + c} = 2^{n-1-c}` bridge pairs `{x, g(x)}`
   (so `|A_g| = 2^{n-1-c}` in `Q_n / ⟨g⟩`, `M = 2^{n-1}`), where `A_g` is the set of orbits `{x, g(x)}` with
   `x ~ g(x)`. The only edges of `Q_n` inside an orbit are these bridges; they become loops of the quotient and
   are omitted. Two distinct orbits `{x, g(x)}` and `{y, g(y)}` are joined in `Q_n / ⟨g⟩` by at most one edge:
   the edges of `Q_n` between them are `{x, y}, {g(x), g(y)}` and `{x, g(y)}, {g(x), y}`, and if both kinds
   occurred, `d_H(x, y) = d_H(x, g(y)) = 1` would force `d_H(y, g(y)) ∈ {0, 2}`, contradicting that
   `d_H(y, g(y))` is odd for every `y ∈ V(Q_n)` (the unique `1^-` coordinate contributes `1` and each
   `2^+`-cycle contributes `0` or `2`). Hence `Q_n / ⟨g⟩` is a simple graph, and for adjacent orbits each
   element of one orbit has exactly one neighbour in the other.

   Let `W_P(g)` be the number of directed Hamiltonian paths `([u_1], …, [u_M])` of `Q_n / ⟨g⟩` with
   `[u_1] ∈ A_g`. *Claim: `Fix_P(g) = W_P(g)`.* If `P = (v_1, …, v_(2M))` is fixed by `g`, then by part 1
   `g(v_k) = v_(2M+1−k)` for all `k`, the midpoint edge `{v_M, v_(M+1)}` is a bridge, and each orbit meets
   `{v_(M+1), …, v_(2M)}` exactly once. So `([v_(M+1)], …, [v_(2M)])` is a directed Hamiltonian path of the
   quotient starting in `A_g`; reversing the orientation of `P` gives the same sequence, because
   `[v_k] = [v_(2M+1−k)]`. Conversely, given `([u_1], …, [u_M])` with `[u_1] ∈ A_g`, choose `v_1 ∈ [u_1]` and
   let `v_(k+1)` be the unique neighbour of `v_k` in `[u_(k+1)]`. Then `g(v_M), …, g(v_1), v_1, …, v_M` is a
   Hamiltonian path of `Q_n` (its vertices are the `2M` elements of the `M` orbits, `g(v_1) ~ v_1` since
   `[v_1] ∈ A_g`, and consecutive vertices are adjacent since `g ∈ B_n`) and is fixed by `g`. Choosing
   `g(v_1)` instead of `v_1` replaces every `v_k` by `g(v_k)` and gives the same path reversed. The two maps
   are mutually inverse.

   *Burnside step.* Count the pairs `(P, g)` with `g ≠ 1` and `g ∈ Stab_{B_n}(P)`. By part 1 each `P` with
   `|Stab_{B_n}(P)| = 2` gives one pair, and there are `P_2(n) · |B_n| / 2` such `P`. Grouping by `g`, and
   using that `g` runs over the conjugacy classes `g_c = (1^+)^(n−1−2c) (1^-) (2^+)^c`
   (`0 ≤ c ≤ ⌊(n−1)/2⌋`) of sizes `|B_n| / |C_{B_n}(g_c)|`, gives
   `P_2(n) |B_n| / 2 = Σ_c |B_n| Fix_P(g_c) / |C_{B_n}(g_c)|`, that is,
   `P_2(n) = Σ_c 2 Fix_P(g_c) / |C_{B_n}(g_c)|`. By Theorem R7(4), with signed cycle type
   `(1+)^f (1−)^1 (2+)^c` (`f = n − 1 − 2c`), `|C_{B_n}(g_c)| = 2^f f! · 2 · 4^c c! = 2^n f! c!`.
   For `n ≥ 2` the term `c = 0` is `2 A091299(n − 1) / (2^n (n − 1)!) = A342631(n − 1)` by part 5
   (`Fix_P(g_0) = A091299(n − 1)`) and part 2 at `n − 1 ≥ 1`. This gives the formula of R15(4) for `n ≥ 2`.
   For `n = 1` it would need `A342631(0)`, which is not defined; directly, `P_2(1) = 1`.

5. **Recursive reflection doubling (`card_fixed_path_reflZero_eq_dirPaths`).**
   For `n ≥ 1`, `doubleDirPath` sends a directed Hamiltonian path `p` of `Q_n` to the `2^{n+1}`-vertex path
   `(0, p(0)), ..., (0, p(2^n - 1)), (1, p(2^n - 1)), ..., (1, p(0))` in `Q_{n+1}`, whose undirected edge set is
   fixed by `reflZero n`. The doubled path has exactly one edge that changes `x_0`, the midpoint rung
   `{(0, p(2^n - 1)), (1, p(2^n - 1))}`, and `p` is read off as the half lying in `x_0 = 0`, ordered from the
   endpoint towards the rung; this gives injectivity. Conversely, if an undirected Hamiltonian path of
   `Q_{n+1}` is fixed by `reflZero n`, then by part 1 `reflZero n` reverses it, and an edge changing `x_0`
   joins `v_j` to `v_(j+1) = reflZero n (v_j) = v_(2^(n+1) − 1 − j)`, so `j = 2^n − 1`: only the midpoint
   edge changes `x_0`. Each half therefore lies in one facet; orienting the path so that its first half lies
   in `x_0 = 0` exhibits it as `doubleDirPath p` (`exists_doubleDirPath_of_fixed_reflZero`). Hence
   `|Fix_{P(Q_{n+1})}((1^+)^n(1^-))| = A091299(n)`. ∎

---

<a id="proof-of-r16"></a>
## Verification of R16 (exact symmetric Hamiltonian path counts on Q_1..Q_6)

[`experiments/2026-12-07-symmetric-paths/`](experiments/2026-12-07-symmetric-paths/README.md) evaluates
`Fix_P(g)` for every active `(1^+)^f (1^-)^1 (2^+)^c` class across `1 ≤ n ≤ 6` (specifically all classes for
`1 ≤ n ≤ 5`, plus the `3` classes `1+1+1+1+1+1-`, `1+1+1+1-2+`, and `1+1-2+2+` on `Q_6`, `M = 32` quotient
vertices). Two independent C implementations using distinct algorithms and disjoint SIMD lane widths run over five
pairwise coprime moduli (`path_ie_mt.c` mod `2^64` and `2^61 − 1`, product `> 2^{124.9}`; `path_ie_v16.c` mod
`2^32`, `268,435,399`, and `268,435,367`, product `> 2^{87.9}`, both strictly above the `Q_6` walk bound
`32 · 6^{31} < 2^{85.1}`). Both independent CRT reconstructions (`python3 combine_paths.py >
symmetric_paths_results.txt`) agree identically on every job, match `A091299(n − 1)` on every `c = 0` job
(`1, 2, 8, 144, 91392, 187499658240`), and match the three matching `(1^-)`-facet-reduction Klein-group counts
in `experiments/2026-12-05-order-four/result4_n7.txt`. Thus:
- `P_2(1..6) = (1, 1, 3, 24, 11854, 28739648360)`,
- `P_1(1..5) = (0, 0, 0, 107, 24408091)` and `P(1..5) = (1, 1, 3, 131, 24419945)`. ∎

---

<a id="proof-of-r17"></a>
## Proof of Corollary R17 (improved divisibility for Q_6 paths and 2^10 | Fix_H((1^+)^6(1^-)) in Q_7)

By Computation R16, `P_2(6) = 28,739,648,360 = 2 · 14,369,824,180 = 8 · 3,592,456,045` is **even** (`v_2(P_2(6)) = 3`).
Applying Theorem R15(2)–(3) at `n = 6` (`2^6 · 6! = 46,080`, `2^7 · 6! = 92,160`) yields:
1. `64 · 6! = 46,080 ∣ A284673(6)` (`sixty_four_mul_factorial_six_dvd_undirPaths_six`);
2. `128 · 6! = 92,160 ∣ A091299(6)` (`one_twenty_eight_mul_factorial_six_dvd_dirPaths_six`);
3. `128 · 6! = 92,160 ∣ A006070(6)` (`one_twenty_eight_mul_factorial_six_dvd_nonCycleDirPaths_six`): by
   Theorem R12(1), `A006070(6) = A091299(6) − 2^7 a(6)`, and `6! ∣ a(6)` (indeed `4 · 6! ∣ a(6)` by
   Theorem R1(4)), so `2^7 · 6! ∣ 2^7 a(6)`; combine with item 2. (Corrected 2026-12-07 after the
   researcher's review: R15(3) alone gives only `2^6 · 6! ∣ A006070(6)`.)
4. `2 ∣ A342631(6) = h_{0 → *}(Q_6) / 6!` (`two_dvd_dirPathsFromZero_six_div_factorial_six`), whence
   `2 · 6! = 1,440 ∣ A003043(6)`;
5. On `Q_7`, combining `|Fix_H((1^+)^6(1^-))| = A284673(6)` (`Theorem R12(2)`, `card_fixed_reflZero_eq_undirPaths`)
   with `46,080 = 2^{10} · 45 ∣ A284673(6)` shows that `2^{10} = 1,024` divides the Job-1 fixed-point count
   `#((hamCycles (6 + 1)).filter fun C => C.image (Sym2.map (reflZero 6)) = C)`
   (`ten_twenty_four_dvd_card_fixed_reflZero_six`). Furthermore, since
   `A284673(6) = 2^5 · 6! · (P_2(6) + 2 P_1(6)) = 2^{10} · 45 · (14,369,824,180 + P_1(6))`
   and `14,369,824,180` is even, `2^{11} ∣ |Fix_H((1^+)^6(1^-))|` holds if and only if `P_1(6)` is even
   (`two_pow_eleven_dvd_card_fixed_reflZero_six_iff`), reducing Job 1's full `mod 2^{11}` requirement in
   `#O_2(Q_7)` to the single parity bit `P_1(6) (mod 2)`.
All six consequences are machine-checked in Lean (`HypercubeGrayCodes.lean`; statement correspondence
reviewed by the researcher on 2026-12-07) conditional on the single explicit hypothesis
`hP2 : pathOrbitsWithStabCard 6 2 = 28739648360` from R16. ∎
