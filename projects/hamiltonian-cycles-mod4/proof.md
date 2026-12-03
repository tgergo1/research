# Proofs

Human-readable proofs of the results in [`results.md`](results.md), in the notation fixed
there and in [`problem.md`](problem.md). The proofs were first written in the research note
`papers/three-path-parity.md` of the repository
[tgergo1/hamiltonian-cycle-in-polynomial-time](https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time)
(commit `27c0831`) and are reproduced here with the numbering of this project. They were
written with an AI system (see [`ai-contributions.md`](ai-contributions.md)). On 2026-12-03
the researcher reported that they had checked these written proofs and found no issues, without
notes per proof ([`verification.md`](verification.md), "Check of the written proofs,
2026-12-03"). The Lean proofs in `Research/Projects/HamiltonianCyclesMod4` follow
the same arguments; where the formal proof takes a different route, `verification.md` says so.

No step below is marked as a gap. The order is the order of logical dependence.

<a id="proof-of-r4"></a>
## Proof of Lemma R4 (prefix lemma)

A simple cubic bipartite graph has n ≥ 6
vertices and n is even. Let 𝒫 be the set of Hamiltonian paths Q = u_0 u_1 … u_{n−1} of G with
u_0 u_1 u_2 u_3 = s0 s1 s2 s3, and write y = u_{n−1} for the end of Q.

*The exchange graph.* The vertices u_1, u_3, …, u_{n−1} form one colour class, so y is
in the class of s1 and all neighbours of y have even index. One of them is the
predecessor u_{n−2}, where n − 2 ≥ 4. Let z = u_j be one of the other two. If j ≥ 4,
the path

    Q' = u_0 … u_j  y  u_{n−2} … u_{j+1}

is again in 𝒫; call Q and Q' *adjacent*. If j = 0 or j = 2, that is z = s0 or z = s2,
the same exchange would destroy the prefix, and it is not allowed. Adjacency is
symmetric (exchanging Q' at its end u_{j+1} through the same vertex u_j gives Q back),
Q' ≠ Q, and the two possible exchanges at Q lead to paths with different ends. So this
defines a simple graph Λ on 𝒫 in which

    deg(Q) = 2 − [y adjacent to s0] − [y adjacent to s2].

*The vertices of odd degree* are the paths whose end is adjacent to exactly one of s0,
s2. A graph has an even number of vertices of odd degree, so

    #{Q : y ~ s0, y ≁ s2}  +  #{Q : y ~ s2, y ≁ s0}   is even.        (1)

*Paths with y ~ s0.* Adding the edge y s0 turns such a path into a Hamiltonian cycle
through s0 s1 s2 s3, and every such cycle arises exactly once (delete its edge at s0
other than s0 s1). There are h(s0 s1 s2 s3) of them.

*Paths with y ~ s2.* The neighbours of s2 are s1, s3 and a third vertex t, and
y ≠ s1, s3, so y = t. Then u_2 … u_{n−1} together with the edge t s2 is a Hamiltonian
cycle of G − s0 − s1. Conversely, s2 has only the neighbours s3 and t in G − s0 − s1,
so every Hamiltonian cycle of G − s0 − s1 passes s3 s2 t and arises exactly once.
There are HC(G − s0 − s1) such paths.

Let c be the number of paths in 𝒫 whose end is adjacent to both s0 and s2. Then (1)
reads (h(s0 s1 s2 s3) − c) + (HC(G − s0 − s1) − c) ≡ 0 (mod 2).

<a id="proof-of-r1"></a>
## Proof of Theorem R1 (three-edge paths)

Write κ(uv) for the
parity of HC(G − u − v). By Lemma R4, applied
to a three-edge path and to the same path read backwards,

    κ(s0 s1) ≡ h(s0 s1 s2 s3) ≡ κ(s3 s2).                             (2)

So the first and the last edge of any three-edge path have the same κ. Let x = wa and
y = wb be two edges at a vertex w, let c be the third neighbour of w and e a neighbour
of c other than w. Then e c w a and e c w b are three-edge paths (e ≠ a, b because e
is in the colour class of w), both begin with the edge ec, and they end with x and y.
By (2), κ(x) = κ(ec) = κ(y). So adjacent edges have the same κ, and since G is
connected κ is constant. Part 2 is (2) again.

<a id="proof-of-r5"></a>
## Proof of Corollary R5 (odd parity)

The sum identity (3) of `results.md` is used: each Hamiltonian cycle contains n three-edge
paths, and G has 6n of them. By Theorem R1 every three-edge path lies on an odd number of
Hamiltonian cycles, hence on at least one, and HC(G − u − v) is odd, hence positive, for every
edge uv. By (3), n · HC(G) ≥ 6n. The number of Hamiltonian cycles through an edge e is the sum
of h over the four three-edge paths with middle edge e, so it is at least 4. The number of those
avoiding e = uv is the sum of h over the two paths a u b x, where a, b are the other two
neighbours of u and x runs over the two neighbours of b other than u; so it is at least 2.

<a id="proof-of-r6"></a>
## Proof of Corollary R6 (cuts)

A Hamiltonian cycle crosses an edge cut an even number of times and at least
twice. *Two edges.* Every Hamiltonian cycle contains both cut edges. Let ab be one of
them and a', a'' the other neighbours of a. No Hamiltonian cycle contains a' a a'', so
a three-edge path through it lies on none, and π(G) = 0.
*Three edges c1, c2, c3, sides S1 and S2.* If two of the cut edges share an end x,
then the third edge at x and the third cut edge form a 2-edge cut, and we are in the
first case. Otherwise the ends are distinct on both sides. Counting edge ends in S1 by
colour, 3·(black − white) equals the number of cut edges with a black end in S1 minus
those with a white end; this number is ±1 or ±3 and divisible by 3, so the three ends
in S1 have the same colour. Hence contracting S2 to one vertex gives a simple
connected cubic bipartite graph G1, and likewise G2 from contracting S1. A Hamiltonian
cycle of G uses exactly two cut edges, c_i and c_j, and consists of a Hamiltonian path
of each side between their ends; these pairs of paths correspond to the Hamiltonian
cycles of G1 and of G2 through c_i and c_j. Take the three-edge path a c1 b of G,
where a is an edge in S1 and b an edge in S2. Then

    h_G(a c1 b) = Σ_{j=2,3} h_{G1}(a c1 c_j) · h_{G2}(c_j c1 b)
                ≡ 2 π(G1) π(G2) ≡ 0   (mod 2),

because a c1 c_j and c_j c1 b are three-edge paths of G1 and G2 and Theorem R1 applies
to both.

<a id="proof-of-r7"></a>
## Proof of Corollary R7 (when every three-edge path lies on a Hamiltonian cycle)

By Theorem R1 and π(G) = 0, every three-edge path lies on an even number of Hamiltonian
cycles; by the hypothesis this number is positive, so it is at least 2. The three bounds follow
from the identity (3) and the two sums in the proof of Corollary R5, with 2 in place of 1.

The hypothesis is not proved here. For cubic 3-connected Pfaffian bipartite graphs it is
Corollary 7.2 of the preprint cited in `results.md`; that preprint was not verified in this
project.

<a id="proof-of-r8"></a>
## Proof of Lemma R8 (sign rule)

This lemma is known (see `background.md`); the proof is included for completeness.
The permutation M2⁻¹ M1 of X has one cycle for every cycle of M1 ∪ M2 (a cycle of M1 ∪ M2
with 2ℓ edges gives a cycle of length ℓ on its ℓ vertices in X; the matchings are disjoint,
so ℓ ≥ 2). So it has k cycles on m points, and its sign is
(−1)^(m−k). The sign of a product is the product of the signs, and ε(M2⁻¹) = ε(M2).

<a id="proof-of-r9"></a>
## Proof of Proposition R9 (edge colourings)

*Part 1.* Count the ordered pairs (M1, M2) of disjoint perfect
matchings. The rest of the edges is a perfect matching M3, and a given M3 arises from
2^c(M3) ordered pairs; an edge colouring gives six ordered pairs. So

    Σ_M 2^c(M) = 6 (F_eq + F_ne).

Now give the pair (M1, M2) the weight ε(M1) ε(M2) = (−1)^(m − c(M3)). In an edge
colouring, ε1 ε2 + ε1 ε3 + ε2 ε3 is 3 if the three signs agree and −1 otherwise, so

    (−1)^m Σ_M (−2)^c(M) = 2 (3 F_eq − F_ne).

The difference Σ_M (2^c(M) − (−2)^c(M)) has only the terms with c(M) odd, and equals
4 HC(G) plus a multiple of 16. For m even the two displays give 8 F_ne for it, for m
odd 12 F_eq + 4 F_ne. Divide by 4.

*Part 2.* Let m be even, r an end of c, and a, b the other edges at r. In an edge
colouring call the matchings M_a, M_b, M_c after their edge at r, and group the
colourings by M_c. The group of a perfect matching M through c has 2^(c(M)−1) members:
the cycle of E ∖ M through r is coloured in the one way that puts a into M_a, every
other cycle in two ways. Exchanging the two colours on a cycle with 2ℓ edges
multiplies ε(M_a) and ε(M_b) by (−1)^(ℓ−1) and does not change ε(M_c). Count the
members of each group that belong to F_ne, modulo 2.
- c(M) = 1: one colouring, and ε(M_a) ε(M_b) = (−1)^(m−1) = −1, so it counts. There
  are HC(G) − HC(c) such M, where HC(c) is the number of Hamiltonian cycles through c;
  this is even by part 1 and Smith's theorem.
- c(M) = 2: two colourings, both with ε(M_a) = ε(M_b). If the cycle away from r has 2ℓ
  edges with ℓ odd, both colourings have the same signs and count twice or not at all.
  If ℓ is even, the exchange changes ε(M_a) and ε(M_b) together, so exactly one of the
  two colourings has three equal signs. Then the other cycle has 2(m − ℓ) edges, also
  a multiple of 4.
- c(M) ≥ 3: the group has at least four members. If ε(M_a) ε(M_b) = −1 all count. If
  not, a member counts when ε(M_a) ≠ ε(M_c), and ε(M_a) is either the same on the whole
  group or takes each value on half of it. In every case an even number counts.

So F_ne ≡ Q(c) (mod 2), and part 1 finishes the proof.

<a id="proof-of-r10"></a>
## Proof of Lemma R10 (reduction formula)

Count inside W, and only objects that contain S. Let P_ij be the
number of Hamiltonian paths of W from x_i to y_j, and let R_1, R_2, R_= be the numbers
of pairs of disjoint paths that together cover W and join, respectively, x1 to y1 and
x2 to y2; x1 to y2 and x2 to y1; x1 to x2 and y1 to y2.

A Hamiltonian cycle of G through uv contains y_j u v x_i for exactly one pair i, j,
and the rest of it is a path counted by P_ij. A Hamiltonian cycle of G that avoids uv
contains y1 u y2 and x1 v x2; without u and v it is two paths, each from one of y1, y2
to one of x1, x2, so a pair counted by R_1 or by R_2. All these steps can be reversed,
so h_G(S) = P_11 + P_12 + P_21 + P_22 + R_1 + R_2.

A Hamiltonian cycle of G1 contains none of the two new edges (h_W(S) cycles), only
x1y1 (P_11), only x2y2 (P_22), or both. In the last case, removing them leaves two
paths that cover W and have the ends x1, y1, x2, y2. They do not join x1 to y1 and x2
to y2, because then the new edges would close two cycles. So the pair is counted by
R_2 or by R_=, and every such pair gives one Hamiltonian cycle of G1. Hence
h_G1(S) = h_W(S) + P_11 + P_22 + R_2 + R_=, and in the same way
h_G2(S) = h_W(S) + P_12 + P_21 + R_1 + R_=. Adding the two,

    h_G1(S) + h_G2(S) = h_G(S) + 2 h_W(S) + 2 R_=.

Finally, a pair counted by R_= together with x1 v x2 and y1 u y2 is a 2-factor of G
with exactly two cycles, one through v and one through u, and its complement is a
perfect matching through uv; so R_= = D(S).

<a id="proof-of-r11"></a>
## Proof of Lemma R11 (matchings whose complement is two cycles)

In an edge colouring call the three perfect matchings M_a, M_b,
M_c after their edge at u: uy1 ∈ M_a, uy2 ∈ M_b, uv ∈ M_c, and let c_a, c_b, c_c be the
numbers of cycles of E ∖ M_a, E ∖ M_b, E ∖ M_c. The sign rule (Lemma R8) gives ε(M_b) ε(M_c) = (−1)^(m − c_a) and the two similar equations. Their
product is

    c_a + c_b + c_c ≡ m   (mod 2)   for every edge colouring.            (4)

Let 𝒩 be the set of edge colourings with vx1 ∈ M_a; then vx2 ∈ M_b.

*Grouping by M_a.* A perfect matching M that contains uy1 and vx1 is M_a for exactly
2^(c(M)−1) members of 𝒩: the cycle of E ∖ M that contains the edge uv is coloured in
one way, every other cycle in two ways. This number is odd only if c(M) = 1, and then
E ∖ M is a Hamiltonian cycle through y2 u v x2. By Theorem R1 there are
h(y2 u v x2) ≡ π(G) such M. So |𝒩| ≡ π(G), and the number of members of 𝒩 with c_a
odd is ≡ π(G) as well.

*Grouping by M_b.* In the same way the number of members of 𝒩 with c_b odd is
≡ h(y1 u v x1) ≡ π(G).

*Grouping by M_c.* Let M be a perfect matching through uv. If u and v lie on different
cycles of E ∖ M, then M is M_c for 2^(c(M)−2) members of 𝒩; if they lie on the same
cycle, for 2^(c(M)−1) members or for none. So the number of members of 𝒩 with c_c even
is ≡ D. The number with c_c odd is, modulo 2, the number of M with c(M) = 1 for which
the colouring of the Hamiltonian cycle E ∖ M that puts uy1 into M_a also puts vx1 into
M_a. Walk along this cycle from u through y1 until the first of x1, x2. The path from
y1 to that vertex has an odd number of edges, so the next edge, which leads to v, has
the colour of uy1. The condition is therefore that x1 comes first, that is, that the
cycle is of the kind counted by R_1. So the number of members with c_c odd is ≡ R_1.

Summing (4) over 𝒩 gives π(G) + π(G) + R_1 ≡ m |𝒩| ≡ m π(G), so R_1 ≡ m π(G). And
|𝒩| is the number with c_c odd plus the number with c_c even, so
D ≡ π(G) + R_1 ≡ (m + 1) π(G). Exchanging the names of x1 and x2 gives R_2.

<a id="proof-of-r12"></a>
## Proof of Lemma R12 (degenerate reductions)

If G_i is disconnected, both numbers are 0. Let G_i be connected
with a double edge at x_a. This vertex has three edges, the two parallel ones and one
more, so a Hamiltonian cycle of G_i contains exactly one of the two parallel edges
(G_i has n − 2 ≥ 4 vertices). Exchanging them is an involution without fixed points on
the Hamiltonian cycles of G_i, and it preserves "contains S" if S does not contain the
edge of W in the pair. This is part 2. If both new edges are parallel to edges of W,
the two exchanges act independently and HC(G_i) is a multiple of 4. If only one is,
and the other new edge is x_c y_d, then HC(G_i) = 2 HC(W + x_c y_d) and
HC(W + x_c y_d) = HC(W) + P_cd = HC(G − u − v) + h_G(y_d u v x_c). Both terms are
≡ π(G) by Theorem R1, so the sum is even.

<a id="proof-of-r13"></a>
## Proof of Lemma R13 (the parity of the reductions)

Let C = {u, v, x1, x2, y1, y2}. As n ≥ 8 there is a vertex t
outside C. It is not adjacent to u or v, and at most two of its three neighbours are
in C (if t ∈ X they can only be y1 and y2), so t has a neighbour t′ outside C. Choose a
neighbour a ≠ t′ of t and a neighbour d ≠ t of t′. Then S = a t t′ d is a three-edge
path of W, and each of its edges has an end outside C, so none of them is parallel to
a new edge. Lemma R10 modulo 2 says h_G(S) ≡ h_G1(S) + h_G2(S). The left side is ≡ π(G)
by Theorem R1. If G_i is simple and connected, it is a cubic bipartite graph in which S
is a three-edge path, and h_Gi(S) ≡ π(G_i) by Theorem R1. Otherwise h_Gi(S) is even by
Lemma R12.

<a id="proof-of-r2"></a>
## Proof of Theorem R2 (the number of Hamiltonian cycles modulo 4)

Induction on m. For m = 3 the graph is K_{3,3}, with
HC = 6, π = 1 (K_{3,3} − u − v is a 4-cycle) and m² + m + 2 = 14 ≡ 6 (mod 4). Let
m ≥ 4 and take any edge uv. By Lemma R10 with S = ∅, Theorem R1 (HC(G − u − v) ≡ π(G))
and Lemma R11,

    HC(G) ≡ HC(G1) + HC(G2) − 2 π(G) − 2 (m + 1) π(G)
          ≡ HC(G1) + HC(G2) + 2 m π(G)   (mod 4).

If G_i is simple and connected, it is a connected cubic bipartite graph with 2(m − 1)
vertices, and HC(G_i) ≡ π(G_i) (m² − m + 2) (mod 4) by induction. Otherwise
HC(G_i) ≡ 0 (mod 4) by Lemma R12. So HC(G_i) ≡ π*(G_i) (m² − m + 2) in every case. The
number m² − m + 2 is even, so (π*(G1) + π*(G2)) (m² − m + 2) modulo 4 depends only on
the parity of π*(G1) + π*(G2), which is π(G) by Lemma R13. Hence

    HC(G) ≡ π(G) (m² − m + 2) + 2 m π(G) = π(G) (m² + m + 2)   (mod 4).

<a id="proof-of-r14"></a>
## Proof of Corollary R14

Part 1 is Theorem R2: m² + m + 2 ≡ 0 (mod 4) for m ≡ 1, 2 (mod 4) and ≡ 2 (mod 4) for
m ≡ 0, 3 (mod 4); a disconnected graph has no Hamiltonian cycle. Part 2 follows from part 1 and
Corollaries R5 and R6. For part 3, Corollary R5 gives HC(G) ≥ 6 and Theorem R2 makes HC(G) a
multiple of 4. Part 4 is part 1 with Proposition R9, part 2. Part 5 is Lemma R11: D is odd in
the first case, and R_1 and R_2 are odd in the second.

<a id="proof-of-r15"></a>
## Proof of Lemma R15 (the two ends of a three-edge path)

Let t be the third neighbour of s2. In G − s3 the colour class
of s0 has one vertex more than the other, so a Hamiltonian path that begins at s0 ends
in the class of s0. Take the Hamiltonian paths of G − s3 that begin with s0 s1 s2; they
continue with t. Let f be the end of such a path. As in Lemma R4, a neighbour z of f on
the path, other than the vertex before f, gives a rotation that keeps the beginning
s0 s1 s2, except when z = s1; and f is not adjacent to s0. So the path has
3 − [f ~ s3] − 1 − [f ~ s1] neighbours in the exchange graph, and by the handshake
lemma the number of paths with f ~ s1 plus the number with f ~ s3 is even.

If f ~ s1, delete s0 and add the edge f s1: this is a Hamiltonian cycle of
G − s0 − s3. Every Hamiltonian cycle of G − s0 − s3 arises once, because s1 and s2
have only two neighbours there. So the first number is HC(G − s0 − s3).

If f ~ s3, add s3 at the end: this is a Hamiltonian path of G that begins with
s0 s1 s2 t and ends at s3. These are exactly the paths in the proof of Lemma R4, for the
path s0 s1 s2 t, whose end is adjacent to s2, and that proof counts them:
HC(G − s0 − s1) ≡ π(G).

<a id="proof-of-r3"></a>
## Proof of Theorem R3 (two vertices of different colours)

Induction on m. If x and y are adjacent, this is Theorem R1; if
they are the ends of a three-edge path, it is Lemma R15. Let them be neither. The
neighbours of the neighbours of x, other than x, are at least two vertices (six edges
lead to them and a vertex takes at most three), none of them is a neighbour of y, and
so X contains x, the three neighbours of y and two more vertices: m ≥ 6.

*An edge away from x and y.* The set X without x and the neighbours of y has m − 4 ≥ 2
vertices. At most one vertex other than x has the same three neighbours as x (two
such vertices would form a K_{3,3} with x and its neighbours, and G is connected and
larger). So there is u ∈ X with u ≠ x, u not adjacent to y, and a neighbour v of u
that is not adjacent to x; and v ≠ y.

*The reduction.* Reduce at uv. The vertices x and y are not among u, v, x1, x2, y1,
y2, so they are vertices of W, and u and v keep their three neighbours in G − x − y.
The count in the proof of Lemma R10 uses only the edges at u and v, so it holds for
G − x − y in place of G, with the reductions G1 − x − y and G2 − x − y:

    HC(G − x − y) ≡ HC(G1 − x − y) + HC(G2 − x − y)   (mod 2).

If G_i is simple and connected, then HC(G_i − x − y) ≡ π(G_i) by induction. If G_i is
disconnected, each of its components has at least four vertices, so G_i − x − y is
disconnected and has no Hamiltonian cycle. If G_i has a double edge, its ends are
still there in G_i − x − y; either one of them has no other edge left, and there is no
Hamiltonian cycle, or exchanging the two parallel edges is an involution without
fixed points on the Hamiltonian cycles. So HC(G_i − x − y) ≡ π*(G_i) in every case,
and Lemma R13 gives HC(G − x − y) ≡ π*(G1) + π*(G2) ≡ π(G).

<a id="proof-of-r16"></a>
## Proof of Corollary R16

An odd number is positive; the statement is Theorem R3 read for π(G) = 1 and for π(G) = 0.
