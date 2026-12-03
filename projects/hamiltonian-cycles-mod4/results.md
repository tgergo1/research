# Results

Precise statements of the results of this project. Each result has an HTML anchor
(`<a id="r1"></a>`) that matches its `statement_ref` in `metadata.yaml` and follows the structure of
[`templates/theorem.md`](../../templates/theorem.md).

The status of each result is recorded in `metadata.yaml`; it is not repeated here. In this
file a statement is labelled in three ways:

- **proved here**: a proof is written in [`proof.md`](proof.md);
- **quoted**: taken from the literature, with the citation and a note on whether the source
  was seen;
- **Lean**: a Lean proof of the named declarations is in `Research/Projects/HamiltonianCyclesMod4`
  and passes `scripts/verify`. Since the researcher's statement review of 2026-12-03, R1 to
  R6, R11 and R15 are recorded as formally verified; for the other results the Lean
  statements cover less than the statements below, as said in each entry and in
  [`verification.md`](verification.md).

All Lean names below are relative to the namespace `Research.Projects.HamiltonianCyclesMod4`.

## Notation and conventions

Throughout, G is a finite simple graph that is *cubic* (every vertex has exactly three
neighbours) and *bipartite*, with n = 2m vertices and colour classes X and Y. A simple cubic
bipartite graph has n ≥ 6. Connectivity is assumed only where it is stated.

- A *three-edge path* is a path s0 s1 s2 s3 on four distinct vertices.
- HC(H) is the number of Hamiltonian cycles of a graph H. A Hamiltonian cycle is counted as a
  set of edges, so a cycle and its reverse are the same cycle. A graph with fewer than three
  vertices has none, and a disconnected graph has none.
- G − a − b is the graph obtained from G by deleting the vertices a and b.
- For a path Π of G, h(Π) is the number of Hamiltonian cycles of G that contain every edge
  of Π.
- π(G) ∈ {0, 1} is defined for connected G by Theorem R1: it is the parity of HC(G − u − v)
  for an edge uv, which does not depend on the edge.

**Identity (3).** Each Hamiltonian cycle of G contains exactly n three-edge paths, so

    Σ_Π h(Π) = n · HC(G),                                              (3)

where the sum is over the 6n three-edge paths of G taken without direction (3n/2 middle
edges, four paths for each). In the same way, the number of Hamiltonian cycles through an
edge e is the sum of h over the four three-edge paths with middle edge e, and the number of
Hamiltonian cycles through a path a u b of two edges (that is, the number avoiding the third
edge at u) is the sum of h over the two three-edge paths a u b x. These are counting
identities; they are proved here by this remark.

**Signs of perfect matchings.** Fix an order on X and on Y. A perfect matching M of G is then
a permutation of {1, …, m} and has a sign ε(M) ∈ {1, −1}. Write c(M) for the number of cycles
of the 2-factor E ∖ M; so c(M) = 1 exactly when E ∖ M is a Hamiltonian cycle, and every
Hamiltonian cycle is E ∖ M for exactly one M.

**Edge colourings.** An *edge colouring* is a partition of the edge set E into three perfect
matchings (the names of the colours do not matter). F_= is the number of edge colourings whose
three matchings have the same sign, and F_≠ is the number of the others. For an edge c, Q(c)
is the number of perfect matchings M through c for which E ∖ M consists of exactly two cycles,
both of length divisible by 4.

**The two reductions at an edge.** Let uv be an edge with u ∈ X and v ∈ Y, let y1, y2 be the
other neighbours of u and x1, x2 the other neighbours of v, and W = G − u − v. Let G1 be W
with two new edges x1y1 and x2y2, and G2 be W with two new edges x1y2 and x2y1. Both are cubic
and bipartite with n − 2 vertices. A new edge is added also when its ends are adjacent in W;
it is then *parallel* to that edge of W and the two form a *double edge* (there are no triple
edges). So G1 and G2 are multigraphs, and they can be disconnected. A Hamiltonian cycle of a
multigraph is a set of edges that forms a cycle through all vertices, so the two edges of a
double edge give different cycles. For a set S of edges of W and H one of G, W, G1, G2, let
h_H(S) be the number of Hamiltonian cycles of H that contain S; h_H(∅) = HC(H). Further:

- D(S) is the number of perfect matchings M of G with uv ∈ M and M ∩ S = ∅ for which E ∖ M
  consists of exactly two cycles, one through u and the other through v; D = D(∅).
- R_1 is the number of pairs of disjoint paths that together cover W and join x1 to y1 and x2
  to y2; R_2 is the same with x1 to y2 and x2 to y1; R_= with x1 to x2 and y1 to y2. With u and
  v put back, R_1 and R_2 count the two kinds of Hamiltonian cycles of G that avoid uv
  (walking from u through y1, the cycle reaches x1 first, or x2 first), and R_= = D.
- π*(G_i) = π(G_i) if G_i is simple and connected, and π*(G_i) = 0 otherwise.

---

<a id="r1"></a>
## Theorem R1: all three-edge paths have the same parity

**Statement.** Let G be a connected cubic bipartite graph. Then

1. the parity of HC(G − u − v) is the same for all edges uv of G; call it π(G) ∈ {0, 1};
2. for every three-edge path Π of G, h(Π) ≡ π(G) (mod 2).

**Assumptions.** G finite, simple, cubic, bipartite, connected. No unproved hypothesis.

**Attribution.** Original to this project (proved here). No statement of this kind was found
in the search recorded in [`background.md`](background.md); the method is a variation of
Thomason's lollipop argument, so the result may be known to specialists.

**Proof.** See [proof.md](proof.md#proof-of-r1).

**Formal verification.** Lean, in two independent encodings:
`PathParity.three_path_parity` and `PathParity.del_parity` (cycles as bijections
`Fin n ≃ V`); `del_parity` and `edges_parity` for part 1 and `prefix_lemma` for part 2
(cycles as lists on a vertex subset). See [`verification.md`](verification.md).

**Correspondence of the formal statement.** `PathParity.three_path_parity` states that any
two three-edge paths have congruent counts `hcount`; together with `PathParity.prefix_lemma`
this is part 2. `PathParity.del_parity` and `edges_parity` state part 1 for two given edges.
The number π(G) is not a Lean definition; every formal statement compares two counts
modulo 2. The equality of the two encodings (`PathParity.hdel` and `hc`) is not proved in
Lean.

**Dependencies.** Lemma R4.

**Remarks.** The four three-edge paths with a common middle edge have the same parity by two
facts quoted from the literature (the number of Hamiltonian cycles of a cubic bipartite graph
is even; every edge of a cubic graph lies on an even number of Hamiltonian cycles). The
theorem adds that this parity does not depend on the middle edge, and identifies it. Values
(computed, see `experiments/`): K_{3,3}, the cube and the Möbius–Kantor graph have π = 1; the
Heawood, Pappus and Desargues graphs have π = 0.

<a id="r2"></a>
## Theorem R2: the number of Hamiltonian cycles modulo 4

**Statement.** Let G be a connected cubic bipartite graph with n = 2m vertices. Then

    HC(G) ≡ π(G) (m² + m + 2)   (mod 4).

Equivalently: if n ≡ 2 or 4 (mod 8), then HC(G) is divisible by 4; if n ≡ 0 or 6 (mod 8),
then HC(G) ≡ 2 π(G) (mod 4).

**Assumptions.** G finite, simple, cubic, bipartite, connected. No unproved hypothesis.

**Attribution.** Original to this project (proved here). Not found in the search recorded in
[`background.md`](background.md).

**Proof.** See [proof.md](proof.md#proof-of-r2).

**Formal verification.** Lean: `ham_mod4` (main), with the two cases `ham_mod4_dvd` and
`ham_mod4_two` and the induction `mod4_aux` on a vertex subset.

**Correspondence of the formal statement.** `ham_mod4` states, for every edge uv,
HC(G) ≡ HC(G − u − v) · (m² + m + 2) (mod 4), with the natural number HC(G − u − v) in place
of π(G). As m² + m + 2 is even, the right-hand side depends only on the parity of
HC(G − u − v), which is π(G) by Theorem R1; this last arithmetic step is not a separate Lean
statement. `ham_mod4_dvd` is the case m ≡ 1, 2 (mod 4), that is n ≡ 2, 4 (mod 8), and
`ham_mod4_two` the case m ≡ 0, 3 (mod 4).

**Dependencies.** Theorem R1, Lemmas R10, R11, R12, R13.

**Remarks.** No refinement modulo 8 in terms of π(G) and n alone is possible: for n = 16 and
n = 18 both residues of HC(G) modulo 8 occur for the same π(G) (computed, n ≤ 18).

<a id="r3"></a>
## Theorem R3: deleting two vertices of different colours

**Statement.** Let G be a connected cubic bipartite graph. Then for every x ∈ X and every
y ∈ Y,

    HC(G − x − y) ≡ π(G)   (mod 2).

**Assumptions.** G finite, simple, cubic, bipartite, connected. No unproved hypothesis.

**Attribution.** Original to this project (proved here). Not found in the search recorded in
[`background.md`](background.md).

**Proof.** See [proof.md](proof.md#proof-of-r3).

**Formal verification.** Lean: `pairs_parity` (main), with the induction `pairs_parity_aux`.

**Correspondence of the formal statement.** `pairs_parity` states
HC(G − x − y) ≡ HC(G − u − v) (mod 2) for vertices x, y with different colours under a given
2-colouring and every edge uv.

**Dependencies.** Theorem R1, Lemmas R10, R15; the argument of Lemma R13.

**Remarks.** For adjacent x, y this is Theorem R1, part 1.

<a id="r4"></a>
## Lemma R4: prefix lemma

**Statement.** Let G be a cubic bipartite graph and s0 s1 s2 s3 a three-edge path. Then

    h(s0 s1 s2 s3)  ≡  HC(G − s0 − s1)   (mod 2).

**Assumptions.** G finite, simple, cubic, bipartite. Connectivity is not needed.

**Attribution.** Original to this project (proved here). The exchange step is that of
Thomason's lollipop argument, applied with a prefix of three edges instead of one.

**Proof.** See [proof.md](proof.md#proof-of-r4).

**Formal verification.** Lean: `PathParity.prefix_lemma` and, in the list encoding,
`prefix_lemma`.

**Correspondence of the formal statement.** `PathParity.prefix_lemma` assumes only that
s0 s1 and s1 s2 are edges and compares `hcount G s0 s1 s2 s3` with `hdel G s0 s1 s2 s3`, the
number of Hamiltonian cycles of G − s0 − s1 through the edge s2 s3; when s0 s1 s2 s3 is a
path, s2 has degree two in G − s0 − s1 and this is HC(G − s0 − s1). In `prefix_lemma`, h is
the number of Hamiltonian paths of G − s1 − s2 from s3 to s0.

**Dependencies.** None in this project.

**Remarks.** General form (proved by the same argument, not formalized): if G is bipartite
and every vertex in the colour class of s1 has odd degree, then h(s0 s1 s2 s3) has the parity
of the number of Hamiltonian cycles of G − s0 − s1 that contain the edge s2 s3.

<a id="r5"></a>
## Corollary R5: odd parity

**Statement.** Let G be connected, cubic and bipartite with π(G) = 1. Then

1. every three-edge path lies on a Hamiltonian cycle;
2. G − u − v has a Hamiltonian cycle for every edge uv;
3. HC(G) ≥ 6;
4. every edge lies on at least four Hamiltonian cycles and is avoided by at least two.

**Assumptions.** G finite, simple, cubic, bipartite, connected; π(G) = 1.

**Attribution.** Original to this project (proved here).

**Proof.** See [proof.md](proof.md#proof-of-r5).

**Formal verification.** Lean: `odd_three_path` (1), `odd_del` (2), `odd_six` (3),
`odd_edge` and `odd_two_path` (4).

**Correspondence of the formal statement.** The hypothesis π(G) = 1 is "HC(G − u − v) is odd
for one edge uv". `odd_two_path` gives at least two Hamiltonian cycles through every path
c a d of two edges; these are the cycles that avoid the third edge at a.

**Dependencies.** Theorem R1, identity (3).

**Remarks.** The bounds 6, 4 and 2 are attained by K_{3,3}, the cube and the Möbius–Kantor
graph, which have exactly six Hamiltonian cycles (computed).

<a id="r6"></a>
## Corollary R6: edge cuts

**Statement.** Let G be connected, cubic and bipartite. If G has an edge cut of two edges, or
an edge cut of three edges with more than one vertex on each side, then π(G) = 0.

**Assumptions.** G finite, simple, cubic, bipartite, connected.

**Attribution.** Original to this project (proved here).

**Proof.** See [proof.md](proof.md#proof-of-r6).

**Formal verification.** Lean: `cut2_even` and `cut3_even` (main), from `cut_two` and
`cut_three` on a vertex subset.

**Correspondence of the formal statement.** A cut is given by a vertex set S and two
(respectively three) different edges from S to its complement that are the only edges leaving
S. In `cut2_even` both sides are nonempty because the cut edges exist. The conclusion is that
HC(G − u − v) is even for every edge uv.

**Dependencies.** Theorem R1, Lemma R4.

**Remarks.** So π(G) = 1 implies that G is cyclically 4-edge-connected. The converse fails:
the Heawood graph has π = 0 (computed).

<a id="r7"></a>
## Corollary R7: even parity, under a hypothesis on three-edge paths

**Statement.** Let G be connected, cubic and bipartite with π(G) = 0, and assume that every
three-edge path of G lies on at least one Hamiltonian cycle. Then every three-edge path lies
on at least two Hamiltonian cycles, HC(G) ≥ 12, and every edge lies on at least 8 Hamiltonian
cycles and is avoided by at least 4.

**Assumptions.** G finite, simple, cubic, bipartite, connected; π(G) = 0; **hypothesis:**
every three-edge path of G lies on a Hamiltonian cycle. The hypothesis is an explicit premise
and is not proved in this project.

**Attribution.** The derivation from the hypothesis is original to this project (proved
here). The hypothesis is claimed for every cubic 3-connected Pfaffian bipartite graph, in
particular for every cubic 3-connected planar bipartite graph (Barnette graph), by Corollary
7.2 of the manuscript "Paired states and Hamiltonian cycles in cubic bipartite planar graphs"
in the repository `openai/math` (result family 180, dated 24 September 2026), as read on
2026-12-02. That manuscript was not checked in this project and was not found as a
peer-reviewed publication; it has no entry in `references.bib`.

**Proof.** See [proof.md](proof.md#proof-of-r7).

**Formal verification.** Lean: `even_two_path` and `even_twelve`, with the hypothesis as the
premise `hpath`.

**Correspondence of the formal statement.** `even_two_path` gives at least 4 Hamiltonian
cycles through every path of two edges (the cycles avoiding the third edge at its middle
vertex). The bound 8 for an edge is the sum of two such bounds and "at least two for every
three-edge path" is immediate from the parity; neither is a separate Lean declaration.

**Dependencies.** Theorem R1, identity (3).

**Remarks.** The Barnette graph on 14 vertices has π = 0, exactly 12 Hamiltonian cycles and
each three-edge path on exactly two (computed), so the hypothesis holds for this graph and
the three bounds are attained.

<a id="r8"></a>
## Lemma R8: sign rule for two disjoint perfect matchings (known)

**Statement.** Let M1 and M2 be disjoint perfect matchings of a bipartite graph whose colour
classes have m vertices each, and let k be the number of cycles of M1 ∪ M2. Then
ε(M1) ε(M2) = (−1)^(m−k).

**Assumptions.** Bipartite graph with colour classes of equal size m, each with a fixed order.

**Attribution.** Known. Quoted from the survey of Labbate and Romaniello
[`LabbateRomaniello2024`], Lemma 2.1, where it is stated in the equivalent form
"sgn(F1) sgn(F2) = (−1)^t with t the number of cycles of F1 ∪ F2 of length ≡ 0 (mod 4)" and
attributed to Lovász and Plummer, *Matching Theory*, Lemma 8.3.1. The book was not seen. A
short proof is included in `proof.md` for completeness.

**Proof.** See [proof.md](proof.md#proof-of-r8).

**Formal verification.** In progress. The pairwise rule is not stated in Lean. What the
proofs of R9 and R11 use is proved: `sign_triple` (for three pairwise disjoint perfect
matchings, the product of the signs of the three alternating permutations is (−1)^m, which
is the congruence c_a + c_b + c_c ≡ m (mod 2) of the proof of Lemma R11).

**Correspondence of the formal statement.** A perfect matching is an involution `p : V → V`
(`MF`), and for two of them `gamP col p q` is the permutation that follows p from one colour
class and q from the other; its cycles are the cycles of the union, so its sign is (−1)^k.
The signs ε(M) themselves do not occur in Lean.

**Dependencies.** None.

**Remarks.** A cycle of length 2ℓ of M1 ∪ M2 contributes (−1)^(ℓ−1), and the lengths ℓ add up
to m; this gives the equivalence of the two forms.

<a id="r9"></a>
## Proposition R9: Hamiltonian cycles modulo 4 and edge colourings

**Statement.** Let G be a connected cubic bipartite graph with n = 2m vertices.

1. If m is even, HC(G) ≡ 2 F_≠ (mod 4). If m is odd, HC(G) ≡ 3 F_= + F_≠ (mod 4).
2. If m is even, then for every edge c the number HC(G) is even and HC(G)/2 has the parity of
   Q(c).

**Assumptions.** G finite, simple, cubic, bipartite, connected.

**Attribution.** Original to this project (proved here), with the sign rule R8 as its tool.
Only one search pass was made for this statement; its novelty is not assessed.

**Proof.** See [proof.md](proof.md#proof-of-r9).

**Formal verification.** Lean: `prop6_even` and `prop6_odd` (part 1), `prop6_Q` (part 2).

**Correspondence of the formal statement.** Colourings are triples of matching functions in
normal form at a vertex u (`Fne`, `Feq`), so each colouring is counted once. "The three
matchings have the same sign" is expressed by the signs of the three alternating
permutations, which is equivalent by R8; this equivalence is an informal step. `prop6_Q`
states HC ≡ 2 Q(c) (mod 4) for the edge c = u a1, which contains both claims of part 2. Part
1 is proved in Lean without the connectivity hypothesis. The Lean proof of part 1 counts
colourings by Kempe swaps instead of the sums of powers of 2 used in `proof.md`.

**Dependencies.** Lemma R8; for part 2, the evenness of the number of Hamiltonian cycles
through an edge (Smith's theorem, quoted; see `background.md`).

**Remarks.** For m even, part 1 contains the known fact that HC(G) is even; for m odd it says
that HC(G) and the number of edge colourings have the same parity.

<a id="r10"></a>
## Lemma R10: reduction formula

**Statement.** For every edge uv of a cubic bipartite graph G and every set S of edges of W,

    h_G(S) = h_G1(S) + h_G2(S) − 2 h_W(S) − 2 D(S).

In particular HC(G) = HC(G1) + HC(G2) − 2 HC(G − u − v) − 2 D.

**Assumptions.** G finite, simple, cubic, bipartite. Connectivity is not needed. G1 and G2 are
multigraphs with the conventions fixed above.

**Attribution.** Original to this project (proved here). The operation itself (deleting an
edge with its ends and joining the four neighbours) is a standard reduction of cubic graphs.

**Proof.** See [proof.md](proof.md#proof-of-r10).

**Formal verification.** Lean: `reduction`, in a different generality (see below).

**Correspondence of the formal statement.** `reduction` is the case S = ∅, stated for every
induced subgraph G[A] on a vertex set A that contains u, v, x1, x2, y1, y2:
HC(G[A]) + 2 HC(G[A] − u − v) + 2 R_= = `Mred`(G1) + `Mred`(G2), where `Mred` is the number of
Hamiltonian cycles of the multigraph reduction counted inside W (equal to `hc` of the reduced
simple graph when no new edge is parallel to an old one, `Mred_simple`). The statement with a
general edge set S is **not** formalized. The Lean proofs of R2 and R3 use the version with
deleted vertices where `proof.md` uses a prescribed set S.

**Dependencies.** None.

**Remarks.** The identity is exact, not only a congruence.

<a id="r11"></a>
## Lemma R11: matchings whose complement is two cycles

**Statement.** Let G be a connected cubic bipartite graph with n = 2m vertices. For every
edge uv,

    D ≡ (m + 1) π(G)   and   R_1 ≡ R_2 ≡ m π(G)   (mod 2),

where D, R_1 and R_2 are taken with S = ∅.

**Assumptions.** G finite, simple, cubic, bipartite, connected.

**Attribution.** Original to this project (proved here), with the sign rule R8 as its tool.

**Proof.** See [proof.md](proof.md#proof-of-r11).

**Formal verification.** Lean: `lemma9_pi` (D), `lemma9_R1`, `lemma9_R2`; the versions
`lemma9` and `lemma9b` do not assume connectivity and are stated with path counts.

**Correspondence of the formal statement.** D = R_= is `Cv W x1 x2 y1 y2`, R_1 is
`Cv W y1 x1 x2 y2` and R_2 is `Cv W y1 x2 x1 y2` (ordered pairs of paths with the given ends
that cover W); π(G) is replaced by HC(G − u − v).

**Dependencies.** Theorem R1, Lemma R8.

**Remarks.** Consequences for π(G) = 1 are in Corollary R14, part 5.

<a id="r12"></a>
## Lemma R12: degenerate reductions

**Statement.** Let G be connected and let G_i (i = 1 or 2) be disconnected or have a double
edge. Then

1. HC(G_i) ≡ 0 (mod 4), and
2. h_Gi(S) is even for every set S of edges of W that contains no edge parallel to a new edge.

**Assumptions.** G finite, simple, cubic, bipartite, connected; multigraph conventions as
above.

**Attribution.** Original to this project (proved here).

**Proof.** See [proof.md](proof.md#proof-of-r12).

**Formal verification.** In progress: there is no Lean declaration with this statement. Its
content is used inside `mod4_aux` and `pairs_parity_aux` through `Mred_deg` (a reduction with
a parallel edge has `Mred` equal to twice a sum of two path counts) and
`hc_eq_zero_of_not_conn`.

**Correspondence of the formal statement.** Not applicable until a declaration with this
statement exists.

**Dependencies.** Theorem R1.

**Remarks.** None.

<a id="r13"></a>
## Lemma R13: the parity of the reductions

**Statement.** Let G be a connected cubic bipartite graph with n ≥ 8. Then for every edge uv,

    π(G) ≡ π*(G1) + π*(G2)   (mod 2).

**Assumptions.** G finite, simple, cubic, bipartite, connected, n ≥ 8.

**Attribution.** Original to this project (proved here).

**Proof.** See [proof.md](proof.md#proof-of-r13).

**Formal verification.** In progress: there is no Lean declaration with this statement. The
argument is carried out inside `mod4_aux` (the step marked "Lemma R13" in `Mod4.lean`), with
the edge t t′ found by `exists_far_edge`.

**Correspondence of the formal statement.** Not applicable until a declaration with this
statement exists. The Lean argument deletes the vertices t and t′ where `proof.md` prescribes
a three-edge path through the edge t t′.

**Dependencies.** Theorem R1, Lemmas R10, R12.

**Remarks.** None.

<a id="r14"></a>
## Corollary R14: consequences of the formula modulo 4

**Statement.** Let G be a connected cubic bipartite graph with n = 2m vertices.

1. HC(G) ≡ 2 (mod 4) exactly when π(G) = 1 and n ≡ 0 or 6 (mod 8). For n ≡ 0 or 6 (mod 8),
   π(G) is the parity of HC(G)/2.
2. If HC(G) ≡ 2 (mod 4), then every three-edge path lies on a Hamiltonian cycle, and G has no
   2-edge cut and no 3-edge cut with more than one vertex on each side. Equivalently, a graph
   with such a cut has HC(G) divisible by 4.
3. If π(G) = 1 and n ≡ 2 or 4 (mod 8), then HC(G) ≥ 8.
4. Let n be divisible by 4 and c any edge. Then Q(c) has the parity π(G) if n ≡ 0 (mod 8),
   and is even if n ≡ 4 (mod 8).
5. If π(G) = 1 and m is even, then for every edge uv there is a 2-factor with exactly two
   cycles that avoids uv and has u and v on different cycles (D is odd). If π(G) = 1 and m is
   odd, every edge is avoided by Hamiltonian cycles of both kinds of Lemma R11 (R_1 and R_2
   are odd).

**Assumptions.** G finite, simple, cubic, bipartite, connected.

**Attribution.** Original to this project (proved here).

**Proof.** See [proof.md](proof.md#proof-of-r14).

**Formal verification.** Lean: `odd_of_mod4_two` (1 and 2, first claim), `cut2_four_dvd` and
`cut3_four_dvd` (2), `odd_eight` (3), `Q_parity` and `Q_even` (4), `odd_avoid` (5, second claim);
`ham_mod4_dvd` and `ham_mod4_two` of R2 give the rest of part 1. The first claim of part 5 is
the case of `lemma9_pi` (R11) with m even and has no declaration of its own.

**Correspondence of the formal statement.** As for R2, π(G) = 1 is "HC(G − u − v) is odd".
`odd_of_mod4_two` is one direction of part 1; the other direction is `ham_mod4_two`.

**Dependencies.** Theorems R1, R2; Corollaries R5, R6; Proposition R9; Lemma R11.

**Remarks.** Part 3 is attained for n = 10 and n = 12 (the prism over the hexagon has 8
Hamiltonian cycles; computed). A cubic bipartite graph that is not connected has no
Hamiltonian cycle, so "HC divisible by 4 when n ≡ 2 or 4 (mod 8)" holds without connectivity.

<a id="r15"></a>
## Lemma R15: the two ends of a three-edge path

**Statement.** Let G be a connected cubic bipartite graph and s0 s1 s2 s3 a three-edge path.
Then HC(G − s0 − s3) ≡ π(G) (mod 2).

**Assumptions.** G finite, simple, cubic, bipartite, connected (connectivity only to define
π(G); without it, HC(G − s0 − s3) ≡ HC(G − s0 − s1)).

**Attribution.** Original to this project (proved here).

**Proof.** See [proof.md](proof.md#proof-of-r15).

**Formal verification.** Lean: `ends_parity` (main), from `ends_lemma` on a vertex subset.

**Correspondence of the formal statement.** `ends_parity` states
HC(G − s0 − s3) ≡ HC(G − s0 − s1) (mod 2) without connectivity.

**Dependencies.** The lollipop argument of Lemma R4; Theorem R1 for the form with π(G).

**Remarks.** None.

<a id="r16"></a>
## Corollary R16: pairs of vertices

**Statement.** Let G be a connected cubic bipartite graph. If π(G) = 1, then G − x − y has a
Hamiltonian cycle for all vertices x, y of different colours. If π(G) = 0, the number of
Hamiltonian cycles of G − x − y is even for all of them.

**Assumptions.** G finite, simple, cubic, bipartite, connected.

**Attribution.** Original to this project (proved here).

**Proof.** See [proof.md](proof.md#proof-of-r16).

**Formal verification.** Lean: `pairs_exists` (first claim); the second claim is
`pairs_parity` of R3.

**Correspondence of the formal statement.** As for R3.

**Dependencies.** Theorem R3.

**Remarks.** None.
