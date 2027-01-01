# Background and known results

## Known results

- Theorem R1 of
  [`square-zero-laplacian-parity`](../square-zero-laplacian-parity/results.md#r1): if L² ≡ 0
  (mod 2) and K ≥ 5, then Ham(u, v) is even for all u ≠ v. No automorphism is needed.
- The Cauchy–Binet formula. The three-term Plücker relation for 2 × 2 minors. Both are
  standard.
- The sum of products of complementary minors in R5 is related to a published identity for
  Hamiltonian cycles; see section 1 of the [attempt
  record](../hypercube-gray-codes/attempts/2026-12-31-conjecture-f-star-mod4.md) and the
  literature notes of the project `square-zero-laplacian-parity`.

- **Vanishing of the Hamiltonian cycle polynomial for low rank.** Theorem II.3.2.2 of
  [@KnezevicCohenDomanskaya] states that in characteristic 2 the Hamiltonian cycle polynomial ham(M)
  of an n × n matrix is the sum, over the sets I that avoid one fixed index, of the products of the
  principal minors of M on I and on its complement. If n > 2 · rank M, one factor of each product is
  larger than the rank, so ham(M) = 0.
- **The identity of Lemma 15.7 (a)** of the [attempt
  record](../hypercube-gray-codes/attempts/2026-12-31-conjecture-f-star-mod4.md) is published in
  substance: [@FulmekKleber2001], Remark 6, obtain from the Plücker relations "the determinant
  identity behind Ciucu's Schur function identity" and print the Schur function form, with the
  factor 2^k and the odd and even index sets. They cite Fulmek, A Schur function identity, J.
  Combin. Theory Ser. A 77 (1997) 177–180 (not read). It also follows from [@RhoadesSkandera2005],
  Propositions 4.3 and 4.6 (read through an automated page reader), because each noncrossing
  matching is compatible with exactly 2^k sets (this deduction was made here).

## A short derivation of R1 for τ-invariant diagonals

*Derived here by an AI system ([`ai-contributions.md#ai-3`](ai-contributions.md#ai-3)) for the
comparison with the literature. A check by a person is not recorded. It is not the proof on which the
status of R1 rests.*

Let M be a symmetric τ-invariant matrix over F_2 whose off-diagonal part is the adjacency matrix A,
with K − 1 > 2 · rank M; for example M = L. Let a be a moved vertex, b = τa, and m ≥ 2 the number of
moved pairs.

1. τ exchanges the Hamiltonian u–v paths with a before b and those with b before a. So
   Ham(u, v) = 2N, with N the number of the former.
2. Delete row v and column u of M, and identify column a with row b, column b with row u, and column
   v with row a; every other column keeps its own row. The resulting matrix C has size K − 1 and rank
   at most rank M, so ham(C) = 0 by the vanishing statement above.
3. A Hamiltonian cycle of C is either a path counted by N, or a triple of disjoint parts that
   cover V: a u–v path, a closed walk through a and a closed walk through b. A closed walk is here a
   cycle, an edge used in both directions, or a loop (a diagonal entry 1).
4. Let m ≥ 3. The number of triples is even. Reversing a closed walk of length at least 3 pairs off
   the triples that have one. On the others τ acts, and it fixes only those with loops at a and b or
   with the edges ax and b(τx). In both cases τ acts on the rest of the graph and moves a vertex of
   it, so the number of u–v paths there is even by step 1.
5. Let m = 2, let {c, τc} be the other pair and F the set of fixed vertices. By the same argument the
   number of triples has the parity of Ham_F(u, v) · q with q = A_ac + A_{a,τc}. Suppose it is odd.
   In the basis e_x (x ∈ F), e_a + e_b, e_c + e_τc, e_a, e_c the form of M is the block matrix
   [[M_F, 0, Y], [0, 0, Q], [Yᵀ, Q, \*]] with a 2 × 2 matrix Q that has the off-diagonal entry q = 1.
   So rank M ≥ rank M_F + 2 · rank Q ≥ rank M_F + 2. As Ham_F(u, v) is odd, the vanishing statement
   gives |F| − 1 = K − 5 ≤ 2 · rank M_F. So K − 1 ≤ 2 · rank M, a contradiction.
6. So N is even and 4 | Ham(u, v). ∎

R1 allows a diagonal that is not τ-invariant; this derivation does not cover that case.
Tests: [`experiments/2027-01-01-literature-checks`](experiments/2027-01-01-literature-checks/README.md).

## Related work

- [@GrinbergStanley2023], section 7, refine Rédei's theorem modulo 4. The result concerns tournaments
  and Hamiltonian paths with free ends.
- An automorphism that fixes u and v and maps a Hamiltonian u–v path to itself is the identity. So
  the order of the group of automorphisms that fix u and v divides Ham(u, v), and R1 to R4 have
  content only if this order is not divisible by 4. This is elementary.
- Lemma II.3.2.9 of [@KnezevicCohenDomanskaya]: in characteristic 2, a partial inverse with respect to
  an invertible principal block A₁₁ changes ham only by the factor det(A₁₁)². No use of it for
  Conjecture F\* was found in the literature.

Conjecture F\* was checked by exhaustive computation for all graphs on at most 12 vertices
([attempt record of
2026-12-08](../hypercube-gray-codes/attempts/2026-12-08-top-tier-evenness.md), section
"Exhaustive searches for Conjecture F\*").

## Literature search record

Record searches performed before any claim of novelty: databases and sources consulted (for
example MathSciNet, zbMATH Open, arXiv, Google Scholar, OEIS, Mathlib), search terms, dates,
and outcomes. Absence of evidence in a search is not proof of novelty; state the limits of the
search.

| Date | Source | Query | Outcome |
|---|---|---|---|
| 2026-12-31 | see the project `square-zero-laplacian-parity` (pull request 24) | parity of Hamiltonian paths, fixed ends, L² ≡ 0 | the search for Theorem T; it was used here and not repeated |
| 2027-01-01 | web search (AI system), about 20 queries | Hamiltonian paths or cycles modulo 4, divisible by 4, with an involution or automorphism; order of two vertices on a path; low rank; information sets and minimal words of self-dual codes; complementary bases of binary matroids; two disjoint spanning trees; sums of products of complementary minors; principal pivots and Hamiltonian cycles | the identity of Lemma 15.7 (a); no statement of R1 to R5 or of Theorem 15.8 |
| 2027-01-01 | zbMATH Open (programming interface), 30 queries | the same subjects, by words in abstracts and in all fields | arXiv:2307.05569 on paths modulo 4; no statement of R1 to R5 or of Theorem 15.8 |
| 2027-01-01 | arXiv texts, relevant passages or keyword search | 1710.01783, math/0004113, 0909.5334, 1404.3317, math/0608422, 1210.7718, 2206.07223, 1706.08857, 2612.47933, 2510.02473, 2506.21337, 1601.03526, 2609.11982 | sources named above; no statement of R1 to R5 or of Theorem 15.8 |
| 2027-01-01 | Semantic Scholar | citations of arXiv:1710.01783 | two papers; no overlap seen in the titles or in the abstract of the one on Hamiltonian cycles |

Limits: MathSciNet and Google Scholar were not consulted. Fulmek (1997), Chen (1971, parity of the
number of bases, as reported in arXiv:1210.7718) and Bondy and Halberstam (1986) were not read. No
specialist was asked. Theorem 15.8 can have been stated in other terms in coding theory or matroid
theory without being found.

## Attribution notes

Ideas, techniques, or computations obtained from other people, publications, or software should
be acknowledged here and in any resulting manuscript.
