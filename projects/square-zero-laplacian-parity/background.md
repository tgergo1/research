# Background and known results

## Known results

All statements in this section are quoted, with the level of checking stated. None of the
papers was read in full by a person for this project. On 2026-12-31 the AI system read the text of
Cameron–Edmonds 1999 and the relevant sections of arXiv:1710.01783 from the PDF files; the other
entries of that date were seen through an automated page reader that returns summaries. The record
below states the level of reading for each source.

- **Classical parity theorems.** As given in slides of K. Cameron, "Parity theorems about
  cycles and trees" (NORCOM 2019; read through an automated summary, not checked against the
  papers): Thomason (1978): in a graph in which every vertex has odd degree, every edge lies
  in an even number of Hamiltonian cycles. Berman (1986): if G has a spanning tree T such that
  every vertex has odd degree in G − E(T), then the number of spanning trees of G with the
  same degree as T at every vertex is even. Cameron and Edmonds (1999): it suffices that the
  vertices that are not leaves of T have odd degree in G − E(T). A generalization is announced
  in K. Cameron, A parity theorem about trees with specified degrees, *Discrete Appl. Math.*
  305 (2021), 48–55, doi:10.1016/j.dam.2021.08.017 (bibliographic data from a bibliography
  database only).
- **Consequence (derived here from the Cameron–Edmonds form).** A Hamiltonian u–v path is a
  spanning tree with degree 1 at u, v and 2 elsewhere, and the spanning trees with these
  degrees are exactly the Hamiltonian u–v paths. Hence, in any graph in which every vertex
  other than u and v has odd degree, Ham(u, v) is even. So R1 can be new only for graphs with
  vertices of even degree.
- **Amitsur–Levitzki theorem** [@AmitsurLevitzki1950], quoted in its standard form: the
  standard polynomial s_2n vanishes on n × n matrices over a commutative ring. Used in R2.
- **Matrix-tree theorem**, standard; used in R1.
- **Cameron and Edmonds, *Ann. Inst. Fourier* 49 (1999) 815–827, doi:10.5802/aif.1694**
  (2026-12-31, read from the PDF). Theorem 6, attributed to Berman: if G has at
  least three vertices and h(v) + k(v) = deg v, where for each v either h(v) = 1 or k(v) is odd,
  then the number of partitions of the edges into a spanning tree with degrees h and a subgraph
  with degrees k is even. The ends of a Hamiltonian path have h = 1 and are therefore exempt, which
  confirms the consequence stated above; the paper itself notes that the case h = 2 at all but
  two vertices is Thomason's theorem. Theorem 0′: in any graph the number of Hamiltonian paths from
  a fixed vertex to the vertices of even degree is even in total. That is a condition on a sum
  over ends, not on Ham(u, v) for a fixed pair. The bibliography gives Berman as *Discrete Math.*
  59 (1986) 1–8 (doi:10.1016/0012-365X(86)90063-4), and Bondy and Halberstam, *J. Graph Theory* 10 (1986) 107–115.
- **Cameron 2021** (2026-12-31, publisher's page through the page reader). Theorem 1.8 allows a set
  B of even-degree vertices, but the trees counted may omit vertices of B. Applied to paths it
  counts u–v paths that contain all vertices outside B, not only Hamiltonian paths, so it does
  not give R1.
- **Low rank (R2 is known).** The article "Hamiltonian cycle polynomial" of Wikipedia (read
  2026-12-31) states, without proof or citation, that in characteristic 2 the Hamiltonian cycle
  polynomial of an n × n matrix is zero if n > 2k, where k is its rank. The same sentence is in
  the HandWiki copy last edited on 6 February 2024. The article also expresses the Hamiltonian
  cycles through a fixed edge by the polynomial of a submatrix. For M symmetric, Ham(u, v) mod 2
  is the polynomial of the (K − 1) × (K − 1) matrix M[V∖v, V∖u] in which row u and column v
  belong to one merged vertex; its rank is at most ρ, and K − 1 > 2ρ is the hypothesis
  K − 2 ≥ 2ρ of R2. No earlier source for the statement was found.
- **Knezevic, Cohen and Domanskaya, arXiv:1710.01783** [@KnezevicEtAl2017] (2026-12-31,
  Sections II.3.2 and II.3.3 read from the PDF). For matrices over a field of characteristic 2:
  Theorem II.3.2.2, ham(A) = Σ_{I ⊆ {2,…,n}} det A[I] · det A[I^c]; Theorem II.3.2.3,
  ham(U) = det(U + I + C)² for U Uᵀ = I, with C the matrix unit at (1, 1), and ham(A) = 0 for
  A² = I and n > 2. (The paper prints n > 1. That is an error: for n = 2 the matrix
  [[0, 1], [1, 0]] is involutory and has ham = 1. For n > 2 the rank of A + I + C is at most
  n/2 + 1 < n, so the determinant vanishes; the Wikipedia article also has n > 2.) The first theorem, applied to M[V∖v, V∖u], reads

    Ham(u, v) ≡ Σ_{I ⊆ V∖{u,v}} det M[I] · det M[Z∖v, Z∖u],  Z = V∖I  (mod 2),

  and implies R2 at once: the two minors have sizes with sum K − 1 ≥ 2ρ + 1, so one of them is
  larger than the rank. This derivation does not use the Amitsur–Levitzki theorem. The
  identity was checked numerically
  ([`experiments/2026-12-31-determinant-identity/`](experiments/2026-12-31-determinant-identity/));
  no proof of it is written out in this project.

### R1 and the theorem on involutory and orthogonal matrices

This is the closest prior work to R1 that was found. Under the hypothesis of R1 the matrix
J = I + L is symmetric with J² = I, so it is both involutory and orthogonal, and its
off-diagonal part is the adjacency matrix. Theorem II.3.2.3 then says that the number of directed
Hamiltonian cycles is even, which is trivial for an undirected graph with n > 2. For paths with
fixed ends the relevant matrix is B = J[V∖v, V∖u], and B Bᵀ = I + b bᵀ with b the column u of J
restricted to V∖v. So B is in general not orthogonal but "1-semi-unitary" in the terminology of
the paper, a class for which the paper states that the computation is #₂P-complete in general. The
theorem therefore does not give R1 directly. The paper also derives, for orthogonal U, the
identity U H(U)ᵀ = H(U) Uᵀ for the matrix H(U) of the values with fixed ends; for U = J it says
that J commutes with P = (Ham(u, v) mod 2). This and the other first-order consequences of
Theorem II.3.2.3, together with Theorem 0′ of Cameron and Edmonds, do not force P = 0 (computation
in the same directory). A less direct derivation of R1 from these results is not excluded.

The paper has one criterion for fixed ends, in Section II.3.3. Let A be the adjacency matrix of
G − u − v, and b, c the indicator vectors of the neighbours of u and v in V∖{u, v}. Theorem II.3.3.2
states that Ham(u, v) is even if c lies in the space spanned by the vectors
h b + A1 + 1 + (A + D_d) δ + d, where h ∈ {0, 1}, D_d = diag(d), A + D_d is nonsingular and δ is the
diagonal of (A + D_d)⁻¹. Over F_2 this is no more general than Theorem II.3.3.1, which is the
classical condition. For B symmetric and nonsingular, y ↦ yᵀB y is linear over F_2 with
coefficient vector diag(B), and with x = B y it equals xᵀB⁻¹x = diag(B⁻¹)ᵀ B y; hence
B·diag(B⁻¹) = diag(B). For B = A + D_d this gives (A + D_d) δ = d, so the vectors above are
h b + e with e = A1 + 1, and the criterion is c ∈ {0, b, e, b + e} (derived here). The case
c = b + e says that every vertex other than u and v has odd degree; c = b says that u and v have the
same neighbours outside {u, v}. The hypothesis of R1 does not imply any of the four cases.

## Related work

- J. Kocik, Harmonic evolutions on graphs [@Kocik2012]: studies the Laplacian modulo 2 as an
  operator on vertex states and splits it into a nilpotent and an invertible part. According
  to an automated summary of the full text, the condition L² = 0 and Hamiltonian paths do not
  appear.
- V. Arvind, S. Chakraborty, S. Datta, A. Khan [@ArvindEtAl2025]: Hamiltonian path counts as a
  signed sum of determinants of weighted Laplacians. The identity
  Ham(u, v) = 2^(−K) Σ_x x_u x_v det L_x^(u) over x ∈ {−1, 1}^V is proved directly in point 22
  of the attempt record cited in `problem.md`. It is an identity over the integers, while
  step (i) of the proof of R1 is a congruence modulo 2.
- A. Björklund, T. Husfeldt, The parity of directed Hamiltonian cycles, arXiv:1301.7250, and
  A. Björklund, P. Kaski, I. Koutis, arXiv:1607.04002: counts of Hamiltonian cycles modulo
  small integers by algebraic sieves; abstract-level reading only.

## Literature search record

Absence of evidence in these searches is not evidence of novelty. zbMATH Open was searched on
2026-12-31 through its public interface for programs; for a number of records, Berman 1986 and
Bondy–Halberstam 1986 among them, the interface withholds the review for licensing reasons, so such records can be found only by title,
keywords and classification. MathSciNet has not been consulted.

| Date | Source | Query | Outcome |
|---|---|---|---|
| 2026-12-08 | web search (AI system) | parity theorems on Hamiltonian paths under conditions on common neighbours or on the Laplacian mod 2; "Parity results on connected f-factors"; Laplacian squared zero modulo 2, bicycle space, lollipop; symmetric involution over GF(2) | no statement of R1 found (4 queries; `hypercube-gray-codes/research-log.md`, third attempt) |
| 2026-12-08 | web search (AI system) | path counts modulo 4; parity theorems via Laplacians; symmetric Hamiltonian cycles of hypercubes | arXiv:1301.7250, 2512.08600, 1607.04002 and algorithmic papers; no statement of R1 (4 queries; same log, follow-up) |
| 2026-12-08 | search by the researcher | not recorded in detail | Berman 1986, Kocik 2012, Cameron 2021 and the papers above; no statement of R1; described by the researcher as preliminary |
| 2026-12-08 | web search (AI system) | titles of Cameron 2021, Kocik 2012, Berman 1986 | sources located; Berman's volume and pages not confirmed |
| 2026-12-31 | web search (AI system), 26 queries, one restricted to arXiv and one to the indexed pages of zbMATH (which returned author profiles only) | Laplacian squaring to zero over GF(2); Amitsur–Levitzki and Hamiltonian paths; rank over GF(2); involutory, orthogonal, unitary matrices and the Hamiltonian cycle polynomial in characteristic 2; even numbers of common neighbours; Cayley graphs of Z_2^n; spanning trees with prescribed degrees or leaves; self-dual codes from Laplacians; generalizations of the theorems of Smith and Thomason | R2 found (Wikipedia, HandWiki; follows from arXiv:1710.01783); no statement of R1 |
| 2026-12-31 | zbMATH Open (AI system), 44 queries on titles, reviews, keywords and MSC classes | parity, "even number", "modulo 2" with Hamiltonian paths or cycles (also within MSC 05C45, 05C38, 05C50, 15A15, 94B); Hamiltonian cycle polynomial; characteristic 2; Amitsur–Levitzki; Laplacian modulo 2 or over GF(2); self-orthogonal and self-dual codes; spanning trees and parity; second Hamiltonian cycle; exchange graphs | no statement of R1 or R2 |
| 2026-12-31 | arXiv search (AI system), 2 queries | "parity Hamiltonian paths"; "even number of Hamiltonian paths" | titles only; no candidate |

Level of reading on 2026-12-31.

- *Read from the PDF by the AI system:* Cameron–Edmonds 1999 (all sections); arXiv:1710.01783,
  Sections II.3.2 and II.3.3 and the bibliography.
- *Text processed by the page reader, summaries seen:* Cameron 2021; Berman 1986; Cameron's slides of
  2019; arXiv:1005.2281, 1301.7250, 2512.08600, 2510.02473, 2412.10572, 2010.04679, 2606.26653
  (first part), 2609.11982, 2609.39062, 2610.11941, 1812.08659, 2608.11990, 2602.08179, 2602.13750;
  the articles of Wikipedia and HandWiki.
- *Abstract, review or bibliographic record only:* Cameron–Thomassen, *J. Combin. Theory Ser. B* 143
  (2020) 219–225; Kogan, FOCS 1996 (characteristic 3 only); arXiv:2308.01574 and 2612.40843; the
  records returned by zbMATH Open.
- *Second-hand, through Cameron–Edmonds and Cameron:* the theorems of Bondy–Halberstam, Toida and
  Thomason.
- *Not reached:* MathSciNet; the website of zbMATH (only its programming interface was used).

None of these sources, as far as they were read, contains R1.

## Attribution notes

- The statement of R1 and the first form of its proof (with two computational cases), and R2
  with its proof, are by an AI system (AI-1). The two arguments that remove the computational
  cases from the proof of R1 are the researcher's (2026-12-08); the AI system checked and
  wrote them up and added the remark on odd rank K/2 (AI-2).
- R2 is not new (2026-12-31); see "Low rank" above. Its proof in `proof.md` was found
  independently of the sources quoted there.
- The list of literature above combines searches by the AI system and by the researcher.
