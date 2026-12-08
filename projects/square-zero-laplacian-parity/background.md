# Background and known results

## Known results

All statements in this section are quoted, with the level of checking stated. None of the
papers was read in full for this project.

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

Absence of evidence in these searches is not evidence of novelty. zbMATH Open and
MathSciNet have not been consulted. The novelty of R1 and R2 is unassessed.

| Date | Source | Query | Outcome |
|---|---|---|---|
| 2026-12-08 | web search (AI system) | parity theorems on Hamiltonian paths under conditions on common neighbours or on the Laplacian mod 2; "Parity results on connected f-factors"; Laplacian squared zero modulo 2, bicycle space, lollipop; symmetric involution over GF(2) | no statement of R1 found (4 queries; `hypercube-gray-codes/research-log.md`, third attempt) |
| 2026-12-08 | web search (AI system) | path counts modulo 4; parity theorems via Laplacians; symmetric Hamiltonian cycles of hypercubes | arXiv:1301.7250, 2512.08600, 1607.04002 and algorithmic papers; no statement of R1 (4 queries; same log, follow-up) |
| 2026-12-08 | search by the researcher | not recorded in detail | Berman 1986, Kocik 2012, Cameron 2021 and the papers above; no statement of R1; described by the researcher as preliminary |
| 2026-12-08 | web search (AI system) | titles of Cameron 2021, Kocik 2012, Berman 1986 | sources located; Berman's volume and pages not confirmed |

## Attribution notes

- The statement of R1 and the first form of its proof (with two computational cases), and R2
  with its proof, are by an AI system (AI-1). The two arguments that remove the computational
  cases from the proof of R1 are the researcher's (2026-12-08); the AI system checked and
  wrote them up and added the remark on odd rank K/2 (AI-2).
- The list of literature above combines searches by the AI system and by the researcher.
