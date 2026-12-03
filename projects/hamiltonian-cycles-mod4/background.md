# Background and known results

Citations in square brackets are keys of [`references.bib`](references.bib). That file
contains only entries checked against their source. Several classical references could be
checked only against the reference lists of other papers; they are named in the text and
listed, with what was seen, in the section "References not verified at the source".

## Known results

The following statements are known and are not results of this project.

1. **Smith's theorem.** Every edge of a cubic graph lies on an even number of Hamiltonian
   cycles. Attributed to C. A. B. Smith; the first published proof is usually cited as Tutte
   (1946). *Quoted; the 1946 paper was not seen.*
2. **Thomason's lollipop argument.** A proof of Smith's theorem, and of its extension to
   graphs with all degrees odd, by an exchange graph on the Hamiltonian paths that begin with
   a fixed edge. Thomason (1978). *Quoted; the paper was read only in its abstract on
   2026-12-02.* A proof of the lollipop lemma is part of the Lean development of this project
   (`lollipop` in `ListHam.lean`). Related parity arguments of the same kind are the subject
   of [`CameronEdmonds1999`].
3. **Evenness for cubic bipartite graphs.** The number of Hamiltonian cycles of a cubic
   bipartite graph is even. Commonly attributed to Bosák (1967) and to Kotzig. *Quoted. The
   paper of Bosák was seen only as an entry in a reference list; no reference for Kotzig could
   be verified, so the attribution to Kotzig is unverified.* The statement itself is contained
   in Proposition R9, part 1 (m even), and in Theorem R2, both proved here.
4. **Sign rule for two disjoint perfect matchings** (Lemma R8). Quoted from
   [`LabbateRomaniello2024`], Lemma 2.1, which attributes it to Lovász and Plummer, *Matching
   Theory*, Lemma 8.3.1 (*the book was not seen*). The same survey (its section 5) reports the
   use of this rule for the parity of the number of cycles of the 2-factors of regular
   bipartite graphs, in work of Abreu, Diwan, Jackson, Labbate and Sheehan (2008) on "pseudo
   2-factor isomorphic" graphs (*the 2008 paper was not seen*).
5. **Pfaffian graphs.** [`BjorklundKaskiNederlof2023`]: a cubic bipartite Pfaffian graph has
   either no Hamiltonian cycle or at least six (their Corollary 5), and, for minimum degree
   three, none or at least four through any edge (their Corollary 4). *Read on 2026-12-02; the
   exact hypotheses of the two corollaries should be taken from the paper.* The bound "at least six Hamiltonian cycles" for the graphs of
   Corollary R7 would therefore follow from their paper together with the hypothesis of R7; it
   is not a result of this project.
6. **Barnette's conjecture and three-edge paths.** [`GorskySteinerWiederrecht2022`], Theorem
   4.16: Barnette's conjecture is equivalent to the statement that every three-edge path of a
   cubic 3-connected Pfaffian bipartite graph lies on a Hamiltonian cycle. *Read on
   2026-12-02.*

## Related work

- A manuscript in the public repository `openai/math` (result family 180, "Paired states and
  Hamiltonian cycles in cubic bipartite planar graphs", dated 24 September 2026) claims a
  proof of Barnette's conjecture, and in its Corollary 7.2 that every three-edge path of a
  cubic 3-connected Pfaffian bipartite graph lies on a Hamiltonian cycle. It was read on
  2026-12-02 and was the occasion for computing the numbers h(Π). **It was not verified in
  this project, and no peer-reviewed publication of it was found.** The only use made of it is
  as the explicit hypothesis of Corollary R7. It has no entry in `references.bib`, because it
  was not re-read at its source when the references were checked on 2026-12-03.
- [`DeligkasMertziosSpirakisZamaraev2020`] concerns algorithms for a second Hamiltonian cycle;
  it was read for the literature search and contains no statement of the kind of R1 to R3.
- The graphs for the computations were generated with nauty [`McKayPiperno2014`]. The formal
  proofs use Lean 4 [`deMouraUllrich2021`] and Mathlib [`mathlib2020`].

## Literature search record

The searches of 2026-12-02 were made with an AI system (web search and reading of the papers
found; see [`ai-contributions.md`](ai-contributions.md#ai-4)). The exact search queries were
not retained; this is a limitation of the record. MathSciNet and zbMATH were **not**
consulted.

| Date | Source | Query | Outcome |
|---|---|---|---|
| 2026-12-02 | Web search, three passes | Parity of the number of Hamiltonian cycles through a prescribed path in cubic bipartite graphs; relation to G − u − v (queries not retained) | No statement of Theorem R1, of a parity statement for a prescribed path of more than one edge, or of a relation to G − u − v was found. |
| 2026-12-02 | Papers read for R1, R4 to R7: [`BjorklundKaskiNederlof2023`], [`GorskySteinerWiederrecht2022`], [`CameronEdmonds1999`], [`DeligkasMertziosSpirakisZamaraev2020`]; and, as recorded in the research note of that day and not re-checked at the source on 2026-12-03: Nakanishi (arXiv 1812.06404), Holton and Aldred (1999), Li and Liu (arXiv 2406.07942), Florek (arXiv 2309.09578), Haddadan's thesis on a second Hamiltonian cycle in Barnette graphs (Waterloo, 2015), the abstract of Thomason (1978) | Reading | None states R1 or R4. Three of the papers were read only in their first two thirds. One survey ("Hamilton cycles in cubic graphs") could not be opened. |
| 2026-12-02 | Web search, four passes | The number of Hamiltonian cycles of cubic bipartite graphs modulo 4 (queries not retained) | No statement of Theorem R2 found. |
| 2026-12-02 | [`LabbateRomaniello2024`], read for R2, R3, R9 to R11 (about four fifths word for word, the end in summary) | Reading | No statement on the number of Hamiltonian cycles modulo 4, none on the parity of the number of 2-factors with a given number of cycles, none on Hamiltonian cycles after deleting two vertices; the reduction at an edge is not used there (its operations are the star product and the reduction at a 3-edge cut). |
| 2026-12-02 | Web search, one pass | Hamiltonian cycles modulo 4 and edge 3-colourings by signs of matchings (Proposition R9; query not retained) | Nothing found. One pass is not sufficient for an assessment; the novelty of R9 is recorded as unassessed. |
| 2026-12-03 | Publisher, arXiv and library pages | Bibliographic check of every reference | Six references verified at the source and entered in `references.bib`; the others are listed below. |

**Limits of the search.** The search is not a systematic literature review. No database of
reviews was used, the queries were not kept, the classical papers of Tutte, Thomason and Bosák
were not read in full, and the proofs are elementary enough that the results may be known to
specialists without having been found. `NO_PRIOR_RESULT_FOUND` in `metadata.yaml` records the
outcome of this search and nothing more. An assessment by a specialist in Hamiltonian cycles
of cubic graphs is needed before any claim of novelty in a manuscript.

## References not verified at the source

These references are cited by name in this project. Their bibliographic data is given as it
appears in the reference lists of other papers; the originals were not seen, and they are not
in `references.bib`.

| Reference as seen | Where it was seen | Remark |
|---|---|---|
| W. T. Tutte, "On Hamiltonian circuits", J. London Math. Soc. 21 (1946), 98–101 | Two reference lists that agree | Source usually cited for Smith's theorem |
| A. G. Thomason, Ann. Discrete Math. 3 (1978), 259–268 | Two reference lists | **The title differs between the lists** ("Hamiltonian cycles and uniquely 3-edge colourable graphs" in [`LabbateRomaniello2024`]; "Hamilton cycles and uniquely edge-colourable graphs" in another list), so the title is not confirmed |
| J. Bosák, "Hamiltonian lines in cubic graphs", in Theory of Graphs (Proc. Int. Symp., Rome, July 1966), Gordon and Breach, New York, 1967, 35–46 | One reference list (a 1974 paper in Comment. Math. Univ. Carolinae) | Editor not confirmed |
| L. Lovász and M. D. Plummer, Matching Theory, Ann. Discrete Math. 29, North-Holland, Amsterdam, 1986 | Reference list of [`LabbateRomaniello2024`] | Lemma 8.3.1 is cited there for the sign rule |
| M. Abreu, A. A. Diwan, B. Jackson, D. Labbate, J. Sheehan, "Pseudo 2-factor isomorphic regular bipartite graphs", J. Combin. Theory Ser. B 98 (2008), no. 2, 432–442 | Reference list of [`LabbateRomaniello2024`] | |
| A. Kotzig | No reference found | Attribution of the evenness result to Kotzig is unverified |

## Attribution notes

- The exchange step in the proofs of Lemmas R4 and R15 is Thomason's lollipop step, used with
  a longer fixed prefix.
- The tool of Proposition R9 and Lemma R11, the signs of perfect matchings of a bipartite
  graph, is classical (item 4 above).
- The proofs, the computations and the Lean development were produced with an AI system; see
  [`ai-contributions.md`](ai-contributions.md).
