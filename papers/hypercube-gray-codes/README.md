# Symmetric Hamiltonian cycles of the hypercube and divisibility of the number of 7-bit cyclic Gray codes

Manuscript draft for the project
[`projects/hypercube-gray-codes`](../../projects/hypercube-gray-codes/). **Draft of
2026-12-06; proofs and Lean statements checked by the author (2026-12-06), not submitted,
not peer reviewed.** Source:
[`main.tex`](main.tex), bibliography [`references.bib`](references.bib). Build with `make`
(latexmk). The PDF built from the present source is
[`../pdf/hypercube-gray-codes.pdf`](../pdf/hypercube-gray-codes.pdf) (`make publish`).

## Correspondence with the project

| Paper | Project result |
|---|---|
| Theorem 1.1, parts (1)–(4) | R1, parts 1–4 |
| Theorem 1.2 | R5 |
| Table 1, n = 7, orders 8 and 16 | R2 |
| Table 1, order 4 | R4 |
| Table 1, n = 6 | R6 |
| Table 1, n = 4, 5 | brute force (R2, R4 evidence) |
| Equation (1) modulo 4 | R3 |
| Lemmas 3.1–3.4 | `proof.md#quotients` (Lemmas Q0–Q3) |
| Equation (2), Table 2 | `proof.md#proof-of-r5`, "The formula behind R4" |
| Section 4, parity (counts modulo 2^10) | `proof.md#exactness` |
| Section 5, exactness | `proof.md#exactness` |
| Section 5, zero counts | `proof.md#zero-counts` |
| Section 5, Burnside's lemma | `proof.md#burnside` |

The numbers are those of the PDF built from the present source.

## State of the draft

- Written by an AI system (`ai-contributions.md#ai-4` of the project) at the researcher's
  request, from the project's `results.md`, `proof.md` and experiment READMEs.
- The AI declaration was shortened on 2026-12-06 at the researcher's request ("this is a
  continue idea pursuing … I've been chasing for 15 years"). It states the researcher's
  long-standing line of research and summarizes the AI contributions. On 2026-12-06 the
  researcher also asked to remove the clause stating that the symmetry approach was among
  the system's suggestions ("remove the suggestion as it is well written on my side as
  well"); it was removed. The project records keep both accounts: the system's proposal in
  this project (`problem.md`, `ai-contributions.md#ai-1`) and the researcher's statement that
  the approach is also in their own notes (`research-log.md`, 2026-12-06). The use of the
  automorphism group to classify Hamiltonian cycles of Q_6 is in any case due to Haanpää and
  Östergård (2014), cited in the draft.
- The section "Formal verification and reproducibility" names the Lean declarations and
  states that their statement correspondence has not been reviewed, so that no result is
  recorded as formally verified.
- The bibliography contains only entries checked against the source (see the project's
  `references.bib`). The full text of Haanpää and Östergård was read on 2026-12-06 (copy
  provided by the researcher): Theorem 1.1 (1)–(2), Lemma 3.1 and the row n = 6 of Table 1 are
  theirs, and the draft now says so; the row n = 6 is presented as a check, not as new.
- Revised on 2026-12-06 after a second (adversarial) review forwarded by the researcher
  (project `research-log.md`, "Second external review"): odd-prime sentences corrected,
  wording of the proof of Theorem 1.1(4) corrected, Table 2 (weights in equation (2)), the
  parity reduction, the zero counts, edges of quotient paths, the Lean remark, the journal
  version of Gregor–Merino–Mütze, and the title (formerly "... and the number of 7-bit cyclic
  Gray codes"). The same day a third counter confirmed all 46 n = 7 counts modulo 2^16 and
  modulo 65521 (Section 5).
- Revised again on 2026-12-06 after reviews of revisions 5 and 6 (`research-log.md`, "Third
  review round" and "Review of revision 6"): the certificate 154 and the Held–Karp recursion;
  then the proof of Theorem 1.2 shortened to three parities (the reviewer's reduction, credited
  in Section 4), the Klein-group term derived by counting ordered pairs (g, s), "at most 32
  vertices" in the abstract, a statement of which computations each input of Theorem 1.2
  rests on, and Table 3 (appendix) with the 46 coefficients and residues. After the review
  of revision 7: the residue modulo 16 stated for a(7)/8! (16 · 8! divides a(7) if and only if
  #O2 is even), and the multiplicities of the order-8/16 enumeration explained in Section 5.
- The draft claims novelty for nothing; it states where the literature consulted did not
  contain a result.

## To do before any publication

1. Done 2026-12-06: the author's check of the proofs and of the statement correspondence of
   the Lean formalization (`projects/hypercube-gray-codes/verification.md`); the verification
   statement and the AI declaration were updated.
2. A specialist's assessment of novelty (Theorem 1.1 (3)–(4) may be folklore; parts (1)–(2)
   and the n = 6 distribution are due to Haanpää and Östergård).
3. Archive a release of the repository and cite its DOI (`PUBLISHING.md`).
4. Choose a venue and follow its policy on AI use.
