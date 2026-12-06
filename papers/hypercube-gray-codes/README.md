# Symmetric Hamiltonian cycles of the hypercube and divisibility of the number of 7-bit cyclic Gray codes

Manuscript draft for the project
[`projects/hypercube-gray-codes`](../../projects/hypercube-gray-codes/). **Draft of
2026-12-06; not checked by the author, not submitted, not peer reviewed.** Source:
[`main.tex`](main.tex), bibliography [`references.bib`](references.bib). Build with `make`
(latexmk with pdfLaTeX; note line 2 retains `\pdfoutput=1` for arXiv) or with `tectonic` after
commenting out `\pdfoutput=1`. [`../pdf/hypercube-gray-codes.pdf`](../pdf/hypercube-gray-codes.pdf)
is built from the current [`main.tex`](main.tex) and [`references.bib`](references.bib) via
`tectonic`.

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
| Section 6, higher dimensions (Q_8, Q_9) | R7, R8 |
| Section 6, exact 2-adic valuation of a(7) and modular gluing | R9, R10 (parts 1–3) |
| Section 6, magnitude of a(7) and Hamming-layer obstruction | R10 (parts 4–5), `attempts/2026-12-06-q7-hamming-layer-explosion.md` |

The numbers are those of the PDF built from the present source.

## State of the draft

- Written by an AI system (`ai-contributions.md#ai-4` of the project) at the researcher's
  request, from the project's `results.md`, `proof.md` and experiment READMEs.
- The AI declaration was shortened on 2026-12-06 at the researcher's request ("this is a
  continue idea pursuing … I've been chasing for 15 years"). It states the researcher's
  long-standing line of research and summarizes the AI contributions, including that the
  symmetry approach to residues of a(7) was among the system's suggestions, as recorded in
  the project's `problem.md` and `ai-contributions.md#ai-1`.
- The section "Formal verification and reproducibility" names the Lean declarations and
  states that their statement correspondence has not been reviewed, so that no result is
  recorded as formally verified.
- The bibliography contains only entries checked against the source (see the project's
  `references.bib`), including the full 17-page text of Haanpää and Östergård (2014), audited
  on 2026-12-06 (`ai-contributions.md#ai-6`).
- Revised on 2026-12-06 after a second (adversarial) review forwarded by the researcher
  (project `research-log.md`, "Second external review"): odd-prime sentences corrected,
  wording of the proof of Theorem 1.1(4) corrected, Table 2 (weights in equation (2)), the
  parity reduction, the zero counts, edges of quotient paths, the Lean remark, the journal
  version of Gregor–Merino–Mütze, and the title (formerly "... and the number of 7-bit cyclic
  Gray codes"). The same day a third counter confirmed all 46 n = 7 counts modulo 2^16 and
  modulo 65521 (Section 5).
- The draft claims novelty for nothing; it states where the literature consulted did not
  contain a result.

## To do before any publication

1. The author's check of the proofs (Sections 2–4) and of the statement correspondence of
   the Lean formalization (`projects/hypercube-gray-codes/verification.md`); then update the
   verification statement and the AI declaration.
2. A specialist's assessment of novelty of the n ≥ 7 results and of the explicit divisibility
   statement of Theorem 1.1(3)–(4) (the n = 6 distribution in Table 1 is confirmed in Table 4
   and p. 992 of Haanpää and Östergård 2014).
3. Archive a release of the repository and cite its DOI (`PUBLISHING.md`).
4. Choose a venue and follow its policy on AI use.
