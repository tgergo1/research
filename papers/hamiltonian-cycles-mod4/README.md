# The number of Hamiltonian cycles of a cubic bipartite graph modulo 4

Manuscript draft for the project
[`projects/hamiltonian-cycles-mod4`](../../projects/hamiltonian-cycles-mod4/). **Draft of
2026-12-03; not submitted, not reviewed.** Source: [`main.tex`](main.tex), bibliography
[`references.bib`](references.bib). Build with `make` (latexmk). The PDF built from the present source is
[`../pdf/hamiltonian-cycles-mod4.pdf`](../pdf/hamiltonian-cycles-mod4.pdf) (`make publish`).

## Correspondence with the project

| Paper | Project result | | Paper | Project result |
|---|---|---|---|---|
| Theorem 1.1 | R1 | | Lemma 5.1 (sign rule) | R8 |
| Theorem 1.2 | R2 | | Proposition 5.2 | R9 |
| Theorem 1.3 | R3 | | Lemma 6.1 | R10 |
| Lemma 2.1 | R4 | | Lemma 6.2 | R11 |
| Corollary 4.1 | R5 | | Lemma 6.3 | R12 |
| Corollary 4.2 | R6 | | Lemma 6.4 | R13 |
| Corollary 4.3 | R7 | | Corollary 6.5 | R14 |
| Open question 1 | K1 | | Lemma 7.1, Corollary 7.2 | R15, R16 |

The numbers are those of the PDF built from the present source.

## State of the draft

- The section "Formal verification and reproducibility" names the Lean declarations
  (`Research.Projects.HamiltonianCyclesMod4.*`, Lean 4.36.0, Mathlib v4.36.0) and says what
  they do not cover. It states that the author reviewed the correspondence between the
  formal statements and the statements of the paper on 2026-12-03, on a comparison prepared
  with an AI system, and which statements are recorded as formally verified under
  [`VERIFICATION.md`](../../VERIFICATION.md) (Theorems 1.1 to 1.3, Lemma 2.1, Corollaries
  4.1 and 4.2, Lemmas 6.2 and 7.1) and which are not. No archived version (DOI) exists yet.
- The declaration on the use of artificial intelligence describes the present state: the
  statements, proofs, Lean code, computations, literature search and this draft were produced
  with an AI system, and the author's own check is not complete. It must be brought up to
  date before any submission: on 2026-12-03 the author reported that they had checked the
  written proofs in the project's `proof.md` and found no issues (project `verification.md`).
- The bibliography contains only entries checked against the source on 2026-12-03. The
  classical sources (Tutte 1946, Thomason 1978, Bosák 1967, Lovász and Plummer 1986, Abreu et
  al. 2008) are named in the text by author and year without entries, because they were seen
  only in reference lists of other papers; see
  [`background.md`](../../projects/hamiltonian-cycles-mod4/background.md).
- The draft makes no claim of novelty.

## To do before submission

1. The update of the verification statement and of the AI declaration after the author's
   check of the proofs of 2026-12-03 (project `verification.md`), and a check of the proofs
   as they appear in this manuscript.
2. An assessment by a specialist of whether the three theorems are known.
3. Check the classical references against the originals and add them to the bibliography;
   look for published versions of the arXiv preprints.
4. Corollary 4.3 uses a statement of an unreviewed manuscript only as a hypothesis. Decide
   whether to keep the corollary and how to refer to that manuscript.
5. Archive a release of the repository and cite its DOI ([`PUBLISHING.md`](../../PUBLISHING.md)).
6. Choose a venue and follow its policy on AI use.

## History

The first draft (article class, citing the Lean development for Lean 4.33.1 in the
repository `tgergo1/hamiltonian-cycle-in-polynomial-time`, commit `27c0831`) was merged into
this repository on 2026-12-03 as `cubic-bipartite-mod4/paper.tex`. The present file replaces
it: it uses the repository's manuscript template, refers to the Lean development in this
repository, removes two venue claims and several bibliography entries that could not be
confirmed, and replaces the acknowledgement by the AI declaration.
