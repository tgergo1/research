# Symmetric Hamiltonian cycles of the hypercube and divisibility of cyclic Gray-code counts

Manuscript draft for the project
[`projects/hypercube-gray-codes`](../../projects/hypercube-gray-codes/). **Draft of
2026-12-07; proofs of the earlier draft's results checked by the author (2026-12-06), Lean
statement correspondence reviewed by the author (2026-12-07), proofs of the newer results not
yet checked; not submitted, not peer reviewed.** Source: [`main.tex`](main.tex), bibliography
[`references.bib`](references.bib). Build with `make` (latexmk, pdfLaTeX). The PDF built from
the present source is [`../pdf/hypercube-gray-codes.pdf`](../pdf/hypercube-gray-codes.pdf)
(`make publish`, with the TeX Live 2023 of Ubuntu 24.04). Do not commit a PDF built with
another engine (such as `tectonic`): the Papers workflow checks that the committed PDF is
byte-identical to the `make publish` build.

The version deposited on Zenodo is revision 9 of 2026-12-06 (repository commit `65c0bb7`),
which covers R1–R6 only.

## Correspondence with the project

| Paper | Project result |
|---|---|
| Theorem 1.1, parts (1)–(4) | R1, parts 1–4 |
| Theorem 1.2, part (1) and Eq. (2) | R3, R5, R9 (part 1) |
| Theorem 1.2, parts (2)–(3) and Eqs. (3)–(4) | R11, parts 1–2 |
| Theorem 1.2, part (4) and Eq. (5) | R14 |
| Table 1, n = 4, 5 | brute force (R2, R4, R6 evidence) |
| Table 1, n = 6 | R6 (reproducing Haanpää–Östergård 2014, Table 4 & Eq. (8)) |
| Table 1, n = 7 (orders 4, 8, 16) | R2, R4 |
| Table 1, n = 8, 9, 10 (top tiers) | R8, R13 (part 1) |
| Lemma 2.2, parts (1)–(2) | `proof.md#quotients` (Lemma Q0), R7 (part 1) |
| Proposition 2.3, parts (1)–(3) | R9 (part 2, signed-involution classification) |
| Lemma 3.1, parts (1)–(3) | `proof.md#quotients` (Lemma Q1), `proof.md#zero-counts`, R7 (part 2) |
| Proposition 3.2, parts (1)–(3) and Eqs. (6)–(7) | `proof.md#quotients` (Lemma Q2), R9 (part 2), R12 (parts 1–2) |
| Lemma 3.3 | `proof.md#quotients` (Lemma Q3) |
| Lemma 3.4 | R7 (part 3, dihedral central half-quotient Lemma Q3′) |
| Theorem 3.5, parts (1)–(3) | R12 (parts 3–4, dihedral reflection dichotomy and non-self-duality) |
| Proposition 3.6, Eqs. (8)–(13) | R7 (parts 4–5, wreath normalizers and Möbius recurrences) |
| Theorem 3.7, parts (1)–(5) | R15 (path stabilizer dichotomy, orbit decomposition, parity criterion, simple quotient reduction) |
| Corollary 3.8, parts (1)–(4) | R17 (exact $64\cdot 6!\mid \mathrm{A284673}(6)$, $128\cdot 6!\mid \mathrm{A091299}(6)$, $128\cdot 6!\mid \mathrm{A006070}(6)$, $2\mid \mathrm{A342631}(6)$, $2^{10}\mid F_{\mathrm{refl}}((1^+)^6(1^-))$) |
| Table 2, Eq. (14), Remark 4.1 | `proof.md#proof-of-r5`, `proof.md#exactness` |
| Table 3 | R8, R13 (`experiments/2026-12-06-general-quotients/high_order_results.txt`) |
| Theorem 5.1, parts (1)–(3) and Eq. (15) | R9 (parts 3–4) |
| Table 4 | R10 (part 1, exact SNF 2-adic valuation spectrum of H_s and B_s) |
| Section 6, quotient counts & Burnside check | R2, R4, R6, R8, R10 (part 2), R13 (part 1) |
| Section 6, Eq. (16) and Table 5 | R10 (parts 3 and 5, Q_7 involution profile and SIS estimates) |
| Section 6, Table 6, path census & Level-3 barriers | R10 (parts 4–5), R13 (part 2), `attempts/2026-12-06-q7-hamming-layer-explosion.md`, `attempts/2026-12-06-q6-paths-level3-barrier.md` |
| Section 6, Table 7 | R16 (`experiments/2026-12-07-symmetric-paths/`, exact $P_2(1..6)$ and $P(1..5)$) |
| Remark 4.1 (three parities) and Appendix A (parity certificate) | R5 |
| Section 7 and Appendix B | `verification.md`, `Research/Projects/HypercubeGrayCodes.lean` |
| Section 8 | `background.md`, `references.bib` |
| Section 9 | open questions (exact v_2(a(7)), top-tier orbit evenness, D_4(Q_8)/D_8(Q_9), A091299(6) and a(7)) |

The numbers are those of the 39-page PDF built from the present source.

## State of the draft

- Initially drafted by Claude (`ai-contributions.md#ai-4`), expanded on 2026-12-06 to cover
  `R1`–`R14` (`ai-contributions.md#ai-7`), updated on 2026-12-07 (`ai-contributions.md#ai-8`)
  to incorporate `R15`–`R17` and unconditional `R12(4)`, and further updated on 2026-12-07
  (`ai-contributions.md#ai-9`) to incorporate the adversarial review additions (`stabilizer_embeds_dihedral`,
  `isCyclic_R`, `index_R_le_two`, unconditional `card_normalizer_zpowers_B_eq`, and minimal
  modular/parity refinements) from the project's `results.md`, `proof.md`, `verification.md`,
  and experiment outputs.
- Merged on 2026-12-07 with the revisions made on `main` in the meantime (PR #15: reviews of
  revisions 5–7, the three-parity proof of 8 · 8! | a(7) with the parity certificate, the
  ordered-pair derivation of the Klein-group term, the independent pair count of the orders 8
  and 16, the Haanpää–Östergård attributions); see `ai-contributions.md#ai-12`.
- The AI declaration states the researcher's fifteen-year line of research and summarizes the
  AI contributions. On 2026-12-06 the researcher asked to remove the clause stating that the
  symmetry approach was among the system's suggestions ("remove the suggestion as it is well
  written on my side as well"); it was removed, and was removed again on 2026-12-07 after the
  expanded draft had reintroduced it. The project records keep both accounts: the system's
  proposal (`problem.md`, `ai-contributions.md#ai-1`) and the researcher's statement that the
  approach is also in their own notes (`research-log.md`, 2026-12-06).
- Section 7 ("Formal verification and reproducibility") and Appendix B list the Lean 4.36.0
  declarations. The author reviewed their statement correspondence on 2026-12-07; Theorem 1.1
  (R1) is recorded as formally verified, the conditional and partial formalizations as in
  progress.
- The bibliography contains only entries checked against the source or publisher/arXiv page
  (`projects/hypercube-gray-codes/references.bib`), including the full 17-page text of Haanpää
  and Östergård (2014), audited on 2026-12-06; Section 8 notes explicitly where full texts were
  read versus where bibliographic records were checked online.
- The draft makes no unverified claims of novelty; Section 8 distinguishes known results from
  what was not found in the literature consulted.

## To do before any publication

1. Done for the earlier draft's results (proofs, 2026-12-06) and for the Lean statement
   correspondence (2026-12-07). Open: the author's check of the written proofs of the newer
   results (R7–R17); then update the verification statement and the AI declaration.
2. Check the exact theorem numbering inside the full PDF of Bodlaender–Cygan–Kratsch–Nederlof
   (2015) cited in Theorem 5.1(3) (verified computationally for 1 ≤ s ≤ 5 in Table 4), and
   obtain a specialist's assessment of novelty of the n ≥ 7 results.
3. Archive a release of the repository and cite its DOI (`PUBLISHING.md`).
4. Choose a venue and follow its policy on AI use.
