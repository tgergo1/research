# Research log

Dated, append-only record of the work on this project, including unsuccessful
approaches. Use the entry format in
[`templates/research-log.md`](../../templates/research-log.md). Corrections are made
by adding a new entry that references the earlier one, not by rewriting history.

## 2026-12-05 — Stabilizers of Hamiltonian cycles of Q_n, and a(7) modulo 4 · 8!

- **Goal:** Obtain exact information about the unknown number a(7) of Hamiltonian cycles of
  Q_7 from the action of B_7 = Aut(Q_7) (the researcher's choice, `problem.md`).
- **Work done:** The stabilizer of a Hamiltonian cycle was shown to embed in the dihedral
  group of the cycle, with cyclic rotation part of order at most 2^(⌊log₂ n⌋+1) (Theorem R1).
  This rules out the residues modulo odd primes that the proposal had suggested (see
  `problem.md`, refinements). The cycles with stabilizer of order at least 8 were enumerated
  for n ≤ 7 by searches in quotient graphs, in Python and in C, and counted by orbits
  (`experiments/2026-12-05-symmetric-cycles/`).
- **Results:** Proved (written proof, not yet checked by the researcher): R1, in particular
  8! divides a(7). Computational: R2, the orbit counts for n = 4 to 7. Proved from R2: R3,
  4 · 8! divides a(7). Checks: agreement with a(n) for n = 3 to 6 (non-trivially for n = 3
  and 5), brute force for n = 4 (and n = 5, see the experiment's README), agreement of the
  two implementations.
- **Problems and failed approaches:** The first n = 7 run without the reduction by
  conjugation of the reflections was too slow and was stopped; it is superseded by the
  recorded run and left no result.
- **Statement changes:** The research question was narrowed from residues modulo 2, 3, 5
  and 7 to residues modulo powers of 2 (`problem.md`).
- **AI involvement:** [`ai-contributions.md#ai-1`](ai-contributions.md#ai-1).
- **Next steps:** The researcher's check of `proof.md`. A Lean formalization of R1. The
  parity of the number of orbits with stabilizer of order 4 (a(7) modulo 8 · 8!).

## 2026-12-05 — Lean formalization of R1; brute force for n = 5; orbits with stabilizer of order 4

- **Goal:** The researcher asked for both proposed next steps: a Lean formalization of R1,
  and a(7) modulo 8 · 8!.
- **Work done:** R1 was formalized in `Research.Projects.HypercubeGrayCodes`: the stabilizer
  bound (as a divisibility), 2^n n! ∣ a(n) · 2^(⌊log₂ n⌋ + 2), 8! ∣ a(7), and the
  non-vacuity statement 0 < a(7) (binary reflected Gray code). The n = 5 brute force of the
  symmetric-cycles experiment was completed. For the orbits with stabilizer of order 4, a
  counting method (inclusion–exclusion in 32-vertex quotients and Möbius inversion over the
  stabilizer types) was written and validated (`experiments/2026-12-05-order-four/`).
- **Results:** The Lean proof builds and passes the axiom audit and kernel replay locally;
  the statement correspondence is drafted in `verification.md` and not reviewed, so the
  formalization is `IN_PROGRESS`. Brute force for n = 5: 906545760 cycles, 237675 orbits;
  orbits by stabilizer order 1, 2, 4, 8, 16: 234543, 3024, 90, 16, 2, in agreement with R2.
  The order-4 method gives 3 (n = 4) and 90 (n = 5), equal to the brute-force values, and the
  correct residue of a(6)/2880 modulo 8. The n = 7 computation is running.
- **Problems and failed approaches:** None. A first draft of the Lean non-vacuity proof hit
  Lean's default recursion depth and needed `set_option maxRecDepth`. Reflections that fix a
  vertex of a cycle are impossible for n ≥ 3 (an involution of B_n with a fixed vertex fixes
  at least 2^⌈n/2⌉ vertices), which simplified the counting (experiment README).
- **Statement changes:** None. The formal statements are the divisibility form of R1
  (`verification.md`).
- **AI involvement:** [`ai-contributions.md#ai-2`](ai-contributions.md#ai-2).
- **Next steps:** The researcher's review of the statement correspondence. The n = 7 result
  for a(7) modulo 8 · 8!.

## 2026-12-05 — a(7) modulo 8 · 8!

- **Goal:** The second half of the researcher's request: a(7) modulo 8 · 8!.
- **Work done:** The n = 7 counts of `experiments/2026-12-05-order-four/` (46 jobs) were run
  on the researcher's computer (Apple M5 Pro, 18 cores, 2 h 42 min), as the researcher chose
  for long runs. Two attempts to run them in the cloud container were interrupted by
  restarts of the container after 5 jobs; those 5 jobs and 2 more were used as a cross-check.
- **Results:** Computational: R4, 5,524,199,587,634 orbits with stabilizer of order 4 for
  n = 7 (and 3, 90, 220165 for n = 4, 5, 6). Proved from R2 and R4: R5, 8 · 8! divides a(7).
- **Problems and failed approaches:** The cloud runs did not survive restarts of the
  container; the program is resumable, but the long run was moved to the researcher's
  computer. On that computer the compiler has no OpenMP, so each job ran on one core.
- **Statement changes:** None.
- **AI involvement:** [`ai-contributions.md#ai-2`](ai-contributions.md#ai-2).
- **Next steps:** The researcher's review of the Lean statement correspondence and of
  `proof.md`. The parity of the number of orbits with stabilizer of order 2 (a(7) modulo
  16 · 8!) would need a new method (64-vertex quotients).

## 2026-12-05 — Response to an external review

- **Goal:** The researcher forwarded an external assessment of R1–R5 ("Mathematical
  correctness and novelty assessment") and asked how to proceed. Its pre-publication list:
  exactness of the counts computed modulo 2^64; an independent check of R5, preferably by a
  different algorithm; proofs of the quotient correspondences including the reflection cases;
  a comparison with Haanpää–Östergård; adopting the sharper Gregor–Merino–Mütze bound in R1;
  review of the Lean correspondence; contacting researchers; an OEIS submission. The last
  three are left to the researcher.
- **Work done:** (1) Exactness: the residues alone determine the number of orbits with
  |Stab| = 4 modulo 2^51, which suffices for R5 (`proof.md#exactness`); the earlier wording
  "exact, all below 2^45" was circular and was replaced. A second counter, `fdp.cpp`
  (frontier dynamic programming, exact with overflow checks), recomputes the counts. (2) The
  Burnside check (`prep2.py`, `burnside.py`) reproduces the known numbers of orbits for
  n = 4, 5, 6, the last equal to the 777739016577752714 of Haanpää and Östergård. (3) Proofs of
  Lemmas Q0–Q3 (`proof.md#quotients`) and a check that signed cycle types are conjugacy
  classes for n ≤ 7. (4) R1 part 4.
- **Results:** R1 part 4 (with a quoted lemma). R6: the n = 6 orbits by stabilizer order. The
  46 counts behind R4 for n = 7 are exact: recomputed modulo 2^61 − 1 (2 h 59 min on the
  researcher's computer) and combined with the earlier residues and a trivial bound; the
  value 5,524,199,587,634 is unchanged. `fdp.cpp` confirmed 17 of the 46 counts.
- **Problems and failed approaches:** The first version of `fdp.cpp` sized its hash tables
  generously and was killed for memory on the heavier n = 7 jobs in the 15 GB cloud
  container; compacting the tables helped, but several n = 7 jobs still need more memory,
  and some need frontiers wider than 16 (128-bit keys). They run on the researcher's
  computer and take hours each; one (job 013) exceeded 98 GB and was stopped, and the
  `fdp.cpp` run was ended after about 9 hours with 17 of 46 jobs done, once the exact values
  were available by the second modulus. BSD `xargs` on macOS rejected the original
  `runfd.sh`.
- **Statement changes:** R1 gained part 4 (2026-12-05), a sharper divisibility for n ≥ 3 that
  rests on Lemma 3.2 of Gregor, Merino and Mütze; parts 1–3, which are formalized, are
  unchanged. Reason: the review recommended adopting the known sharper bound with
  attribution.
- **AI involvement:** [`ai-contributions.md#ai-3`](ai-contributions.md#ai-3).
- **Next steps:** The researcher's review of the proofs and of
  the Lean correspondence; contacting specialists and the OEIS remain the researcher's
  decision. Whether the involution quotients of Q_7 (64 vertices) are within reach of
  `fdp.cpp`, which would give a(7) modulo 16 · 8! through R6's method.

## 2026-12-06 — Manuscript draft

- **Goal:** The researcher asked what is next and chose, among a manuscript draft, an estimate
  of a(7) by sampling, and an attempt at a(7) modulo 16 · 8!, the manuscript ("Write the note
  (preprint draft)").
- **Work done:** `papers/hypercube-gray-codes/` (draft of 2026-12-06, PDF in `papers/pdf/`).
  Before proposing the options, a quick test of the third: a greedy vertex order on the
  quotients of Q_7 by fixed-point-free involutions (64 vertices) gives frontiers of 25 to 33
  vertices, against 17 for Q_6, where the exact counter already needed hours and tens of
  gigabytes; so the order-2 counts for n = 7 are out of reach of the present programs.
- **Results:** None new.
- **Problems and failed approaches:** None.
- **Statement changes:** None.
- **AI involvement:** [`ai-contributions.md#ai-4`](ai-contributions.md#ai-4).
- **Next steps:** The researcher's check of the draft, the proofs and the Lean statement
  correspondence; a specialist's view on novelty; archiving and a venue are the researcher's
  decisions.

## 2026-12-06 — Second external review

- **Goal:** The researcher forwarded an adversarial review of the manuscript draft (reviewer
  not identified to the system; the text cites web sources in the style of an AI research
  tool, so it is not recorded as a review by a qualified person). Its verdict: Theorem 1.1
  and Lemmas 3.1–3.4 correct, equation (2) correct, Table 1 consistent; Theorem 1.2
  plausible but resting on 24 n = 7 counts confirmed only by one algorithm; two errors of
  wording; reproducibility to be hardened; novelty unresolved without the full text of
  Haanpää and Östergård.
- **Work done:** Each claim was checked against the repository. Confirmed: the reported
  numbers equal ours; the odd-prime sentence (draft, pages 2 and 8) was false as written,
  since the odd part of n! divides a(n) (contained in R1, part 3); the proof of Theorem 1.1(4)
  spoke of "the generator" of R acting by N/|R| positions, whereas only some generator does;
  the 11 zero cyclic counts follow from a bipartition argument; the counts modulo 2^10
  suffice for R5. Changes: draft corrected on these points, plus a table of the weights in
  (2), the remark that quotient paths are sequences of edges, the Lean remark that the
  divisibility needs only the action of the group of order 2^n n!, the journal version of
  Gregor–Merino–Mütze (Ann. Comb. 28 (2024) 379–437, checked on the publisher's page), and the
  title "... and divisibility of the number of 7-bit cyclic Gray codes" (the review noted
  that the old title could suggest that a(7) had been computed). Pipeline: `jobs.py` (job
  identifiers, resumption only for outputs recorded as produced from the same input and
  program, completeness checks), used by `run4.sh`, `runp.sh`, `runfd.sh`, `combine4.py`
  and `crt4.py`; tested on n = 4, 5 by deleting, copying, corrupting and reordering outputs;
  `jobs_n<n>.ids`; `combine4.py` now checks the zero counts and prints the parity bound.
  The raw files of the runs on the researcher's computer were committed (`raw/`, 390 KB) with
  an environment record and checksums.
- **Results:** No result changed. New proved facts: the zero-count lemma
  (`proof.md#zero-counts`) and the reduction of R5 to the counts modulo 2^10.
- **Problems and failed approaches:** The per-job files of the modulo-2^64 run of n = 7
  (2026-12-05) no longer exist: they were in an ignored folder of a temporary checkout that
  was removed after `count4_n7.txt` had been committed; only that collected file and the run
  logs as reconstructed from the session transcript remain. The full text of Haanpää and
  Östergård could not be obtained: the publisher's site refuses the cloud container's proxy
  (HTTP 403) and answers the researcher's computer with a bot check. Not done: an independent
  check of the 24 non-zero counts not confirmed by `fdp.cpp`.
- **Statement changes:** None to R1–R6. The manuscript's sentence on odd primes was corrected
  (it claimed that symmetry gives no information modulo odd primes).
- **AI involvement:** [`ai-contributions.md#ai-5`](ai-contributions.md#ai-5).
- **Next steps:** An independent count of the 24 remaining jobs modulo 2^10 by a different
  algorithm or implementation; the full text of Haanpää and Östergård; the researcher's
  check of the proofs and of the Lean statement correspondence.

## 2026-12-06 — Third counter for the n = 7 order-4 counts

- **Goal:** The researcher chose to have the 24 n = 7 counts not confirmed by `fdp.cpp` counted
  independently ("Yes, write and run it").
- **Work done:** `count5.c` (with `run5.sh`, `cmp5.py`, and `prep4.py --elements`): it reads
  only the group elements of each job, checks them, builds the quotient itself and counts by
  Held–Karp dynamic programming, modulo 2^16 and, with `-DMODP`, modulo 65521. Tested on all
  jobs for n = 4, 5, 6 in the container; run on all 46 n = 7 jobs on the researcher's
  computer (two passes of about 56 minutes, 18 threads, at most 40.4 GB).
- **Results:** All 46 n = 7 counts agree in both passes. R5 now rests on two independent
  programs. No value changed.
- **Problems and failed approaches:** The first plan was a pass modulo 2^16 only; since the
  n = 7 counts are divisible by 2^7 to 2^16, those residues carry few bits, so a pass modulo an
  odd prime was added. The commit of the raw outputs on the researcher's computer needed the
  researcher's approval.
- **Statement changes:** None.
- **AI involvement:** [`ai-contributions.md#ai-5`](ai-contributions.md#ai-5).
- **Next steps:** The full text of Haanpää and Östergård; the researcher's check of the
  proofs and of the Lean statement correspondence.

## 2026-12-06 — Full text of Haanpää and Östergård

- **Goal:** Settle the novelty questions that depended on [`HaanpaaOstergard2014`]; the
  researcher provided the PDF (not committed: copyrighted).
- **Work done:** Section 3.2 read in full and compared with R1, Lemmas Q0–Q3, R2, R4, R6
  (`background.md`).
- **Results:** R6 is known: their Table 4 and eq. (8) give exactly our five numbers for n = 6;
  our computation is an independent reproduction by another method (novelty KNOWN). R1 parts 1
  and 2 are their Lemmas 1, 5 and Corollaries 1, 3, and Lemma Q0 is their Lemma 2; the
  zero-count lemma uses the argument of their Lemma 3. R2 and R4 are known for n = 6. They do
  not treat n = 7 and state no divisibility, so R1 parts 3–4 (as stated), R3, R5 and the n = 7
  values of R2 and R4 remain without prior record in the literature consulted.
- **Problems and failed approaches:** The earlier records said the n = 6 distribution was not
  found; that rested on the abstract alone and was wrong.
- **Statement changes:** None. Novelty assessments changed: R1, R2, R4 PARTIALLY_KNOWN; R6
  KNOWN. The draft now attributes these results and presents the row n = 6 as a check.
- **AI involvement:** [`ai-contributions.md#ai-5`](ai-contributions.md#ai-5).
- **Next steps:** The researcher's check of the proofs and of the Lean statement
  correspondence.

## 2026-12-06 — AI declaration of the draft

- **Goal:** The researcher asked to remove from the manuscript's AI declaration the clause
  that the use of the symmetry group of the cube to obtain residues of a(7) was among the AI
  system's suggestions: "In the AI part remove the suggestion as it is well written on my side
  as well".
- **Work done:** Clause removed; the declaration still summarizes the AI's tasks and points to
  the repository records.
- **Results:** None.
- **Problems and failed approaches:** None.
- **Statement changes:** None.
- **Record:** The researcher states that the symmetry approach is also written down in their
  own notes, as part of their long-standing line of research; the notes are not in this
  repository and their date was not given. The record of this project is unchanged: in the
  conversation that started it, the approach was proposed by the AI system (`problem.md`,
  `ai-contributions.md#ai-1`). The use of the automorphism group of Q_n to classify its
  Hamiltonian cycles is older than both (Haanpää and Östergård 2014).
- **AI involvement:** [`ai-contributions.md#ai-4`](ai-contributions.md#ai-4) (manuscript).
- **Next steps:** None for this item.

## 2026-12-06 — Third review round

- **Goal:** The researcher forwarded a third assessment (same unidentified reviewer; "minor
  revision"). It reports checking `count5.c`, the committed residues, the 24 Klein-group pieces
  against full centralizers (1336 eligible involutions in six classes, all covered once) and
  the 22 cyclic classes, and recomputing Σ q_j (F_j mod 2^10) = 154 from the residues.
- **Work done:** The certificate 154 was recomputed here from `count4_n7.txt` and from the
  `count5.c` residues (both 154). Added to the draft (Section 4) with the Held–Karp recursion
  (Section 5) and the range 3 ≤ n ≤ 7 where n ≤ 7 was written; `cmp5.py` now fails on missing
  jobs or unexpected moduli and prints the certificate; `count5.c` checks `pthread_create` and
  `pthread_join`; `combine4.py` prints the certificate.
- **Results:** No result changed.
- **Problems and failed approaches:** None.
- **Statement changes:** None.
- **AI involvement:** [`ai-contributions.md#ai-5`](ai-contributions.md#ai-5).
- **Next steps (the researcher's):** check of the proofs and of the Lean statement
  correspondence; an archived release with a DOI before any submission.

## 2026-12-06 — Review of revision 6

- **Goal:** The researcher forwarded a fourth assessment (same unidentified reviewer; "minor
  revision"). It proposes a shorter proof of R5, asks for a derivation of the Klein-group term
  without normalizers of marked groups, a notation fix in the Held–Karp recursion, a precise
  statement of which computations R5 rests on, "at most 32 vertices" in the abstract, a table
  of the 46 coefficients and residues, and a fix for stale outputs in `run5.sh`. It reports
  rechecking the committed residues (46/46 in both passes) and the certificate 154.
- **Work done:** The reduction was checked here: substituting the formula of R4 into the class
  equation gives a(7)/8! ≡ 4 (T − #O8(D4) − #O16) (mod 8), so the count #O8(C8) cancels and R5
  needs only the parities of T, #O8(D4) = 3840334 and #O16 = 1326 (`combine4.py` checks the
  identity for n = 4 to 7). Adopted in `proof.md` and in the draft, credited to the review.
  The Klein-group term is now derived by counting ordered pairs (g, s); the formula is
  unchanged. Added `certificate.py`, `certificate_n7.txt` and the appendix table; `run5.sh`
  removes an old output and key before recomputing a job, and `cmp5.py` rejects outputs whose
  key does not match the elements file (and the binary, if present).
- **Results:** No result changed. The dependencies of R5 are narrower: the exact value of
  #O4 and the number #O8(C8) are no longer used.
- **Problems and failed approaches:** The parities of #O8(D4) and #O16 for n = 7 rest on the
  single C implementation of R2 (checks as stated there); this is now said in R5 and in the
  draft.
- **Statement changes:** None.
- **AI involvement:** [`ai-contributions.md#ai-6`](ai-contributions.md#ai-6).
- **Next steps (the researcher's):** check of the proofs and of the Lean statement
  correspondence; an archived release with a DOI before any submission.

## 2026-12-06 — Review of revision 7

- **Goal:** The researcher forwarded a fifth assessment (same unidentified reviewer;
  "acceptable subject to minor corrections and author verification"). It reports extracting
  the 46 rows of the appendix table from the PDF (sum 154; cyclic part 116/3, Klein part
  346/3), that each term q_j r_j lies in 2Z_(2), and a rerun of its own enumeration of the
  stabilizers of order 8 and 16 for n = 5, 6, 7 that agrees with R2 (including the dihedral
  order-8 orbits for n = 7, which our Python implementation did not reproduce). It asks for
  the residue modulo 16 to be stated for a(7)/8! and for the multiplicity argument of the
  order-8/16 enumeration in the draft.
- **Work done:** Checked here: 116/3 + 346/3 = 154, every term q_j r_j in 2Z_(2), and
  1326 + 2 · 4166525 + 4 · 5524199587634 = 22096806684912 ≡ 0 (mod 16), so a(7)/8! ≡ 8 #O2
  (mod 16) and 16 · 8! divides a(7) if and only if #O2 is even. Draft: Remarks corrected
  accordingly; Section 5 now explains the enumeration and its multiplicities. The reviewer's
  enumeration program was mentioned but not provided, so it is recorded in R2 as reported,
  not as checked.
- **Results:** No result changed.
- **Problems and failed approaches:** None.
- **Statement changes:** None.
- **AI involvement:** [`ai-contributions.md#ai-6`](ai-contributions.md#ai-6).

## 2026-12-06 — The researcher's review of the proofs and of the Lean statements

- **Goal:** Record the author's check.
- **Work done:** The researcher wrote, at the end of the forwarded review of revision 7, "I
  completed my personal review of the mathematical proofs and Lean statement
  correspondence", and confirmed on a decision card that this was their own statement and a
  full review. Recorded: `statement_review` (reviewer Gergely Várhelyi-Tóth, 2026-12-06) with
  the statement and definitions fingerprints of the four declarations of R1 in
  `metadata.yaml`; `verification.md`, "Statement review of 2026-12-06".
- **Results:** Status changes: R1 EXPLORATORY → FORMALIZATION_IN_PROGRESS (proof checked by
  the researcher; formalization of parts 1 to 3 complete and reviewed, part 4 not
  formalized, so the formalization state stays IN_PROGRESS); R3 and R5 EXPLORATORY →
  PROOF_CANDIDATE (written proofs checked by the researcher; they rest on the computations R2
  and R4, which are listed as assumptions). R2, R4 and R6 are computations and stay
  EXPLORATORY. Review state unchanged (NOT_REVIEWED): a review by the author is not an
  independent review, and the external assessments are by an unidentified reviewer.
- **Problems and failed approaches:** No notes per item were given, so the record cannot say
  which steps were checked in what detail.
- **Statement changes:** None.
- **AI involvement:** the records were updated by an AI system at the researcher's request.
- **Next steps (the researcher's):** an archived release with a DOI before any submission;
  a specialist's assessment of novelty.

## 2026-12-06 — Independent count of the orbits with stabilizer of order 8 and 16

- **Goal:** The researcher forwarded the reviewer's verification program for R2; the listing
  was incomplete (it stops inside its order-16 function and has no order-8 dihedral part), so
  it could not be run. An independent check was written here instead.
- **Work done:** `experiments/2026-12-06-dihedral-check/`: counts of pairs (rotation,
  reflection) by dynamic programming over dihedral quotients, combined by double counting;
  no cycle is enumerated and no stabilizer computed. Shares no code with the earlier programs.
- **Results:** n = 5, 6, 7: C8, D4, D8 = 1, 15, 2; 74, 494, 20; 326191, 3840334, 1326, equal to
  R2. All three inputs of R5 are now each confirmed by two independent programs. No result
  changed.
- **Problems and failed approaches:** None.
- **Statement changes:** None.
- **AI involvement:** [`ai-contributions.md#ai-6`](ai-contributions.md#ai-6).

