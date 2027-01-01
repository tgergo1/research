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

## 2026-12-06 — Full-text audit of Haanpää and Östergård (2014) and five-stage research roadmap

- **Goal:** Audit the full text of Haanpää and Östergård (*Math. Comp.* **83** (2014), 979–995,
  provided by the researcher) against R1–R6, and execute the five-stage research roadmap:
  (1) generalize the mathematical quotient/Möbius framework to arbitrary dimensions $n \ge 3$,
  (2) compute high-order symmetry classes of $Q_8$ and $Q_9$, (3) develop a specialized modular
  counting algorithm and analyze $2$-adic matching-gluing rank compression, (4) analyze the exact
  $2$-adic valuation of $a(7)$ via the remaining involution classes of $B_7$, and (5) evaluate
  exact enumeration of $a(7)$ alongside an unbiased calibrated SIS estimate.
- **Work done:**
  1. *Literature audit:* Read all 17 pages of Haanpää and Östergård (2014). Confirmed digit-for-digit
     agreement of all $n = 6$ numbers in R2, R4, and R6 (including the cyclic/reflected splits
     `74/494` at order 8 and `24559/195606` at order 4) with their Table 4 (p. 991) and Eq. (8)
     (p. 992), and of R1 parts 1–2 with their Section 3.2 (Lemmas 1 and 5, Corollaries 1 and 3).
     Updated `background.md`, `references.bib`, `results.md`, and `metadata.yaml` accordingly.
  2. *Generalized framework (Theorem R7 and R1 part 4):* Wrote a self-contained elementary
     bipartition proof of R1 part 4 (excluding rotation order $2n$ when $n = 2^m \ge 4$ because
     elements of order $2^{m+1}$ in $B_{2^m}$ are negative $n$-cycles of odd translation weight while
     $N/(2n)$ is even), and proved Theorem R7 (`proof.md#proof-of-r7`): free vertex action for
     $n \ge 3$, arbitrary cyclic rotation bijection Lemma Q1′, arbitrary dihedral central half-turn
     quotient bijection Lemma Q3′, closed-form wreath-product centralizers and normalizers, and
     coupled recursive Möbius formulas.
  3. *High-order symmetry classes of $Q_8$ and $Q_9$ (Computation R8):* Implemented `prep_gen.py`
     (verified against brute-force $B_n$ enumeration for $n = 4, 5, 6$), 18-thread SIMD dihedral
     half-quotient inclusion–exclusion `dih_ie.c` (`mod 2^64` and `mod (2^61-1)`), independent
     128-bit Held–Karp DP `dih_hk.c`, and 18-thread bipartite-accelerated cyclic inclusion–exclusion
     `count_cyc_mt.c` (`mod 2^64` and `mod (2^61-1)`) in `experiments/2026-12-06-general-quotients/`.
  4. *Modular counting & $2$-adic valuation of $a(7)$ (Theorem R9, Computation R10):* Proved the
     modulo-16 bifurcation $a(7)/8! \equiv 8 O_2(7) \pmod{16}$, reduced the 16 free involution
     classes of $B_7$ to 10 active 64-vertex quotient jobs (9 of palindromic BFS layer width 20, 1 of
     width 24), proved the doubled-cut and `OEIS A091299(6)` reductions, proved and implemented the
     2-bit-per-slot Cut-and-Count parity solver (`cc_mod2.cpp`), and computed the exact $2$-adic
     Smith Normal Form rank spectrum of $H_s$ and $B_s$ for $1 \le s \le 5$ (`snf_gluing.py`).
  5. *Feasibility and statistical study of $a(7)$ (Computation R10, `attempts/`):* Implemented
     18-thread $S_n$-canonical Hamming-weight level census `level_census.cpp` (with exhaustive
     $S_n$-orbit distinctness verification for $n = 4, 5, 6, 7$), recorded the Level-3 storage
     barrier ($>10^{17}$ canonical states) in `attempts/2026-12-06-q7-hamming-layer-explosion.md`,
     and implemented unbiased Warnsdorff Sequential Importance Sampling `sis_q7.c` with
     `xoshiro256**` $2^{128}$-jumped thread streams.
- **Results:**
  - *Novelty updates:* `R6` lowered from `NO_PRIOR_RESULT_FOUND` to `KNOWN` (published in Haanpää and
    Östergård 2014, Table 4 and p. 992); `R1`, `R2`, `R4` updated to `PARTIALLY_KNOWN` (their $n = 6$
    values and R1 parts 1–2 are in Haanpää and Östergård 2014; all $n \ge 7$ results remain new).
  - *Proved and formalized in Lean 4.36.0 (`Research.Projects.HypercubeGrayCodes`, `Findings: none`,
    `leanchecker` and `scripts/verify` passing; statement correspondences drafted in
    `verification.md` and awaiting researcher review):* R1 part 4 (`card_R_dvd_clog`,
    `card_stabilizer_dvd_sharp`, `two_pow_mul_factorial_dvd_sharp`, `forty_eight_dvd_a_four`,
    `sixteen_mul_factorial_eight_dvd_a_eight`), general non-vacuity `a_pos` (`0 < a(n)` for all
    `n >= 1`), R7 part 1 and part 2 zero-count law (`no_fixed_vertex_of_involution_mem_stabilizer`,
    `stabilizer_acts_freely`, `parityV_eq_zero_of_mem_R`), R9 part 1 and part 3
    (`a_seven_div_factorial_eight_mod_sixteen`, `card_B_seven_dvd_a_seven_iff`,
    `consistent_cuts_card_mod_two`), and conditional orbit-sum proofs of R3 and R5
    (`a_seven_eq_orbit_sum`, `four_mul_factorial_eight_dvd_a_seven`,
    `eight_mul_factorial_eight_dvd_a_seven`). Written proofs of all of R7 and R9 in `proof.md`.
  - *Computational (R8):* $O_{16}(8) = O_{16}^{D_8}(8) = 22{,}122{,}320$ (triple-verified);
    $O_8^{C_8}(8) = 88{,}261{,}561{,}764{,}984$ (CRT-verified); $O_{32}(9) = O_{32}^{D_{16}}(9) = 36{,}777{,}920$
    (triple-verified); $O_{16}^{C_{16}}(9) = 4{,}114{,}368{,}379{,}228{,}704$ (CRT-verified).
  - *Computational & statistical (R10):* $\mathrm{rank}_{\mathbb{F}_2}(H_s) = \mathrm{rank}_{\mathbb{F}_2}(B_s) = 2^{s-1}$
    and $\mathrm{rank}_{\mathbb{Q}}(B_s) = \binom{2s-2}{s-1}$ ($1 \le s \le 5$); exact $Q_7$ Level-2
    census = `83,267` $S_7$-canonical structures (multiplicity `549,262,770`); calibrated SIS estimate
    $a(7) \approx (1.652 \pm 0.026) \times 10^{53}$ ($\log_{10} a(7) \approx 53.218 \pm 0.007$,
    calibrated within $+0.08\sigma$ of exact $a(6)$).
- **Problems and failed approaches:**
  - Direct Hamming-weight DP on $Q_7$ hits a combinatorially proved Level-3 memory obstruction
    ($\approx 1.53 \times 10^{19}$ Burnside upper bound; recorded in
    `attempts/2026-12-06-q7-hamming-layer-explosion.md`).
  - An initial `splitmix64` thread-seeding stride (`base_seed + (t+1)*GAMMA`) in `sis_q7.c` collided
    with `splitmix64`'s internal Weyl increment `GAMMA`, overlapping thread streams and causing an
    apparent $5\sigma$ discrepancy on $Q_4$ (`1334.7` vs `1344`); exact tree-expectation verification
    on $Q_4$ confirmed $\mathbb{E}[W] = 1344.0$ and replacing the RNG with $2^{128}$-jumped
    `xoshiro256**` eliminated the overlap ($< 0.9\sigma$ across $Q_3..Q_6$).
  - TeX (`latexmk`/`pdflatex`) is not installed locally, so `main.pdf` was initially not rebuilt; subsequently rebuilt cleanly via `/opt/homebrew/bin/tectonic` (commenting out `\pdfoutput=1` in a temporary build copy while retaining `\pdfoutput=1` in `papers/hypercube-gray-codes/main.tex` for arXiv).
- **Follow-up extension (same date, 2026-12-06):**
  - Extended `Research/Projects/HypercubeGrayCodes.lean` with `rotation_ne_succ` (R7 part 2 non-loop property), `card_normalizer_zpowers_eq` (R7 part 4 normalizer order formula `|N_G(<h>)| = 2^(r-1) |C_G(h)|`), `negFixedCoords`, `affine_mul_self_eq_one_iff`, `affine_involution_free_iff`, `parityV_eq_card_negFixedCoords`, `even_negFixedCoords_of_mem_R`, `card_negFixedCoords_eq_one_of_not_mem_R`, `involution_mem_stabilizer_negFixed_even_or_one`, `not_mem_stabilizer_of_odd_negFixed_ge_three`, `antipodal_not_mem_stabilizer_of_odd` (R9 part 2 active/inactive involution classification), and `respectsCut`, `gluing_cut_bilinear_mod_two` (R9 part 4 bilinear `ZMod 2` Cut-and-Count gluing factorization).
  - Corrected two wording slips in `results.md` under R9(2) to match `proof.md` and `inv_n4.txt` / `burnside.py` (`m(D) >= 2` is the even number of coordinate-(n-1) edges of `D`, not half the number; and `F_refl((1+)^(n-1)(1-)) = A284673(n-1) = A091299(n-1)/2 = 960 * h_{0->1->3}(Q_6)` for `n = 7`, while the directed `P`-job count is `W_P = 2 F_refl = 1920 * h_{0->1->3}(Q_6) = A091299(6)`).
  - Refined `q7_involution_profile.py` to distinguish the 7 bipartite pure-independent-layer quotients (`0` intra-layer edges) from the 3 non-bipartite `P` quotients (`16, 24, 28` intra-layer edges), and wrote/ran 18-thread `sis_q7_inv.c` (`1,000,000` trials/job on `Q_7`, calibrated within `1.2σ` across all 15 active `Q_5`/`Q_6` involution jobs and `-0.46σ` on the `Q_6` Burnside sum), obtaining `A091299(6) ≈ (2.409 ± 0.022) × 10^25` (`A284673(6) ≈ (1.204 ± 0.011) × 10^25`) and `O_2(7) ≈ (4.390 ± 0.019) × 10^24`.
  - Drafted local OEIS notes in `oeis-notes.md`, added Corollary R11 (`32 · 8! = 1,290,240 ∣ a(8)` and `32 · 9! = 11,612,160 ∣ a(9)` from R8's top-tier orbit counts `O_16(8) = 22,122,320` and `O_32(9) = 36,777,920`, together with `a_eight_eq_orbit_sum`, `thirty_two_mul_factorial_eight_dvd_a_eight`, `a_eight_div_sixteen_mul_factorial_eight_mod_four`, `a_nine_eq_orbit_sum`, `thirty_two_mul_factorial_nine_dvd_a_nine`, `a_nine_div_sixteen_mul_factorial_nine_mod_four`, `sixteen_mul_factorial_nine_dvd_a_nine`, and `refl_fixed_edges_card_eq_two` in `Research/Projects/HypercubeGrayCodes.lean`), verified bibliographic entries for Bodlaender–Cygan–Kratsch–Nederlof (*Inform. and Comput.* **243** (2015), 86–111) and Cygan et al. (*ACM Trans. Algorithms* **18** (2022), Art. 17), and expanded `papers/hypercube-gray-codes/main.tex` into a full 26-page self-contained research article covering R1–R11, compiled cleanly to `papers/pdf/hypercube-gray-codes.pdf` via `tectonic`.
  - Added Theorem R12, Computation R13, and Corollary R14 (same date, 2026-12-06):
    - *Theorem R12 (`proof.md#proof-of-r12`, `Research/Projects/HypercubeGrayCodes.lean`):* proved and
      machine-checked in Lean 4 the exact path-cycle and prefix-divisibility identities for `OEIS A091299`,
      `A284673`, and `A006070` (`dirPaths_eq_two_pow_mul_from_zero`, `dirPaths_eq_two_mul_undirPaths`,
      `dirPaths_eq_nonCycleDirPaths_add`, `mul_pred_dvd_dirPathsFromZero`, `two_pow_mul_pred_dvd_dirPaths`),
      the constructive zero-facet bijection `|Fix_(H(Q_(n+1)))((1+)^n(1-))| = A284673(n)` for all `n >= 2`
      (`card_fixed_reflZero_eq_undirPaths`, `two_mul_card_fixed_reflZero_eq_dirPaths`), and the dihedral
      reflection dichotomy and universal non-self-duality across all non-power-of-2 dimensions
      `2^(r-1) < n < 2^r` (`same_negFixedCoord_imp_posFixed_of_mul`, `disjoint_orbit_of_ne_fixed_dihedral`,
      `orbit_card_eq_of_conj_dihedral`, `non_self_dual_maximal_dihedral`).
    - *Computation R13 & Corollary R14 (`experiments/2026-12-06-general-quotients/`, `experiments/2026-12-06-q6-paths/`):*
      computed and dual-verified the exact number of maximal-symmetry (`|Stab| = 32`, `D_16`) Hamiltonian
      cycle orbits on the 10-cube `Q_10` (`1,024` vertices), `O_32(10) = 186,477,274,069,155,456 = 128 * 1,456,853,703,665,277`,
      via 18-thread exact 128-bit `dih_fast_mt.c` (`Jobs 0, 2`) cross-checked modulo `2^32` against an
      independent 16-lane SIMD solver `dih_v16_crt.c` on the dual reflection partner jobs (`Jobs 1, 3`),
      proving `64 * 10! = 232,243,200 | a(10)` (`128 | A091302(10)`) and formalizing `thirty_two_mul_factorial_ten_dvd_a_ten`,
      `a_ten_eq_orbit_sum`, `sixty_four_mul_factorial_ten_dvd_a_ten_iff`, `sixty_four_mul_factorial_ten_dvd_a_ten`,
      and `a_ten_div_thirty_two_mul_factorial_ten_mod_four` in Lean 4; implemented `q6_paths.cpp` to verify
      exact middle-cut path gluing on `Q_2..Q_5`, compute the exact `S_6`- and `S_7`-canonical Level-2
      path-structure censuses (`4,102` and `6,145` states on `Q_6`; `94,970` and `154,994` states on `Q_7`),
      and document the `Q_6` Level-3 cluster barrier (`attempts/2026-12-06-q6-paths-level3-barrier.md`, while
      correcting a stale `13,135,252` figure in `main.tex` to Haanpää–Östergård's `424,087,628`, Table 1, p. 985).
- **Statement changes:** R1 part 4 no longer depends on quoting Lemma 3.2 of Gregor, Merino and Mütze
  as an unproved assumption and is now formalized in Lean (`Research.Projects.HypercubeGrayCodes`,
  statement unchanged, with `thirty_two_mul_factorial_ten_dvd_a_ten` added as an `n = 10` instance).
  Novelty classifications of R1, R2, R4, R6 updated as above. Added R7, R8, R9, R10, R11, R12, R13, R14
  (with R9(2) wording in `results.md` aligned to `proof.md` and R9(4) citation corrected to *Inform. and
  Comput.* **243** (2015), 86–111).
- **AI involvement:** [`ai-contributions.md#ai-7`](ai-contributions.md#ai-7).
- **Next steps:** Researcher review of `proof.md` and `verification.md` (to authorize `statement_review`
  and promotion of R1 to `FORMALLY_VERIFIED`); exact evaluation of the 10 active $Q_7$ involution
  quotients modulo $2^8..2^{11}$ (starting with bidirectional layer DP on the 6 width-20 bipartite
  quotients) to decide $v_2(a(7)) = 10$ vs $\ge 11$; investigation of the empirical top-tier orbit
  evenness law `Even O_max(n)` (`5 <= n <= 10`); optional manual submission of `oeis-notes.md`.

## 2026-12-07 — Symmetric Hamiltonian paths (R15–R17) and unconditional dihedral non-self-duality

- **Goal:** After identifying the $> 2 \times 10^9$ Level-3 state barrier for exact enumeration of
  $\mathrm{A091299}(6)$ (~50+ core-years), obtain an unconditional all-dimension symmetry theory for
  hypercube Hamiltonian paths, compute exact symmetric path orbit counts $P_2(1..6)$ on simple
  32-vertex quotients to unlock stronger arithmetic divisibility on $Q_6$ without enumerating
  $\mathrm{A091299}(6)$, eliminate the remaining `horb_max` premise in Lean 4 for `R12(4)`, and fix
  a stale $Q_7$ sub-split typo spotted in `oeis-notes.md`.
- **Work done:**
  1. *Theorem R15 & Corollary R17 (`proof.md`, `Research/Projects/HypercubeGrayCodes.lean`):* Proved
     and formalized in Lean 4 that every undirected Hamiltonian path $P$ of $Q_n$ ($n \ge 1$) has
     $|\operatorname{Stab}_{B_n}(P)| \mid 2$, with any non-identity element a free reversing reflection
     of signed cycle type $(1^+)^f (1^-)^1 (2^+)^c$ (`#(negFixedCoords) = 1`), giving exact formulas
     $\mathrm{A284673}(n) = 2^{n-1} n! (P_2(n) + 2 P_1(n))$,
     $\mathrm{A091299}(n) = 2^n n! (P_2(n) + 2 P_1(n))$,
     $\mathrm{A003043}(n) = n! (P_2(n) + 2 P_1(n))$, $\mathrm{A342631}(n) = P_2(n) + 2 P_1(n)$,
     unconditional divisibilities ($2^{n-1} n! \mid \mathrm{A284673}(n)$,
     $2^n n! \mid \mathrm{A091299}(n)$, $2^n n! \mid \mathrm{A006070}(n)$ for $n \ge 3$), the parity
     criterion $2^n n! \mid \mathrm{A284673}(n) \iff \operatorname{Even} P_2(n)$, the path-level
     bijection $|\operatorname{Fix}_{\mathcal{P}(Q_{n+1})}(\mathrm{reflZero}\;n)| = \mathrm{A091299}(n)$,
     and all divisibilities of Corollary R17 conditionally on `pathOrbitsWithStabCard 6 2 = 28739648360`.
  2. *Unconditional `R12(4)` in Lean 4:* Formalized `orderOf_perm_eq_half_of_maximal_affine`,
     `card_orbit_zpowers_eq_half_of_odd_sum`, `negFixed_in_max_orbit_of_dihedral_even`, and
     `non_self_dual_maximal_dihedral_unconditional`, eliminating the `horb_max` premise completely.
  3. *Computation R16 (`experiments/2026-12-07-symmetric-paths/`):* Built `prep_paths.py`,
     `path_ie_mt.c` (8-lane `v8` meet-in-the-middle IE mod $2^{64}$ & $2^{61}-1$), `path_ie_v16.c`
     (16-lane `v16` full-length IE mod $2^{32}$, $268435399$, $268435367$), and `combine_paths.py`.
     All active classes for $1 \le n \le 6$ agree across both independent CRT reconstructions and with
     `A091299(0..5)` on every $c = 0$ job; all three $Q_6$ counts also match the corresponding
     $Q_7$ Klein-group `P`-rows in `experiments/2026-12-05-order-four/result4_n7.txt`.
  4. *OEIS & negative check on $O_{\max}(n)$ evenness:* Verified `OEIS-A003043` and `OEIS-A342631`,
     corrected `oeis-notes.md` lines 76–78 (`O_16(7) = 1326` all $D_8$, `O_8(7) = 4166525` split as
     `326191 C_8 + 3840334 D_4`, `O_4(7) = 5524199587634`), and investigated whether $2 \mid O_{\max}(n)$
     ($n \ge 5$) could be proved directly via quotient automorphisms on $Q_6\;(2^-)(4^-)$.
- **Results:**
  - *Computation R16:* $P_2(1..6) = 1, 1, 3, 24, 11{,}854, 28{,}739{,}648{,}360$;
    $P_1(1..5) = 0, 0, 0, 107, 24{,}408{,}091$; $P(1..5) = 1, 1, 3, 131, 24{,}419{,}945$.
  - *Corollary R17 (from even $P_2(6) = 8 \cdot 3{,}592{,}456{,}045$):*
    $46{,}080 = 2^6 \cdot 6! \mid \mathrm{A284673}(6)$ ($48\times$ sharper than our prior $960$ bound),
    $92{,}160 = 2^7 \cdot 6! \mid \mathrm{A091299}(6)$ and $\mathrm{A006070}(6)$,
    $2 \mid \mathrm{A342631}(6)$ ($1{,}440 \mid \mathrm{A003043}(6)$),
    $2^{10} \mid |\operatorname{Fix}_{\mathcal{H}(Q_7)}((1^+)^6(1^-))|$ (reducing Job 1 of $O_2(7)$
    modulo $2^{11}$ to the single bit $P_1(6) \bmod 2$).
- **Problems and failed approaches:**
  - *`path_ie_v16.c` low-lane initialization bug:* Initial runs for $n \ge 3$ disagreed because `MASK_LO[v]`
    equals `0xFFFFFFFF` (`-1` mod $2^{32}$) rather than `+1`; changing `lo_v` initialization to
    `one & MASK_LO[v]` fixed the solver, after which all $1 \le n \le 6$ jobs agreed across all five
    moduli and three algorithms.
  - *Negative check on $2 \mid O_{\max}(n)$:* On $Q_6\;(2^-)(4^-)$, the $14$ $B_6$-orbits split into
    distinct invariant profiles with pairwise profile multiplicity $1$, so no extra automorphism of the
    marked central half-quotient pairs them in general; universal evenness of $O_{\max}(n)$ ($n \ge 5$)
    remains open and is kept labeled as a conjecture.
- **Statement changes:** `R12(4)` strengthened in Lean 4 by eliminating its `horb_max` premise
  (`non_self_dual_maximal_dihedral_unconditional`). Added `R15`, `R16`, `R17`. Fixed stale $Q_7$
  sub-split typo in `oeis-notes.md` lines 76–78.
- **AI involvement:** [`ai-contributions.md#ai-8`](ai-contributions.md#ai-8).
- **Next steps:** Researcher review of `proof.md` and `verification.md`; exact evaluation of the 10
  active $Q_7$ involution quotients modulo $2^8..2^{11}$ (noting Job 1 now only needs $P_1(6) \bmod 2$);
  determining whether $2 \mid O_{\max}(n)$ holds for all $n \ge 5$; optional manual submission of
  `oeis-notes.md`.

## 2026-12-07 — Response to adversarial Lean statement-correspondence review

- **Goal:** Close every missing Lean declaration and definition/statement gap identified in the
  researcher-supplied adversarial statement-correspondence review: (1) explicit structural R1 theorems
  (dihedral embedding, cyclic rotation subgroup of index at most 2); (2) unconditional R7(4)
  normalizer formula in $B_n$ (`card_normalizer_zpowers_B_eq`); (3) minimal modular/parity conditional
  theorems for $Q_7$, $Q_8$, $Q_9$, $Q_{10}$, and $Q_6$ paths; (4) stricter separation between
  unconditional and conditional formalizations across `results.md`, `verification.md`, and `metadata.yaml`;
  and (5) a 100% self-contained review dossier (`statement_review_dossier.md`).
- **Work done:** Added `toDihedral`, `toDihedral_injective`, `stabilizer_embeds_dihedral`, `isCyclic_R`,
  `index_R_le_two`, `index_R_dvd_two`, `orbLen`/`isConj_pow_of_odd_B`/`card_normalizer_zpowers_B_eq`,
  and the minimal modular/parity refinements (`*_of_mod`, `*_of_even`, `*_iff`) to
  `Research/Projects/HypercubeGrayCodes.lean`. Tightened the `mod 4` residue refinements on $Q_8$–$Q_{10}$
  to require `4 ∣ O_top` (while the `dvd` biconditionals require only `Even O_top`). Updated
  `verification.md`, `results.md`, `metadata.yaml`, `papers/hypercube-gray-codes/main.tex`, and
  rebuilt `papers/pdf/hypercube-gray-codes.pdf`.
- **Verification:** `lake build Research` (`0` warnings/errors), `scripts/audit` (`Findings: none`),
  `lake env leanchecker Research.Projects.HypercubeGrayCodes`, `tectonic`, and `scripts/verify` pass cleanly.
- **AI involvement:** [`ai-contributions.md#ai-9`](ai-contributions.md#ai-9).

## 2026-12-07 — Closure of second adversarial review items (6A–6E) and mutation test

- **Goal:** Resolve the five documentation and verification-audit questions (`6A`–`6E`) from the
  second adversarial review without altering any verified theorem statements or verification scripts.
- **Work done:**
  - *6A (OEIS A066037 at `n = 1`):* Corrected `verification.md` and `statement_review_dossier.md` to
    note that `a 1 = 1` agrees with OEIS A066037 (offset `1`: `1, 1, 6, 1344, ...`) and differs only
    from strict simple-graph cycle counting (`≥ 3` vertices).
  - *6B (Disposable mutation test in `/tmp/hg_mutation_test`):* Temporarily wrapped the bodies of
    `a`, `R`, `dirPaths`, and `orbitsWithStabCard` in `let _mut : ℕ := 42; ...` in an APFS clone and
    ran `scripts/audit --json`. Confirmed empirically that `defText` changed and all four referencing
    theorems (`factorial_eight_dvd_a_seven`, `card_R_dvd_clog`, `dirPaths_eq_orbit_sum`,
    `four_mul_factorial_eight_dvd_a_seven`) changed their `definitions` SHA-256 fingerprints, while
    documenting why standalone `def` rows hash only repo constants appearing in `ci.type`.
  - *6C (110-row reconciliation):* Fixed the truncated 63-hex `definitions` hash on line 206 of
    `verification.md` and added `orbitsWithStabCard` under `R3` in `metadata.yaml` so both
    `verification.md` and `metadata.yaml` track the exact same 110 unique declarations.
  - *6D & 6E (Terminology & heuristic separation):* Replaced `"Exact divisibility"` with
    `"Improved divisibility"` in `R11`, `R14`, and `R17` across `metadata.yaml`, `results.md`,
    `proof.md`, `oeis-notes.md`, `HypercubeGrayCodes.lean` comments, and `papers/hypercube-gray-codes/main.tex`
    (rebuilding `papers/pdf/hypercube-gray-codes.pdf`), and explicitly separated exact computations
    (`R10` parts 1–4) from heuristic Monte Carlo SIS estimates (`R10` part 5) that establish no
    parity or modular residue.
- **AI involvement:** [`ai-contributions.md#ai-10`](ai-contributions.md#ai-10).

## 2026-12-07 — Researcher statement-correspondence review and promotion of `R1` to `FORMALLY_VERIFIED`

- **Goal:** Record Gergely Várhelyi-Tóth's personal statement-correspondence review of the `R1`–`R17`
  dossier at commit `1a1b2205e7b6c2f188dece4160006bd605e07669`, promote `R1` to `FORMALLY_VERIFIED`,
  preserve the conditional, partial, computational, and heuristic classifications of `R2`–`R17`, and
  prepare the archival release artifacts (`verification-report.json` and `CHANGELOG.md`).
- **Work done:**
  - Recorded `statement_review` (`reviewer: "Gergely Várhelyi-Tóth"`, `date: 2026-12-07`) together
    with full audited 64-hex `statement_fingerprint` and `definitions_fingerprint` values for all `111`
    declaration entries (`110` unique declarations) in `metadata.yaml`.
  - Promoted `R1` to `status: FORMALLY_VERIFIED` (`formalization.state: VERIFIED`) within the
    formalized action of `B n`, noting that the classical identification `B n = Aut(Q_n)` remains
    external to Lean.
  - Preserved `status: EXPLORATORY` and `formalization.state: IN_PROGRESS` on the conditional results
    (`R3`, `R5`, `R11`, `R14`, `R17`) and partially formalized results (`R7`, `R9`, `R12`, `R15`), and
    `formalization.state: NOT_STARTED` on `R2`, `R4`, `R6`, `R8`, `R10` (exact parts 1–4 and heuristic
    Monte Carlo SIS estimates part 5), `R13`, and `R16`.
  - Updated `verification.md`, `results.md`, and `CHANGELOG.md` without modifying any Lean definitions
    or theorem statements.
- **Verification:** `scripts/verify --report verification-report.json` passed after committing
  (`errors: 0, warnings: 0, skipped: none`), with zero diff on `Research/` relative to `1a1b220`.
- **AI involvement:** [`ai-contributions.md#ai-11`](ai-contributions.md#ai-11).

## 2026-12-07 — Merge of the local branch `hypercube-roadmap` with `main` (notes for agents)

This entry explains what happened, for any agent (in particular the Gemini/Antigravity session on
the researcher's computer) that continues from the local branch `hypercube-roadmap`.

- **What happened.** `hypercube-roadmap` (9 commits, 2026-12-06 14:28 to 2026-12-07 12:38 CET,
  AI-7 to AI-11) branched from commit `2f2e9c4`, a merge into the then-open branch of PR #15. The
  local clone had not fetched since 2026-12-03, so the branch did not contain the 7 later commits
  of PR #15, which was merged into `main` on 2026-12-06 (merge commit `65c0bb7`). Revision 9 of the
  manuscript built from `65c0bb7` (R1–R6 only) is the version prepared for Zenodo.
- **What `main` had gained in PR #15 after `2f2e9c4`.**
  - `eab7248`: attribution of R1 parts 1–2, Lemma Q0 and R6 to Haanpää–Östergård (2014), after
    a full-text reading (the branch had done the same audit independently).
  - `de78d72`: at the researcher's request, removal from the manuscript's AI declaration of the
    clause that the symmetry approach was among the system's suggestions ("remove the suggestion
    as it is well written on my side as well"). The branch had reintroduced this clause.
  - `402f6bc`, `18d3bc5`, `d672f19`: responses to reviews of revisions 5–7. Above all, the proof
    of R5 (8 · 8! ∣ a(7)) was reduced to three parities (T, #O8(D4), #O16; the reviewer's
    reduction), with a parity certificate (Σ q_j r_j = 154, `certificate.py`, Table 3 of rev 9),
    an ordered-pair derivation of the Klein-group term (k_c, k_V), and stricter checks.
  - `906dc68`: the researcher's review of 2026-12-06 of the proofs of R1–R6 and of the Lean
    statements of R1 parts 1–3; R3 and R5 became `PROOF_CANDIDATE`.
  - `0da0076`: an independent pair count of the orbits with stabilizer of order 8 and 16
    (`experiments/2026-12-06-dihedral-check/`), so each input of R5 rests on two programs.
- **How the conflicts were resolved** (merge commit on `claude/project-thread-72c1bu`):
  - The branch's Gemini records AI-6 to AI-10 were renumbered AI-7 to AI-11 (separate commit
    `47faf89`), since `main` already had an AI-6 (Claude, review of revision 6). All links in
    the project and in `papers/hypercube-gray-codes/README.md` were updated.
  - Lean code, experiments, attempts, `oeis-notes.md` and `proof.md` R7–R17: taken from the branch
    unchanged. `main` changed no Lean file after `2f2e9c4`, so the statement and definitions
    fingerprints recorded on the branch on 2026-12-07 stand.
  - `metadata.yaml`: the branch's version (including its reformatting and the 2026-12-07
    statement reviews) with `main`'s evidence restored: R3 and R5 are `PROOF_CANDIDATE` (the
    researcher checked their proofs on 2026-12-06; their statements did not change), with
    `formalization.state: IN_PROGRESS`; Haanpää–Östergård added to the literature search of R3
    and R5; AI-6 added to R5; the open question on statement review removed (done); the known
    limitation on proofs now says that R1–R6 were checked and R7–R17 not yet.
  - `results.md`, `verification.md`, `background.md`, `references.bib`: the branch's text, with
    `main`'s additional attributions and the record of the 2026-12-06 review kept (in
    `verification.md` as a superseded earlier review).
  - Manuscript: the branch's expanded draft, into which `main`'s changes were ported: the
    ordered-pair derivation of the Klein term and `eq:T`; Remark 4.1 (three parities and the
    certificate, replacing the branch's "modular sufficiency" remark); Appendix A (parity
    certificate); the dihedral pair-count program and the Haanpää–Östergård citations (Lemmas 2
    and 3) in Section 6; the AI-declaration clause removed again; the verification statement and
    abstract updated to the researcher's review of 2026-12-07. The PDF was rebuilt with
    `make publish` (pdfLaTeX, TeX Live 2023 as on Ubuntu 24.04): the Papers workflow requires the
    committed PDF to be byte-identical to that build, so a PDF built with `tectonic` fails CI.
- **For further work on the local branch.** Fetch and start from `main` once this merge is
  merged (or from `claude/project-thread-72c1bu` until then), not from `hypercube-roadmap`. Run
  the gate with the repository's virtual environment (`.venv/bin/python scripts/verify`): the
  system `python3` on the researcher's computer has no PyYAML. Rebuild the paper PDF only with
  `make publish`. Do not reintroduce the AI-declaration clause on the symmetry approach.
- **Still open.** The researcher's check of the written proofs of R7–R17 (announced). Novelty
  assessment by a specialist. The DOI of the Zenodo deposit of revision 9, to be recorded when
  available.
- **AI involvement:** [`ai-contributions.md#ai-12`](ai-contributions.md#ai-12).

## 2026-12-07 — Corrections after the automated review of PR #16

- **Rank bound in R9 part 4 (proof corrected, statement unchanged).** The proof derived
  rank_(F_2)(H_s) ≤ 2^(s−1) from a claimed bound rank_(F_2)(A_s) ≤ 2^(s−1) for the cut-indicator
  matrix A_s(M, U) = I(M respects U), attributed to Bodlaender–Cygan–Kratsch–Nederlof (2015). That
  bound is false: rank_(F_2)(A_2) = 3 (pointed out by an automated reviewer, Codex, on PR #16;
  checked here by computing rank_(F_2)(A_s) = 1, 3, 10, 35 and rank_(F_2)(H_s) = 1, 2, 4, 8 for
  s = 1, …, 4). The bound for H_s itself is true: H_s is the matchings connectivity matrix of
  Cygan, Kratsch and Nederlof, whose rank over F_2 is exactly 2^(s−1) (J. ACM 65 (2018), no. 3;
  Corollary 3.5 of arXiv:1211.1506). `proof.md`, `results.md`, `metadata.yaml`, `verification.md`,
  the manuscript (Theorem 5.1(3), its proof, Section 8) and both `references.bib` now cite that
  result and no longer use the false step. The statement of R9 is unchanged.
- **Reproduction recipe of R8/R13.** `experiments/2026-12-06-general-quotients/README.md` called
  `prep_gen.py dih_half`, a mode that does not exist; corrected to `dih` (checked: `prep_gen.py dih
  8 8` gives the 21 jobs of `dih_n8_r8_mod64.txt`, first job identical).
- **Thread count in four programs** (`dih_ie.c`, `count_cyc_mt.c`, `dih_fast_mt.c`,
  `dih_v16_crt.c`): the worker count is now capped at 64, the size of the thread arrays; more
  than 64 threads overflowed them. Results are unaffected for at most 64 threads (all recorded
  runs; the researcher's computer has 18 cores). Checked: an AddressSanitizer build of `dih_ie.c`
  run with 65 threads on the first n = 8 job gives the recorded 2024832 without error.
- **AI involvement:** [`ai-contributions.md#ai-12`](ai-contributions.md#ai-12).

## 2026-12-07 — The researcher's check of the written proofs of R7–R17

- **The check.** The researcher checked the written proofs of R7, R9, R11, R12, R14, R15 and R17
  in `proof.md` against `results.md` (R8, R10, R13 and R16 are computations and have no written
  proof to check) and reported the outcome per result in the project thread:
  - R14: checked, complete. Status raised to `PROOF_CANDIDATE` (formalization stays
    `IN_PROGRESS`; the result rests on Computation R13).
  - R11: gap, an arithmetic error in the proof: O_16^(C_16)(9) was factored as
    512 · 8,035,875,740,681, which equals 4,114,368,379,228,672, not 4,114,368,379,228,704; the
    correct factorization is 32 · 128,574,011,850,897 (checked here). Only the parity is used,
    so the statement is unchanged. Also noted: the splitting of O_8(8) and O_16(9) into cyclic
    and dihedral parts was used without comment.
  - R17: gap: item 3 (128 · 6! divides A006070(6)) does not follow from R15(3)–(4), which give
    only 64 · 6!; the missing step is A006070(6) = A091299(6) − 2^7 a(6) (R12(1)) with 6! | a(6).
    Also a stale remark that the statement correspondence awaited review.
  - R15: gaps: the Burnside formula of part 4 was stated for n ≥ 1 but uses A342631(0), which is
    not defined; the walk count W_P(g) was not defined, the converse (lifting) direction of
    Fix_P(g) = W_P(g) and the derivation of the factor 2 were missing, and |C(g_c)| = 2^n f! c!
    and the c = 0 term were not derived. Minor slips: composition order, the symbol P_2^raw.
  - R12: gaps in part 3: the statement described the map [x]_z ↦ [(hs)(x)]_z as exchanging
    (Ã_s, Ã_(hs)), which is false for r ≥ 2 (the two-step map in the proof was correct); the
    argument for |[hs]| = |[s]| in C(h) proved only |[hs]| = |[sh]|. Parts 1, 2, 4 sound.
  - R7: gaps: part 3 in `results.md` omitted the condition that h rotates C by ±2M positions
    (false without it for r ≥ 3; the review's example is Q_5 with h = (4−)(1−)); part 5 summed
    the walk count over the whole coset β_(−1) C(h), which contains non-involutions, and did not
    cover r ≥ n − 1 (M < 2). Minor: a disjointness check and the edge-walk convention in Q̃.
    Parts 1, 2, 4 sound.
  - R9: part 4 (the Cygan–Kratsch–Nederlof step corrected earlier today) checked, including the
    citation. Gap in part 3: "parallel edge bundles of even multiplicity cancel" is false unless
    the edges have equal holonomy, and the cancellation was not proved; the hypothesis M ≥ 3 was
    missing from the statement. Minor: Lemma Q0 cited for an elementary equivalence.
- **Corrections made the same day** (in `results.md`, `proof.md` and the manuscript), following
  the fixes the researcher outlined:
  - Statements changed: R7(3) now requires h to rotate C by ±2M positions; R7(5) defines its
    terms as cycle counts, sums only over involutions s with ⟨h, s⟩ free, and so holds for all
    r ≥ 2 (equal to the quotient walk counts for r ≤ n − 2); R9(3) states cancellation for pairs
    of parallel edges of equal holonomy and assumes M ≥ 3; R12(3) describes the correct two-step
    map; the Burnside formula of R15(4) in the form with A342631(n − 1) is stated for n ≥ 2. The
    manuscript already had the rotation condition (`lem:dih`), the involution restriction
    (`prop:wreath`) and the equal-holonomy cancellation (`thm:cutcount`); its form of the Burnside
    formula (sum from c = 0) holds for n ≥ 1. In the manuscript, `prop:wreath`(2) now defines
    its terms as cycle counts, and the proofs of `thm:dichotomy`(2), `thm:paths-orbit`(4) and
    `cor:q6-paths` were completed.
  - Proofs completed: the missing steps listed above for R7, R9, R12, R15 and R17, and the R11
    factorization (also wrong in the manuscript's proof of `thm:main`).
  - Checked that the computations are unaffected: the dihedral job generator `prep_gen.py`
    enumerates only involutions s with ⟨h⟩ free and a single `(1−)` cycle in s and hs, and
    `cc_mod2.cpp` (R10) reduces parallel multiplicities modulo 2 separately for each holonomy.
  - No Lean statement changed: the formalized parts of these results are among those the review
    found sound.
- **Statuses.** R14 is `PROOF_CANDIDATE`. R7, R9, R11, R12, R15 and R17 stay `EXPLORATORY` until
  the researcher re-checks the corrected proofs (`METHODOLOGY.md`, section 3).
- **AI involvement:** [`ai-contributions.md#ai-13`](ai-contributions.md#ai-13).

## 2026-12-07 — The researcher's re-check of the corrected proofs

- **The re-check.** The researcher re-checked the corrected proofs of R7, R9, R11, R12, R15 and
  R17 (in `proof.md`, `results.md` and the manuscript) and reported each as checked:
  - R11: the factorization 32 · 128,574,011,850,897 and the justification of the cyclic/dihedral
    splittings.
  - R17: item 3 via R12(1) and 6! | a(6); the updated remark.
  - R9: the direct fixed-vertex argument in part 2; part 3 with M ≥ 3 and the proof of
    equal-holonomy cancellation.
  - R12: the two-step dual walk map and the centralizer argument for |[hs]| = |[s]|.
  - R15: the n ≥ 2 form of the Burnside formula; the quotient simplicity, both directions of
    Fix_P(g) = W_P(g) (valid for all n ≥ 1), the factor 2, |C(g_c)| and the c = 0 term; part 5.
  - R7: part 3 with the ±2M condition, the disjointness check and the edge-walk convention;
    part 5 with terms defined as cycle counts, checked by the researcher in all regimes:
    r ≤ n − 2 (the quotient formulas apply), r = n − 1 (M = 1; the two cycle-count definitions,
    in `results.md` and in the manuscript, agree; Q_3 at r = 2 gives Σ_(D_4)(3) = 1 = O_8^(D_4)(3)),
    and r ≥ n (no element of order 2^r exists in B_n for n ≥ 3, so all terms vanish).
- **Editorial point raised and fixed.** `results.md` R7(5) used β_(−1) without defining it; it now
  states β_(−1) h β_(−1)^(−1) = h^(−1) (such β_(−1) exists by R7(4)).
- **Statuses.** R7, R9, R11, R12, R15 and R17 are now `PROOF_CANDIDATE` (formalization stays
  `IN_PROGRESS`). With R3, R5 and R14, every theorem and corollary of the project except R1
  (`FORMALLY_VERIFIED`) is now `PROOF_CANDIDATE`; the computations R2, R4, R6, R8, R10, R13 and
  R16 remain `EXPLORATORY`. No review by anyone other than the author.
- **AI involvement:** [`ai-contributions.md#ai-13`](ai-contributions.md#ai-13).

## 2026-12-07 — Revision 10 manuscript trim and bibliography additions

- **Review fixes applied (`rev10-trim` branch from `origin/main` `9bb6fa8`).** Following the
  pre-upload review of the draft:
  - Added verified BibTeX entries for Jonathan Kliem (*Counting Gray codes for an improved upper
    bound of the Grünbaum–Hadwiger–Ramos problem*, `arXiv:2110.07286`, hyperoctahedral action
    $(\Z/2)^k \rtimes S_k$ for Gray-code parities) and Michel Deza & Roman Shklyar (*Enumeration
    of Hamiltonian Cycles in 6-cube*, `arXiv:1003.4391`, earlier $Q_6$ enumeration corrected by
    Haanpää–Östergård 2014) to both `references.bib` files and cited them in Sections 1 and 8.
  - Trimmed the abstract, dropped SIS estimates / Level-2 census / SNF spectrum from it, and
    explicitly qualified the Lean-checked $n = 7\text{--}10$ and $Q_6$-path divisibilities as
    conditional on the computed counts.
  - Moved the immediate $|\mathrm{Stab}_{B_n}(P)| \mid 2$ and free-action divisibilities into
    `Remark 3.7` (`rem:path-trivial`), keeping `Theorem 3.8` (`thm:paths-orbit`) focused on the
    active reflection type, parity criterion, simple-quotient reduction, and path-doubling bijection.
  - Updated `Remark 2.1` to include $n = 10$, changed `"calibrated"` SIS descriptions to
    `"heuristic"` (noting ESS = 4,123 / 5M makes the formal SE unreliable), moved engineering
    details to the experiment READMEs, removed `"A note on the bibliography of this draft"`,
    `"notably"`, non-mathematical `"strictly"`, and the duplicate sentence in Section 9(1), and
    added a `Verification status and limitations` subsection in Section 6 stating that no $n \ge 7$
    or $P_2(6)$ count has independent third-party reproduction and that the newer proofs were
    checked and fixed on 7 December 2026 without external peer review.
- **Pending before CI merge / Zenodo upload of revision 10.** Rebuild
  `papers/pdf/hypercube-gray-codes.pdf` with `make publish` on Ubuntu 24.04 (TeX Live 2023), as
  only `tectonic` is installed on the local macOS machine.
- **AI involvement:** [`ai-contributions.md#ai-14`](ai-contributions.md#ai-14).

## 2026-12-07 — Revision 10 completed

- **Defect found in the revision 10 commit (`945ba80`).** The `Verification status and limitations`
  subsection had been inserted after each of the 8 tables of `main.tex`. Seven copies were removed;
  one remains, as a paragraph at the end of the introduction (not in Section 6 as the entry above
  says).
- **Abstract.** Now attributes the stabilizer bound to Haanpää–Östergård and Gregor–Merino–Mütze,
  states that the orbit counts are computational and not independently reproduced, says that only
  parts of the involution, path-reflection, non-self-duality and Cut-and-Count results are
  formalized, and no longer describes the 2-bit Cut-and-Count reduction as reducing the 2-adic
  valuation of a(7) (it determines residues modulo 2 only; Section 9 needs residues modulo 2^8–2^11).
- **PDF.** Rebuilt with `make publish` (TeX Live 2023): 39 pages.
- **AI involvement:** [`ai-contributions.md#ai-15`](ai-contributions.md#ai-15).

## 2026-12-08 — Preprint on Zenodo

- **Publication.** The researcher published revision 10 of the manuscript as a preprint on
  Zenodo: version v1, 2026-12-08, doi:10.5281/zenodo.24967687, licence CC BY 4.0. It contains
  `hypercube-gray-codes.pdf` (byte-identical to `papers/pdf/hypercube-gray-codes.pdf` at
  `63e4088`, the merge of PR #19) and `research-63e4088.zip` (`git archive` of the repository
  at that commit), with "Is supplemented by" the repository tree at that commit. The record
  was checked on its public page (https://zenodo.org/records/24967687) on 2026-12-08: title,
  creator with ORCID, resource type Preprint, version v1, licence and the two files match.
- **Metadata.** `publication.state` is `PREPRINT` with this DOI for R1–R17. Statuses are
  unchanged. Revision 9 (`65c0bb7`) was prepared for Zenodo but never deposited.
- **AI involvement:** [`ai-contributions.md#ai-16`](ai-contributions.md#ai-16).

## 2026-12-08 — Attempt: top-tier orbit evenness for all n

- **Goal:** The researcher asked for the next checkable advance and chose an attempt to prove
  that O_max(n) is even for every n ≥ 5 (open question in `metadata.yaml`).
- **Work done:** a new counter `experiments/2026-12-08-top-tier-evenness/toptier.py` (no code
  shared with the earlier ones) recomputes O_max(5), O_max(6), O_max(7) = 2, 20, 1326 class by
  class, in agreement with R2 and `2026-12-06-dihedral-check`. Reformulation (proved for n not a
  power of 2): the number of top-tier orbits in the class of a maximal dihedral pair (h, s) is
  2 |G(h,s)| / |C(h,s)|, so O_max(n) is even if |C(h,s)| divides |G(h,s)| in every class. This
  divisibility is equivalent to the evenness of each class contribution, which is stronger than
  the evenness of their sum (it holds for n = 5, 6, 7). For n = 6, the only elements of B_n mapping the set of fundamental paths to itself are
  those of C(h, s), and none maps it to its reverse, so no symmetry of Q_n gives a pairing. A
  Thomason-type argument with Pósa rotations gives a parity identity (checked for n = 5, 6, 7)
  that reduces the question to other parities, which could not be controlled.
- **Outcome:** no proof; recorded in `attempts/2026-12-08-top-tier-evenness.md`. The open
  question in `metadata.yaml` now states the class-by-class form. No result, status or Lean code
  changed.
- **Next steps:** the researcher's choice: a further attempt (for example an induction on the
  palindromic paths of the identity), or another direction.
- **AI involvement:** [`ai-contributions.md#ai-17`](ai-contributions.md#ai-17).

## 2026-12-08 — Second attempt: top-tier orbit evenness

- **Goal:** the researcher chose one more attempt on the terms left over by the parity identity
  of the first attempt (palindromic paths), possibly by induction.
- **Work done:** two modes added to `toptier.py` (`reversal`, `switch`). Every palindromic path
  orbit comes with an involution φ such that ⟨D, φ⟩ is free of order 2|D| (n = 5, 6, 7). Closing
  a path with the other type-A reflection at its start gives an involution on the orbits without
  fixed orbits in every class for n ≤ 7 in which h has no (2−)-cycle (computation only). In the
  (2−) classes (4−)(2−) and (4−)(2−)(1+), where λ_A = λ_B = 1 at every vertex, the class count is
  congruent mod 2 to the number of palindromic orbits (proved under the hypotheses of the first
  attempt's identity), which reduces the question there to a count on a quotient by a group of
  twice the order. A block-swap operation on transition words was tested and fails.
- **Correction:** the first version of the attempt record said that λ_A, λ_B are constant over
  the vertices in every class for n = 7, and that the reversal-fixed counts reach 58. Both were
  wrong (constant only in some n = 7 classes; maximum 50) and are corrected in the record and the
  experiment README.
- **Outcome:** no proof. Recorded in the last section of `attempts/2026-12-08-top-tier-evenness.md`.
  No result, status or Lean code changed.
- **Next steps:** the researcher's choice. Proving the switch pairing in general would settle the
  classes without (2−)-cycles only; the (2−) classes need the parity of the palindromic count.
- **AI involvement:** [`ai-contributions.md#ai-17`](ai-contributions.md#ai-17).

## 2026-12-08 — Third attempt: top-tier orbit evenness

- **Goal:** the researcher asked to continue the attempt with more effort.
- **Work done:** the orbit count of a class was rewritten as a count of Hamiltonian paths in
  the quotient multigraph Γ = Q_n/D between a fixed edge of each reflection type, divided by
  |N(D)/D| (reproduces O_max(5..9)). The Laplacian E of the odd part of Γ satisfies E² = 0 over
  F_2, for every free subgroup D. A parity statement was then conjectured, tested (exhaustive
  for K ≤ 6, random beyond), proved first for rank E ≤ (K − 2)/2 from the Amitsur–Levitzki
  identity (Lemma A), and then in general through a spanning-tree formula (Theorem T of the
  attempt record: if L² ≡ 0 mod 2 and K ≥ 5, any two vertices are joined by an even number of
  Hamiltonian paths). The proof has one computational case (K = 8, rank 4; 60480 matrices).
  Normalizers and stabilizers were computed for all classes with n ≤ 13.
- **Literature:** web searches on 2026-12-08 for parity theorems on Hamiltonian paths under
  conditions on common neighbours or on the Laplacian mod 2 ("Parity results on connected
  f-factors"; "even number of common neighbours" Hamiltonian paths; Laplacian squared zero
  modulo 2, bicycle space, lollipop; symmetric involution over GF(2), A² modulo 2) found no
  statement of Theorem T. Four queries only; zbMATH and MathSciNet were not consulted. The
  novelty of Theorem T is unassessed.
- **Outcome:** no proof of the target for all n. Theorem T gives the evenness of the class count
  when a Sylow 2-subgroup of N(D)/D acts freely on the fixed edges of one type: all classes for
  n = 9, 10 (so O_max(9), O_max(10) are even without enumeration, given the computed
  stabilizers), one class each for n = 7, 8, 11, 12, 13. The other classes have twin
  coordinates and need a congruence modulo 4 or higher, which was not obtained. Theorem T and
  Lemma A are proof drafts by the AI system, not checked by the researcher; they are recorded in
  the attempt record only, not as results in `metadata.yaml`. No status or Lean code changed.
- **Next steps:** the researcher's review of the proof of Theorem T; if it holds, a decision on
  recording it as a result (it is independent of hypercubes and a candidate for Lean); a
  specialist literature check; the modulo 4 statement for the classes with twin coordinates.
- **AI involvement:** [`ai-contributions.md#ai-18`](ai-contributions.md#ai-18).

## 2026-12-08 — Fourth attempt: top-tier orbit evenness; correction to the third attempt

- **Goal:** the researcher asked to continue and complete the proof.
- **Correction (statement changed, reason: gap found):** point 11 of the attempt record
  (evenness of a class count when a Sylow 2-subgroup of N(D)/D acts freely on the fixed edges
  of one type) needs the additional hypothesis that no element of N(D) exchanges the two
  classes of reflections of D. The hypothesis was added to the statement. It fails in exactly
  one class for n ≤ 13: n = 8, h of type (4−)(4−). The claim of the previous entry for that
  class ("one class each for n = 7, 8, …") is withdrawn for n = 8; the other claims stand.
- **Work done:** the parity of a class count was reduced to the odd part of the quotient
  graph (point 13 of the record): with W_0 the kernel of the action of N(D)/D on the vertices
  of Γ, the count is even if every vertex path has weight divisible by 2|W_0|_2, and, for
  |W_0| odd, if the numbers of Hamiltonian paths of Γ_odd between the vertices with an odd
  number of fixed edges of each type are divisible by twice the order of the stabilizer of
  the two end vertices. With Theorem T this settles the classes in which no element of even
  order fixes two such vertices. New program `oddpart.py`, run for n = 6, …, 13.
- **Outcome:** no proof of the target for all n; the request to complete the proof was not
  met. Classes settled (by points 11, 13 and Theorem T, all unreviewed drafts, and computed
  normalizers): all 6 for n = 7, 6 of 11 for n = 8, all for n = 9 and 10, 2 of 6 for n = 11,
  3 of 11 for n = 12, 3 of 25 for n = 13. The remaining classes need a congruence modulo 4
  or more for Hamiltonian path counts between two vertices fixed by an automorphism. This
  was stated as Conjecture F (graphs with L² ≡ 0 mod 2 on at least 10 vertices, an
  automorphism of order 2, two fixed vertices: the count is divisible by 4) and tested on
  1400 sampled graphs without exception (`fixedpairs.py`); it is false for 8 vertices (Q_3).
  Approaches to a proof that failed are listed in the record. No status or Lean code changed.
- **Next steps:** as in the previous entry (the researcher's review of Theorem T, now also of
  point 13); a proof or refutation of Conjecture F; a description of N(D) for general n.
- **AI involvement:** [`ai-contributions.md#ai-19`](ai-contributions.md#ai-19).

## 2026-12-08 — Follow-up on top-tier evenness: literature, refutation of Conjecture F as stated

- **Goal:** the researcher asked to check recent progress in the area and to propose new
  ideas to continue.
- **Literature:** four further web queries (path counts modulo 4, symmetric Hamiltonian
  cycles of hypercubes, parity theorems via Laplacians). Read through automated summaries of
  arXiv pages only: arXiv:1301.7250 (a local-degree formula for Hamiltonian cycle counts
  modulo K), arXiv:2512.08600 (a signed spanning-tree formula for Hamiltonian path counts),
  arXiv:1607.04002, arXiv:2609.11982, arXiv:2609.39062 (algorithms), arXiv:2506.21337
  (Hamiltonian cycles up to automorphisms). No statement of Theorem T or of the conjectures
  was found; the novelty remains unassessed.
- **Correction (conjecture changed, reason: counterexample):** Conjecture F of the previous
  entry (L² ≡ 0 mod 2, an automorphism of order 2, two fixed vertices, K ≥ 10: the number of
  Hamiltonian paths between them is divisible by 4) is false. The earlier sampling had not
  covered involutions that move only four vertices; there, counts ≡ 2 (mod 4) occur for
  K = 10 and K = 12 (one 10-vertex example with 42 paths is given in the record and was
  recounted by a direct search). Corrected form (Conjecture F\*): the involution moves at
  least 6 vertices. No failure in 2460 sampled graphs of that kind.
- **Further results (computation unless stated):** the analogous statement for a 2-group P
  (2|P| divides the count) holds on all Cayley graphs of Z_2^4 and on 600 perturbed
  16-vertex graphs, |P| up to 16 (64 for Cayley graphs). An identity (proved) splits the
  count modulo 4 into a term from free orbits of vertex sets and a term counting spanning
  trees with restricted leaves; both vanish in all samples with at least 6 moved vertices.
  Γ_odd has automorphisms that do not come from N(D) (n = 7, 8).
- **Outcome:** no proof; the target remains open. Approaches for a continuation are listed in
  the record (points 16–19). No status or Lean code changed.
- **AI involvement:** [`ai-contributions.md#ai-20`](ai-contributions.md#ai-20).

## 2026-12-08 — Proof of Theorem T revised: no computational case

- **Goal:** the researcher supplied a written review of the attempt record (state of commit
  454f1c5). It proposed two arguments that remove the enumerations from the proof of
  Theorem T, and listed priorities for a continuation.
- **Change to a proof (statement unchanged; reason: the review's arguments, checked):** in its
  first form the proof of Theorem T settled the cases (K, rank) = (6, 3) and (8, 4) by
  enumeration (420 and 60480 matrices). The revised proof uses (1) a common kernel vector q
  (U q = 1) of the matrices G_k, which lowers the degree bound of step (v) from ⌊ρ/2⌋ to
  ⌊(ρ−1)/2⌋ and covers (8, 4), and (2) for (6, 3), the fact that the graph consists of three
  pairs of twins, one of which avoids the two end vertices. Both arguments are the review's.
  The AI system checked them line by line, wrote them into the attempt record, and added a
  remark (rank K/2 with odd rank: degree at most (ρ−3)/2, a second argument for (6, 3)).
- **Computation:** `parity.py steps` asserts the new bounds (411 sampled matrices with
  1 ∈ im L, K = 6, …, 18, no violation; both bounds are attained); `parity.py small` reports
  three twin pairs in all 420 graphs for (6, 3). The enumerations are kept as independent
  checks. `parity_steps.txt` and `parity_small.txt` were regenerated.
- **Provenance:** the review did not name its author. Asked on 2026-12-08 who wrote it and
  whether an AI system was used in preparing it, the researcher answered: "I wrote it."
  The two arguments are therefore recorded as the researcher's
  ([`ai-contributions.md#ai-21`](ai-contributions.md#ai-21)).
- **Outcome:** Theorem T has a proof draft without machine enumeration. It is still not
  confirmed by a person, and its novelty is not assessed. The target (evenness for all n) is
  unchanged: 23 of 62 classes for 7 ≤ n ≤ 13 are settled; the rest need a statement modulo 4.
  No status or Lean code changed.
- **Next steps (from the review, in its order):** the researcher's check of the revised proof;
  a systematic literature review for Theorem T (zbMATH, MathSciNet); the modulo 4 argument;
  a wider search for counterexamples to Conjecture F\*; the divisibility statement for
  2-groups; the structure of the normalizers for general n. The review also proposes to
  present Theorem T in a separate paper; that decision is the researcher's.
- **AI involvement:** [`ai-contributions.md#ai-21`](ai-contributions.md#ai-21).

## 2026-12-08 — Two lines of work; exhaustive searches for Conjecture F\*; further literature

- **Decision (researcher):** the work is continued as two parallel lines: (T) Theorem T
  (check of the analytical proof, formalization, novelty); (F) Conjecture F\* (systematic
  falsification, stronger divisibility statements, application to the hypercube question).
- **Researcher's report:** an enumerator of their own (C++) for all graphs invariant under an
  involution with L² ≡ 0, with Hamiltonian path counts between fixed vertices; exhaustive
  searches for (K, moved vertices) = (8, 6), (9, 6), (10, 8), (10, 6) (169,934,848 graphs,
  189,568 with L² ≡ 0, 849,536 pairs, 363,000 nonzero counts, no count ≢ 0 mod 4), with
  controls for four moved vertices; a literature search (Berman 1986, Kocik 2012,
  Björklund–Husfeldt 2013, Björklund–Kaski–Koutis 2017, Cameron 2021, Arvind et al. 2025)
  that found no statement of Theorem T and is described by the researcher as preliminary.
  The program text received was incomplete and is not in the repository.
- **Reproduction and extension (AI system):** a second program with a different method
  (`exhaust.c`: row-by-row solution of the linear conditions, full re-test of every graph,
  subset dynamic program) reproduces all of these numbers exactly, and extends the search:
  no count ≢ 0 (mod 4) for any involution moving at least 6 vertices on K ≤ 12 vertices
  (largest case: K = 12, 6 moved vertices, 40,910,848 graphs with L² ≡ 0, 613,662,720 pairs).
  Counts ≡ 2 (mod 4) occur exactly for (K, moved) = (6, 2), (7, 4), (8, 4), (10, 4) among
  the cases computed (all cases with K ≤ 10, and (11, 4)).
- **Literature checks:** Cameron 2021 (bibliographic data), Kocik 2012 and
  Björklund–Husfeldt (automated summaries of the full texts), statements of Berman and of
  Cameron–Edmonds as given in slides of K. Cameron (automated summary; Berman's volume and
  pages not confirmed). Derived from them: Ham(u, v) is even whenever all vertices other
  than u, v have odd degree, so Theorem T can be new only for graphs with vertices of even
  degree (57 of the 64 quotient classes for 6 ≤ n ≤ 13). The signed determinant sum
  attributed to Arvind et al. was proved directly (matrix-tree theorem).
- **Outcome:** Conjecture F\* is confirmed by exhaustion up to 12 vertices; it remains a
  conjecture. No proof; the target remains open. No status or Lean code changed.
- **Next steps:** the researcher's review of Theorem T; a proof of F\* (candidates: the
  signed determinant sum, the formula of Björklund–Husfeldt modulo 4); the form for
  2-groups; whether to set up Theorem T as a separate project in the repository
  (researcher's decision).
- **AI involvement:** [`ai-contributions.md#ai-22`](ai-contributions.md#ai-22).

## 2026-12-08 — Theorem T continued in a project of its own

- **Decision (researcher):** after the merge of the attempt record (pull request 22),
  Theorem T is set up as a separate project,
  [`../square-zero-laplacian-parity/`](../square-zero-laplacian-parity/), with Theorem T as
  its result R1 and Lemma A as R2 (proof drafts, status `EXPLORATORY`). The attempt record
  here is unchanged and remains the record of how the statements arose.
- **Scope here:** the target (evenness of the number of top-tier orbits for all n) and
  Conjecture F\* stay in this project.
- **AI involvement:** the new project's `ai-contributions.md` (AI-3).

## 2026-12-31 — Conjecture F\*: a modulo 4 form of the minor-product identity

- **Request (researcher):** after the literature search for Theorem T found the
  minor-product identity of arXiv:1710.01783 (Theorem II.3.2.2; path form and derivation of
  Theorem T in pull request 24, not merged), the researcher chose to attempt a proof of
  Conjecture F\* starting from a modulo 4 version of that identity.
- **Result (proof drafts by an AI system, unreviewed):** an integer form of the identity and
  the involution give, for τ moving 2m vertices, Σ_I det N[I] det N[I′u; I′v] ≡
  (−1)^K Ham(u, v) (mod 4) when m ≥ 2. Splitting the sum into τ-orbits and factorising the
  τ-invariant terms through a self-dual "pair code" reduces F\*, for m = 3 or m ≥ 5, to the
  statement that the identity has a multiple of 4 nonzero terms modulo 2:
  (−1)^K Ham(u, v) ≡ |X| (mod 4). Consequences: F\* holds (for these m) when
  K − 1 > 2 rank L, and for odd K unless K ≡ 3 (mod 8). The hypothesis of at least 6 moved
  vertices enters through the number of information sets of a self-dual code of length at
  least 4, which is divisible by 4; for 4 moved vertices this number is 2, which accounts for
  the known counterexamples.
- **Open:** K = 2 rank L (the case of the hypercube quotient graphs; no class of the
  hypercube question is settled); K ≡ 3 (mod 8) (reduced to a parity statement on minimal
  codewords, observed without τ); exactly 8 moved vertices (one term left).
- **Checks:** all steps asserted by `experiments/2026-12-31-f-star-mod4/` on all graphs of
  five exhaustive lists, samples of three more, and random graphs up to K = 14
  (65,283 pairs, all assertions passed). Not formalized in Lean. Novelty not assessed.
- **Record:** [`attempts/2026-12-31-conjecture-f-star-mod4.md`](attempts/2026-12-31-conjecture-f-star-mod4.md).
  No status or metadata changed.
- **AI involvement:** [`ai-contributions.md#ai-23`](ai-contributions.md#ai-23).
- **Second part, same day (continuation of open item 1, K = 2 rank L):** a τ-adapted integer
  factorisation N = B̃ᵀS̃B̃ of L gives (−1)^K Ham(u, v) ≡ Σ_I det N[I] det N[I′u; I′v]
  (mod 4) whenever τ moves at least 4 vertices (Lemma 9; the correction from the entries
  ≡ 2 (mod 4) is a count on which τ acts freely). Consequence: 4 | Ham(u, v) whenever
  K − 1 > 2 rank L and τ moves at least 4 vertices (Corollary 10), which adds the cases of 4
  and 8 moved vertices at low rank. For K = 2 rank L, F\* becomes a statement about the code
  of L, the involution and the lift (statement (10.2)); it holds in every sample with at
  least 6 moved vertices, including codes without words of weight 2 up to K = 18, and fails
  with 4 moved vertices, but it is not proved. In the hypercube quotient graphs (n ≤ 11) the
  relevant involutions move exactly K/2 vertices, so 8 moved vertices occur only for n = 8.
  Section 10 of the record; no status changed.
- **Correction, same day:** Lemma 3a of the record first stated n_Q ≡ 0 (mod 2^s) for the
  number of information sets of a self-dual code of length 2s; this is false (56 information
  sets for a code of length 8, found by an automated review of pull request 26 and already
  visible in `betacheck.txt`). The proof gives n_Q ≡ 0 (mod 4) for s ≥ 2, which is all that
  the later steps use; the same overstatement in the proof of Proposition 8 was corrected.
  No conclusion of the record changes.
- **Third part, same day (re-check, a shorter route, odd K):** the researcher asked to
  continue all open cases and, before that, to rethink all of it. (i) The proofs of sections
  1 to 10 of the record were re-derived line by line; no error was found, and one case not
  mentioned in the proof of Proposition 8 and in the remark after it (it cannot occur) was
  added. (ii) A shorter route that needs no integer lift: for an involution τ fixing u ≠ v and
  a moved vertex a, Ham(u, v) is twice the number of Hamiltonian u–v paths with a before τa,
  and the parity of the number of Hamiltonian u–v paths with a before b is a sum Θ of
  products of two minors of any symmetric matrix over F₂ with the adjacency matrix off the
  diagonal, plus a term that is even when τ moves at least 4 vertices. Hence
  Ham(u, v) ≡ 2Θ (mod 4) for every graph with such an involution (Theorem H); the low-rank
  case (Corollary 10) follows in two lines and does not need L² ≡ 0. (iii) For odd K with
  K = 2 rank L + 1, Θ becomes a sum over a self-dual code of length K + 1 and counts, modulo
  2, certain 2-dimensional subcodes, which do not exist when (K + 1)/2 is odd. **So F\* is
  proved (draft) for K ≡ 1 (mod 4), also for involutions moving exactly 4 or 8 vertices.** For
  K ≡ 3 (mod 4) the same reduction leaves a statement about self-dual codes of length 2s,
  s even, s ≥ 6, with no involution in it (observation (12.6)): it held in all 12,500 random
  samples with s = 6, 8, 10, 12 and is false for s = 4, which is the known failure of four
  moved vertices at K = 7. It is not proved; the first cases of F\* that depend on it are
  K = 15 with exactly 8 moved vertices and K = 19. (iv) For K = 2 rank L, Θ is a linear
  function of the bilinear form that L induces on its row space (equation (13.1)); no proof
  of F\* was found in this form, so **the case of the hypercube quotient graphs remains open
  and no class of the hypercube question is settled.** All proofs are unreviewed drafts by
  an AI system; all steps were asserted on random samples by six new programs in
  `experiments/2026-12-31-f-star-mod4/`. Sections 11 to 14 of the record; no status or
  metadata changed. AI involvement: [`ai-contributions.md#ai-24`](ai-contributions.md#ai-24).
  Added the same day: for K = 2 rank L the sum splits into four parts (two sums, each over
  τ-invariant and over other index sets), and all four vanished separately in every sample
  with at least 6 moved vertices (observation (13.4), 1,113 pairs, K = 8 to 18); not proved.
- **Fourth part, same day (K = 2 rank L, the four parts one at a time):** the researcher's
  request to continue all open cases was taken up for K = 2 rank L by trying to prove the
  four parts of observation (13.4) separately. (i) For every graph with an involution,
  Θ = Θ^inv + |𝒢|/2, where Θ^inv is the sum over the τ-invariant index sets and 𝒢 is a set of
  index sets on which τ acts without fixed points (Proposition 15.1). (ii) The terms of
  Θ^inv factor through the pair matrix Q of section 2 of the record (Lemma 15.2), and the
  factor that depends on Q vanishes when the number m of moved pairs is odd (m ≥ 3) or
  rank Q < (m − 1)/2 (Lemma 15.3, Theorem 15.4). So the two parts over τ-invariant index
  sets vanish in these cases, for every K. For even m with rank Q = m/2 that factor does
  not vanish and no proof was found. In the hypercube quotient graphs rank Q is below the
  bound for n = 11 and for 46 of the 93 involutions of n = 13, and equals m/2 for n = 8,
  n = 12 and the other 47 of n = 13. (iii) The two other parts were not proved in this
  form; without the automorphism the corresponding counts are not divisible by 4. (iv) A
  different route succeeded for one residue class: for K = 2 rank L with K/2 odd and
  K ≥ 10, the number |X| of nonzero terms of the minor-product identity is divisible by 4
  for every pair u ≠ v, without any automorphism (Theorem 15.8). The proof writes the form
  that L induces on its row space as a sum of coordinate forms, shows that |X| is additive
  modulo 4 in the form when K/2 is odd, and evaluates the generators with a determinant
  identity for complementary bases (Lemma 15.7: for an integer k × 2k matrix, the sum of
  the products of complementary maximal minors is ± 2^k times one such product). **With
  Theorem 6 this proves (draft) F\* for K = 2 rank L, K ≡ 2 (mod 4), when τ moves 6 or at
  least 10 vertices** (Corollary 15.9); exactly 8 moved vertices stay open there. (v) For
  K ≡ 0 (mod 4), **which contains every open class of the hypercube question, the same
  argument leaves a remainder** (Proposition 15.10): twice a sum of numbers of
  2-dimensional subcodes common to two generators. These numbers were even in all 65,160
  cases computed for K = 12, 16, 20, and |X| ≡ 0 (mod 4) held without any automorphism in
  all 5,483 samples with K = 12 to 24, for random codes and for named ones (observation
  (15.11)); for K = 8 both fail. This is not proved, and **no class of the hypercube
  question is settled.** A sentence of section 5 of the record ("a proof of |X| ≡ 0 (mod 4)
  has to use τ again") was marked as too general, with date and reason. All proofs are
  unreviewed drafts by an AI system; every step was asserted by eight new programs in
  `experiments/2026-12-31-f-star-mod4/` (all assertions passed). Sections 15 and 16 of the
  record; no status or metadata changed. AI involvement:
  [`ai-contributions.md#ai-25`](ai-contributions.md#ai-25).

## 2027-01-01 — The proved cases of Conjecture F\* in Lean

- The cases of Conjecture F\* proved in
  [`attempts/2026-12-31-conjecture-f-star-mod4.md`](attempts/2026-12-31-conjecture-f-star-mod4.md)
  were formalized, in the new project
  [`symmetric-hamiltonian-paths-mod4`](../symmetric-hamiltonian-paths-mod4/) (see its research log).
  A dated note was added to section 16 of the attempt record. The open cases, among them every open
  class of the hypercube question, are unchanged. No status or metadata of this project changed.

## 2027-01-01 — Researcher's review of pull request 26 (attempt on Conjecture F\*)

- **Goal:** record the researcher's review of pull request 26. The pull request contains the
  attempt record
  [`attempts/2026-12-31-conjecture-f-star-mod4.md`](attempts/2026-12-31-conjecture-f-star-mod4.md)
  (sections 0 to 16), the programs and outputs in `experiments/2026-12-31-f-star-mod4/`, the
  entry of 2026-12-31 above and the records AI-23 to AI-25.
- **Work done:** the researcher, asked on 2027-01-01 to look at pull request 26 and to merge
  it, wrote the same day that they were reviewing it ("… I was talking about 26 which I am
  reviewing rn") and later: "Okay since then did PR 26 as well, great, I'm satisfied. Proceed".
  No notes on single sections were given and no change was requested.
- **Results:** no status and no metadata changes. The attempt record has no result in
  `metadata.yaml`, and Conjecture F\* is not proved. Together the two messages state that the
  researcher reviewed the pull request and is satisfied with it. They do not state which
  proofs were checked or how closely. The proofs of the record therefore remain drafts written by an AI
  system, and a line-by-line check of them by a person is not recorded. Dated notes say this
  in the status paragraph and in section 16 of the attempt record, in the index of
  `attempts/`, and in AI-23, AI-24 and AI-25, where the earlier wording was "No person has
  checked the proofs" and "unreviewed drafts". This is not an independent review
  (`METHODOLOGY.md`, section 8).
- **Problems and failed approaches:** none.
- **Statement changes:** none.
- **AI involvement:** this entry and the dated notes were written by an AI system (Claude,
  Anthropic; model claude-fable-5-2 as reported to the system in its session) from the
  researcher's messages. They contain no new mathematical content.
- **Next steps:** the open cases listed in section 16 of the attempt record. A check of the
  written proofs in detail, by a person or by formalization, is needed before a statement of
  the record is given a status of its own or is used in a manuscript. The review does not
  cover later work that builds on the record.

## 2027-01-01 — Conjecture F\* for K = 2 rank L divisible by 4: the triple intersection form

- **Goal:** another attempt at the case of Conjecture F\* left open by the attempt record of
  2026-12-31: L² ≡ 0 (mod 2), K = 2 · rank L, K ≡ 0 (mod 4), which contains the open classes of
  the hypercube question. Requested by the researcher on 2027-01-01 ("Yes do it", in reply to
  the offer of another attempt at the open hypercube case). By Proposition 15.10 of that
  record the target was its observation (15.11): for a self-dual code of length 2ρ with ρ
  even and ρ ≥ 6, the intersections X(g_i) ∩ X(g_j) have even size.
- **Work done:** attempt record
  [`attempts/2027-01-01-conjecture-f-star-triple-form.md`](attempts/2027-01-01-conjecture-f-star-triple-form.md);
  programs and recorded outputs in
  [`experiments/2027-01-01-f-star-triple-form/`](experiments/2027-01-01-f-star-triple-form/);
  dated notes in the record of 2026-12-31 (head, after observations (12.6) and (15.11),
  section 16), in the index of `attempts/`, and in `conjectures.md` of the project
  `symmetric-hamiltonian-paths-mod4`.
- **Results:** everything proved here is a draft written by an AI system; no person has
  checked it and nothing is formalized.
  - *Proved (draft).* Theorem 1 of the record: for a binary self-dual code C of length 2ρ
    with ρ even and ρ ≥ 6, without any automorphism, the five numbers N_A, …, N_E of sets J
    (the sizes modulo 2 of the five kinds of intersections of observation (15.11)) are
    even; so are the numbers Γ of minimal words of weight ρ with four or five point
    conditions and one bracket condition; and the number of minimal words of weight ρ in
    any affine subspace of C of dimension at least ρ/2 − 1 is even. The tools are the forms
    B_c(a, b) = |a ∩ b ∩ c| mod 2 on C: the minimal words of weight ρ are the words c with
    rank B_c = ρ − 2, their indicator function is a polynomial of degree at most ρ/2 − 2
    (Pfaffians of a matrix of odd size in characteristic 2), and the brackets that occur
    are values of forms bordered by two functionals, of degree at most ρ/2 − 3.
  - *Proved (draft), given Proposition 15.10 and Theorem 6 of the record of 2026-12-31.*
    Corollary 2: |X_ρ(σ)| ≡ |X_{ρ−1}(σ)| ≡ 0 (mod 4) for even ρ ≥ 6, which is observation
    (15.11); hence F\* for K = 2 · rank L, K ≡ 0 (mod 4), K ≥ 12, when the involution moves 6
    or at least 10 vertices.
  - *Proved (draft), given Lemma 12.4, equation (12.1) and Theorem H of that record.*
    Corollary 3: observation (12.6) for even s ≥ 6; hence 4 | Ham(u, v) for K = 2 · rank L + 1
    with K ≡ 3 (mod 4) and K ≥ 11, also for involutions moving exactly 4 or 8 vertices. This
    contains F\* for K = 2 · rank L + 1 with K ≡ 3 (mod 4).
  - *Computational evidence.* Every step is asserted by programs on random and named
    self-dual codes with ρ = 6, 8, 10, 12, the extended Golay code included. For ρ = 6,
    Theorem 1 and the statement on Θ of Corollary 3 are verified by a complete enumeration
    of the 75,735 self-dual codes of length 12, independently of the written proof.
  - *Open.* Conjecture F\* is not proved in general: the case of exactly 8 moved vertices
    with K = 2 · rank L and K ≥ 14 remains open, and for K = 8 there is the exhaustive search
    of 2026-12-08 only (Theorem 1 fails for ρ = 4).
  - *Hypercube question.* No result is recorded. The record states a conditional
    consequence: if the drafts of 2026-12-08, 2026-12-31 and of this record are correct,
    then the class counts O_D are even in every class of n = 11 and n = 12, so O_max(11)
    and O_max(12) would be even; likewise in 11 of the 22 open classes of n = 13. The other
    11 need the statement for 2-groups, and the question for all n needs the structural
    facts for general n.
  - No status and no metadata of this project changed.
- **Problems and failed approaches:** a first version of the argument for three disjoint
  pairs (type B) used a wrong value of the bordered form for two pairs with a common point
  and concluded that two partial sums are even separately; the computed parities
  contradicted this (odd in 35 of 616 sampled tuples), and the corrected argument uses the
  symmetry of the remaining terms and the three-term Plücker relation (section 5 of the
  record). The statement cannot be extended to ρ = 4, and the bounds on the number of point
  conditions are attained (same section). A lead from the literature search of 2027-01-01
  (invariance of the count modulo 4 under a principal pivot) was not pursued.
- **Statement changes:** none to `problem.md` and none to a result. Observations (12.6) and
  (15.11) of the record of 2026-12-31 keep their wording there; dated notes point to the
  draft proofs.
- **AI involvement:** [`ai-contributions.md#ai-26`](ai-contributions.md#ai-26).
- **Next steps:** a check of the record by the researcher, and a formalization (Lemmas 7
  to 9 of the record are linear algebra over F₂ and a polynomial ring and would come first;
  Proposition 15.10 and Lemma 12.4 of the record of 2026-12-31, on which the corollaries
  depend, are not formalized either); the case of exactly 8 moved vertices; the form for
  2-groups, needed for n = 13; a literature search for Theorem 1 before any statement on
  novelty.
