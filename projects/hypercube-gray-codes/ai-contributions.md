# AI contributions

Record of material contributions by AI systems to this project, as required by
[`AI_POLICY.md`](../../AI_POLICY.md). Use the entry format in
[`templates/ai-contribution.md`](../../templates/ai-contribution.md), one entry per
contribution, with anchors `ai-1`, `ai-2`, ... referenced from `metadata.yaml`.

AI involvement in this project is **material**: the direction was proposed by an AI system,
and the proofs, the programs, the computations and the texts were produced by it at the
researcher's request. The researcher chose the direction ("Yes do 1", quoted in
`problem.md`). Nothing has yet been checked by the researcher.

<a id="ai-1"></a>
## AI-1: direction, proofs, programs and computation

| Field | Value |
|---|---|
| Result(s) affected | R1, R2, R3 |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-05 |
| Purpose | Asked by the researcher for a more exotic research direction, the system proposed to study a(7) through the symmetry group of the cube; the researcher chose it (`problem.md`). |
| Nature of contribution | proof idea, proof, computation, literature lead, exposition |
| Prompts or workflow | The system observed that stabilizers are 2-groups (so that no odd residue is accessible, contrary to its own proposal), proved R1, designed and wrote the searches (`experiments/2026-12-05-symmetric-cycles/`), validated them against n = 3 to 6 and two brute-force checks, ran them for n = 7, and wrote all files of this project. The conversation is kept in the researcher's project thread and is not part of this repository. |
| Human modifications | None. |
| Verification performed | Computations reproduced from the committed code (n = 4 to 7); independent brute force for n = 4, and for n = 5 (completed after the first commit, recorded in AI-2); agreement with the known a(n), n ≤ 6. The proofs have not been checked by the researcher. No Lean formalization at the time of this entry (see AI-2). |
| Known limitations | The searches are not formally verified. The literature search was a web search without MathSciNet or zbMATH. |

<a id="ai-2"></a>
## AI-2: Lean formalization of R1, brute force for n = 5, orbits with stabilizer of order 4

| Field | Value |
|---|---|
| Result(s) affected | R1, R2, R3, R4, R5 |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-05 |
| Purpose | The researcher asked for both proposed next steps ("both"): a Lean formalization of R1, and a(7) modulo 8 · 8!. |
| Nature of contribution | formalization, computation, exposition |
| Prompts or workflow | The system wrote `Research/Projects/HypercubeGrayCodes.lean` (definitions of Q_n, its Hamiltonian cycles as edge sets, the group B_n and its action; the stabilizer bound and the divisibility), compiled it against locally built Mathlib modules, and drafted the statement correspondence in `verification.md` for the researcher's review. It completed the n = 5 brute force of the symmetric-cycles experiment, and designed, wrote and validated the counting method of `experiments/2026-12-05-order-four/` (R4), from which R5 follows. The n = 7 count ran on the researcher's computer, operated by the system through a remote session at the researcher's choice ("On your Mac", for long runs); the researcher did not modify anything. |
| Human modifications | None. |
| Verification performed | `lake build Research.Projects.HypercubeGrayCodes`, `scripts/audit --no-build --module Research.Projects.HypercubeGrayCodes` (no findings; axioms `propext`, `Classical.choice`, `Quot.sound`) and `leanchecker` on the module, locally; the full `scripts/verify` runs in CI. The order-4 counts agree with brute force for n = 4 and 5 and with the known a(6) modulo 8; for n = 7 the combination is an integer and 7 of the 46 counts were recomputed on a second machine and compiler with identical results. |
| Known limitations | The statement correspondence is not reviewed. Non-emptiness of the set of Hamiltonian cycles is proved for n = 7 only (`a_seven_pos`). The formalization does not prove that B_n is the full automorphism group. The counting programs are not formally verified. |

<a id="ai-3"></a>
## AI-3: response to the external review (exactness, independent checks, proofs, R1 part 4)

| Field | Value |
|---|---|
| Result(s) affected | R1, R4, R5, R6 |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-05 |
| Purpose | The researcher forwarded an external assessment of R1–R5 and asked how to proceed; the system was asked to work through its pre-publication list, except contacting researchers and submitting to the OEIS, which remain with the researcher. |
| Nature of contribution | proof, computation, literature check, exposition |
| Prompts or workflow | The system wrote the proofs of the quotient correspondences (`proof.md#quotients`) and the 2-adic argument (`proof.md#exactness`); wrote a second, exact counter (`fdp.cpp`) and the Burnside check (`prep2.py`, `burnside.py`, `classcheck.py`); added part 4 of R1 from Lemma 3.2 of Gregor, Merino and Mütze after re-reading it; read the abstract of Haanpää and Östergård. Long runs were operated on the researcher's computer through a remote session, as the researcher chose for long runs. |
| Human modifications | None. |
| Verification performed | `fdp.cpp` agrees with `count4.c` on every job for n = 4, 5, 6 and on 17 of the 46 n = 7 jobs; `count4.c -DMODP` with `crt4.py` shows all 46 n = 7 counts to be exact (run on the researcher's computer); the Burnside check reproduces the published numbers of orbits for n = 4, 5, 6 and the brute-force stabilizer distributions for n = 4, 5; `classcheck.py` for n = 4 to 7. The new proofs have not been checked by the researcher. |
| Known limitations | Only the abstract of Haanpää and Östergård was read. `fdp.cpp` could not complete 29 of the 46 n = 7 jobs (memory and time), so the second algorithm covers only part of R4 for n = 7; the exactness of the rest rests on the same inclusion–exclusion program run with two moduli. The programs are not formally verified. |

<a id="ai-4"></a>
## AI-4: manuscript draft

| Field | Value |
|---|---|
| Result(s) affected | R1–R6 (exposition only) |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-06 |
| Purpose | The researcher chose "Write the note (preprint draft)" as the next step. |
| Nature of contribution | exposition |
| Prompts or workflow | The system wrote `papers/hypercube-gray-codes/` (LaTeX source, bibliography restricted to checked entries, README with the correspondence to the project's results) from `results.md`, `proof.md` and the experiment READMEs, and built the PDF with TeX Live 2023 (Ubuntu 24.04). It also measured heuristic frontier widths of the involution quotients of Q_7 (25 to 33) for the remark on a(7) modulo 16 · 8! (scratch script, not committed). |
| Human modifications | None. |
| Verification performed | The PDF builds without warnings; the numbers in the text were compared with the committed outputs. The draft has not been checked by the researcher. |
| Known limitations | Same as AI-1 to AI-3; the frontier widths come from a greedy heuristic and are upper bounds for that heuristic only. |

<a id="ai-5"></a>
## AI-5: response to the second review

| Field | Value |
|---|---|
| Result(s) affected | R1, R4, R5 (evidence and exposition; no statement changed) |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | coding agent (Claude Code, cloud session in a Claude project; a remote session on the researcher's computer copied the raw files) |
| Date(s) of use | 2026-12-06 |
| Purpose | The researcher forwarded an adversarial review of the draft. |
| Nature of contribution | proof, computation bookkeeping, literature check, exposition |
| Prompts or workflow | The system checked the review's claims against the repository, corrected the draft (odd primes, Theorem 1.1(4), weights table, quotient edges, Lean remark, reference, title), proved the zero-count lemma and the reduction modulo 2^10, wrote `jobs.py` and changed the run and combination scripts to use job identifiers and completeness checks, and had the raw run files copied from the researcher's computer into `raw/`. Then, at the researcher's choice, it wrote a third counter (`count5.c`, `run5.sh`, `cmp5.py`) and ran it on the researcher's computer through a remote session. |
| Human modifications | None. |
| Verification performed | Pipeline tests on n = 4, 5 (fresh runs equal the committed counts; deleted, copied, corrupted and reordered outputs are detected); `jobs.py check` on the committed counts for n = 4 to 7; regenerated jobs files for n = 6, 7 byte-identical to those of the runs; the 46 raw modulo-p inputs and outputs matched to their jobs by identifier, and `crt4.py --jobs` reproduces `count4_n7.txt` from them; `combine4.py` zero-count and parity checks for n = 4 to 7; `count5.c` equals `count4.c` on all jobs for n = 4, 5, 6 and, modulo 2^16 and 65521, on all 46 jobs for n = 7; the PDF builds. |
| Known limitations | The raw files of the modulo-2^64 run are lost. Haanpää and Östergård were read in full only at the end (copy provided by the researcher), which showed R1 parts 1–2 and R6 to be known. The third counter (`count5.c`, added later the same day at the researcher's choice) shares the list of jobs with `count4.c`. |

<a id="ai-6"></a>
## AI-6: response to the review of revision 6

| Field | Value |
|---|---|
| Result(s) affected | R4, R5 (proof of R5 shortened, derivation of the formula of R4 rewritten; no statement changed) |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-06 |
| Purpose | The researcher forwarded the fourth and fifth assessments of the draft (revisions 6 and 7). |
| Nature of contribution | proof exposition, scripts, manuscript edits |
| Prompts or workflow | The system checked the reviewer's reduction of R5 to three parities against the computed numbers and adopted it in `proof.md` and the draft, rewrote the derivation of the Klein-group term by counting ordered pairs (g, s), fixed the notation of the Held–Karp recursion, stated which computations each input of R5 rests on, wrote `certificate.py` and the appendix table of the 46 coefficients and residues, and made `run5.sh` remove an old output before recomputing and `cmp5.py` check the key files. The reduction itself is the reviewer's. After the review of revision 7 it corrected the statement on the residue modulo 16 and described the multiplicities of the order-8/16 enumeration in the draft; then it wrote and ran an independent pair count of the orbits with stabilizer of order 8 and 16 (`experiments/2026-12-06-dihedral-check/`), since the reviewer's listing was incomplete. |
| Human modifications | None. |
| Verification performed | `combine4.py` checks the identity a(n)/(|B_n|/16) ≡ 4 (T − #O8(D4) − #O16) (mod 8) for n = 4 to 7 (outputs otherwise unchanged); `certificate.py` gives 154 from `count4_n7.txt`, and the residues of `count5.c` modulo 2^10 equal those of the table; `cmp5.py` passes on both committed n = 7 runs and fails on an altered output, a missing key and a changed binary; a `run5.sh` run on n = 4 with a failing program leaves no output; the PDF builds without warnings. |
| Known limitations | Until the pair count of `experiments/2026-12-06-dihedral-check/` (which agrees for n = 5, 6, 7), the parities of #O8(D4) and #O16 rested on the single C implementation of R2 for n = 7. At the time of this entry the proofs had not been checked by the researcher (the researcher reported a full check later on 2026-12-06; `research-log.md`). |

<a id="ai-7"></a>
## AI-7: Haanpää–Östergård full-text audit, research roadmap and Q_10 / dihedral dichotomy extension (R7–R14), and full manuscript expansion

| Field | Value |
|---|---|
| Result(s) affected | R1, R2, R3, R4, R5, R6 (novelty audit, attribution, self-contained and Lean-formalized proof of R1 part 4 including n = 10, conditional Lean proofs of R3 and R5), R7, R8, R9, R10, R11, R12, R13, R14 |
| System and provider | Gemini, Google DeepMind |
| Model identifier / version | not available |
| Interface | coding agent (Antigravity, local session on the researcher's computer) |
| Date(s) of use | 2026-12-06 |
| Purpose | The researcher provided the full PDF of Haanpää and Östergård (*Math. Comp.* **83** (2014), 979–995), asked the system to execute a five-stage roadmap ("do all"), pointed out that Lean is available locally so that the new mathematical results could be formally verified in `Research.Projects.HypercubeGrayCodes`, and subsequently asked how to push the work further and requested both extensions (formalizing the Hamiltonian path / reflection bijection and dihedral non-self-duality theorem in Lean 4, and computing the exact maximal-symmetry orbits of Q_10 plus canonical path-structure censuses). |
| Nature of contribution | literature check, proof, formalization, algorithm design, computation, failed-approach documentation, exposition |
| Prompts or workflow | The system audited all 17 pages of Haanpää and Östergård (2014) and updated novelty classifications and attributions for R1, R2, R4, and R6; wrote a self-contained elementary bipartition proof of R1 part 4 and proved Theorem R7, Theorem R9, Corollary R11 (`32 · 8! ∣ a(8)` and `32 · 9! ∣ a(9)`), Theorem R12 (Hamiltonian path identities, `(1+)^n(1−)` coordinate-reflection bijection, and dihedral reflection dichotomy / universal non-self-duality across non-power-of-2 dimensions), and Corollary R14 (`64 · 10! ∣ a(10)`) in `proof.md`; extended `Research/Projects/HypercubeGrayCodes.lean` (~4,100 lines) to formalize R1 part 4 (including `thirty_two_mul_factorial_ten_dvd_a_ten`), general non-vacuity `a_pos` for all `n >= 1`, R7 parts 1, 2, and 4, R9 parts 1, 2, 3, and 4, R12 parts 1–4 (`dirPaths_eq_two_pow_mul_from_zero`, `dirPaths_eq_two_mul_undirPaths`, `dirPaths_eq_nonCycleDirPaths_add`, `mul_pred_dvd_dirPathsFromZero`, `two_pow_mul_pred_dvd_dirPaths`, `card_fixed_reflZero_eq_undirPaths`, `same_negFixedCoord_imp_posFixed_of_mul`, `disjoint_orbit_of_ne_fixed_dihedral`, `orbit_card_eq_of_conj_dihedral`, `non_self_dual_maximal_dihedral`), and conditional orbit-sum proofs of R3, R5, R11, and R14 (`a_ten_eq_orbit_sum`, `sixty_four_mul_factorial_ten_dvd_a_ten_iff`, `sixty_four_mul_factorial_ten_dvd_a_ten`, `a_ten_div_thirty_two_mul_factorial_ten_mod_four`); wrote and ran `experiments/2026-12-06-general-quotients/` to compute R8 on Q_8 and Q_9 and R13 on Q_10 (`dih_fast_mt.c` and `dih_v16_crt.c`, giving `O_32(10) = 186,477,274,069,155,456`); wrote and ran `experiments/2026-12-06-modular-gluing/`, `experiments/2026-12-06-q7-feasibility/`, and `experiments/2026-12-06-q6-paths/` (`q6_paths.cpp`) for R9–R10 and R13; documented the Q_7 and Q_6 Level-3 storage barriers in `attempts/2026-12-06-q7-hamming-layer-explosion.md` and `attempts/2026-12-06-q6-paths-level3-barrier.md`; drafted `oeis-notes.md`; and expanded `papers/hypercube-gray-codes/main.tex` into a complete self-contained research article covering R1–R14, compiled cleanly to `papers/pdf/hypercube-gray-codes.pdf` via `tectonic`. |
| Human modifications | None. |
| Verification performed | `lake build Research`, `scripts/audit --no-build --module Research.Projects.HypercubeGrayCodes` (`Findings: none`; standard axioms `propext`, `Classical.choice`, `Quot.sound` only), `lake env leanchecker Research.Projects.HypercubeGrayCodes`, and full `scripts/verify` all pass locally on Lean 4.36.0 / Mathlib v4.36.0; `prep_gen.py selftest` passes against brute-force B_n enumeration (n = 4, 5, 6); all D_8(Q_8) and D_16(Q_9) jobs agree across three evaluations (`dih_ie` mod 2^64, `dih_iep` mod 2^61 − 1, and 128-bit Held–Karp DP `dih_hk`); both active D_16(Q_10) classes agree between exact 128-bit `dih_fast_mt` (Jobs 0, 2) and independent 16-lane 32-bit SIMD `dih_v16_crt` on the dual reflection partner jobs (Jobs 1, 3, matching modulo 2^32); all C_8(Q_8) and C_16(Q_9) jobs agree across dual-modulus CRT (`count_cyc_mt` mod 2^64 and mod 2^61 − 1); `cc_mod2` matches exact `qfdp` modulo 2 on 60/60 random odd/even holonomy multigraphs and all benchmarked hypercube quotients; `level_census` and `q6_paths` reproduce a(2..5), OEIS A091299 / A284673 / A006070 (n <= 5), and Haanpää–Östergård's Q_6 Level-2 count (3,446); `sis_q7` calibrates within 0.9σ on Q_3..Q_6; `sis_q7_inv` calibrates within 1.2σ across all 6 Q_5 and 9 Q_6 involution jobs; bibliographic metadata of Bodlaender–Cygan–Kratsch–Nederlof (2015), Cygan et al. (2022), and OEIS A006070 verified; `papers/pdf/hypercube-gray-codes.pdf` compiles cleanly with `tectonic` (0 errors, 0 missing characters, 0 overfull boxes). Proofs, statement correspondences in `verification.md`, and manuscript edits have not yet been reviewed by the researcher. |
| Known limitations | Statement correspondences in `verification.md` await the researcher's review; quotient-graph bijections, explicit wreath centralizer counts, and Möbius recurrences of R7, BCKN matching-cut compression in R9(4), and R12(3)'s half-quotient dual walk bijection and telescoping premise are not yet formalized in Lean, and the full PDF of Bodlaender–Cygan–Kratsch–Nederlof (2015) was checked bibliographically rather than in full text. The SIS estimates of a(7), A091299(6), and O_2(7) in R10(5) are statistical estimates, exact A091299(6) hits a multi-billion Level-3 state barrier (~50+ core-years), and the exact parity of O_2(7) (determining whether v_2(a(7)) = 10 or v_2(a(7)) ≥ 11) remains open. |

<a id="ai-8"></a>
## AI-8: symmetric Hamiltonian path theory (R15–R17), Q_6 path-orbit computation, and unconditional R12(4)

| Field | Value |
|---|---|
| Result(s) affected | R12 (part 4 Lean formalization strengthened to be unconditional), R15, R16, R17, and `oeis-notes.md` (typo fix + OEIS A003043 / A342631 notes) |
| System and provider | Gemini, Google DeepMind |
| Model identifier / version | not available |
| Interface | coding agent (Antigravity, local session on the researcher's computer) |
| Date(s) of use | 2026-12-07 |
| Purpose | In response to the researcher's request to obtain high-impact, Lean-verified mathematical results bypassing intractable multi-year enumerations, the system investigated exact symmetry orbits of hypercube Hamiltonian paths on Q_1..Q_6, removed the remaining hypothesis from R12(4) in Lean 4, and corrected a stale Q_7 sub-split in `oeis-notes.md`. |
| Nature of contribution | literature check, proof, formalization, algorithm design, computation, exposition |
| Prompts or workflow | Proved Theorem R15 and Corollary R17 in `proof.md`; eliminated `horb_max` from R12(4) via `non_self_dual_maximal_dihedral_unconditional` and formalized all of R15 and R17 in `Research/Projects/HypercubeGrayCodes.lean`; implemented and ran `experiments/2026-12-07-symmetric-paths/` (`prep_paths.py`, `path_ie_mt.c`, `path_ie_v16.c`, `combine_paths.py`) across 1 <= n <= 6 (fixing a low-lane initialization bug `MASK_LO` -> `one & MASK_LO` in `path_ie_v16.c` after small-n cross-checks caught it); cross-checked Q_6 against `experiments/2026-12-05-order-four/result4_n7.txt`; empirically tested and reported a negative check on quotient-automorphism pairing for `2 | O_max(n)` on Q_6 `(2-)(4-)`; verified OEIS A003043 and A342631 online; fixed the stale Q_7 sub-split in `oeis-notes.md` lines 76–78; updated `results.md`, `verification.md`, `metadata.yaml`, `research-log.md`, and `papers/hypercube-gray-codes/main.tex` (rebuilding `papers/pdf/hypercube-gray-codes.pdf` via `tectonic`). |
| Human modifications | None. |
| Verification performed | `lake build Research`, `scripts/audit --no-build --module Research.Projects.HypercubeGrayCodes` (`Findings: none`; standard axioms `propext`, `Classical.choice`, `Quot.sound` only), `lake env leanchecker Research.Projects.HypercubeGrayCodes`, and full `scripts/verify` all pass locally on Lean 4.36.0 / Mathlib v4.36.0; `prep_paths.py selftest` passes against brute-force Held–Karp DP for Q_1..Q_5 and quotient simplicity checks for Q_1..Q_6; `combine_paths.py` confirms exact CRT agreement between `path_ie_mt.c` (`mod 2^64` and `2^61 - 1`) and `path_ie_v16.c` (`mod 2^32`, `268435399`, `268435367`) on all classes of Q_1..Q_6 and exact equality with `A091299(0..5)` on every `c = 0` class; all three Q_6 fixed-point counts match the corresponding Q_7 Klein-group rows in `result4_n7.txt`; `papers/pdf/hypercube-gray-codes.pdf` compiles cleanly with `tectonic` (0 errors, 0 missing characters, 0 overfull boxes). |
| Known limitations | Statement correspondences in `verification.md`, proofs in `proof.md`, and manuscript edits await the researcher's review. R16 (and therefore R17) rests on unformalized C/Python code (dual-algorithm and three-way cross-verified); `2 | O_max(n)` for all `n >= 5` remains open; exact `P_1(6) mod 2` and the other 9 active Q_7 involution quotients modulo `2^8..2^11` remain open. |

<a id="ai-9"></a>
## AI-9: response to adversarial Lean statement-correspondence review

| Field | Value |
|---|---|
| Result(s) affected | R1, R3, R5, R7, R9, R11, R12, R14, R17 (additional Lean declarations and stricter separation of unconditional vs conditional formalizations) |
| System and provider | Gemini, Google DeepMind |
| Model identifier / version | not available |
| Interface | coding agent (Antigravity, local session on the researcher's computer) |
| Date(s) of use | 2026-12-07 |
| Purpose | Address the adversarial statement-correspondence review's open items: add explicit Lean theorems for R1's dihedral embedding and cyclic index-≤2 rotation subgroup, prove R7(4)'s normalizer order law unconditionally inside `B n`, add minimal modular/parity versions of the conditional divisibilities for Q_7–Q_10 and Q_6 paths, separate unconditional vs conditional declarations across metadata/docs, and produce a self-contained review dossier. |
| Nature of contribution | formalization, proof, documentation, manuscript update |
| Prompts or workflow | Added `toDihedral`, `toDihedral_injective`, `stabilizer_embeds_dihedral`, `isCyclic_R`, `index_R_le_two`, `index_R_dvd_two`, `isConj_pow_of_odd_B`, `card_normalizer_zpowers_B_eq`, and minimal modular/parity refinements (`*_of_mod`, `*_of_even`, `*_iff`) in `Research/Projects/HypercubeGrayCodes.lean`; separated unconditional vs conditional declarations in `results.md`, `verification.md`, `metadata.yaml`, and `papers/hypercube-gray-codes/main.tex` (rebuilding `papers/pdf/hypercube-gray-codes.pdf`); documented the review closure in `research-log.md`; and assembled a self-contained review dossier (`statement_review_dossier.md`) with verbatim definitions and full SHA-256 fingerprints. |
| Human modifications | None. |
| Verification performed | `lake build Research` (`warningAsError = true`), `scripts/audit --no-build --module Research.Projects.HypercubeGrayCodes` (`Findings: none`), `lake env leanchecker Research.Projects.HypercubeGrayCodes`, `tectonic` PDF build, and full post-commit `scripts/verify` (`errors: 0, warnings: 0, skipped: none`). |
| Known limitations | Formal statement correspondence across R1–R17 still awaits the researcher's human review (`statement_review` left unset and `formalization.state: IN_PROGRESS`). |

<a id="ai-10"></a>
## AI-10: second adversarial review cleanup (OEIS n=1 note, 110-row reconciliation, mutation test, terminology)

| Field | Value |
|---|---|
| Result(s) affected | R1, R3, R10, R11, R14, R15, R17 (documentation, metadata reconciliation, and disposable mutation test) |
| System and provider | Gemini, Google DeepMind |
| Model identifier / version | not available |
| Interface | coding agent (Antigravity, local session on the researcher's computer) |
| Date(s) of use | 2026-12-07 |
| Purpose | Resolve issues 6A–6E from the second adversarial review: correct the OEIS A066037 `n = 1` note, verify theorem-level definition fingerprint coverage via a disposable mutation test, reconcile the 110 tracked declarations between `verification.md` and `metadata.yaml`, replace "exact divisibility" with "improved divisibility" in R11/R14/R17, and further separate heuristic SIS estimates in R10 from exact computations. |
| Nature of contribution | documentation, verification audit testing, manuscript revision |
| Prompts or workflow | Executed an APFS clone mutation test in `/tmp/hg_mutation_test` wrapping `a`, `R`, `dirPaths`, and `orbitsWithStabCard` in `let _mut : ℕ := 42; ...` and verified via `scripts/audit --json` that all four referencing theorem `definitions` fingerprints changed; repaired the 63-hex truncated hash on line 206 of `verification.md` and added `orbitsWithStabCard` to `R3` in `metadata.yaml`; updated wording in `results.md`, `proof.md`, `oeis-notes.md`, `HypercubeGrayCodes.lean` section comments, `papers/hypercube-gray-codes/main.tex` (rebuilding `papers/pdf/hypercube-gray-codes.pdf`), `research-log.md`, and `statement_review_dossier.md`. |
| Human modifications | None. |
| Verification performed | Disposable `/tmp` mutation test (`lake build Research.Projects.HypercubeGrayCodes` + `scripts/audit --json`), `tectonic` PDF build, and full post-commit `scripts/verify` and `scripts/audit` on `HEAD`. |
| Known limitations | Formal statement correspondence and promotion of R1 still await the researcher's human sign-off (`statement_review` left unset and `formalization.state: IN_PROGRESS`). |

<a id="ai-11"></a>
## AI-11: recording researcher statement-correspondence review and archival preparation

| Field | Value |
|---|---|
| Result(s) affected | R1 (promoted to `FORMALLY_VERIFIED` within `B n`), R3/R5/R11/R14/R17 (conditional formalizations reviewed), R7/R9/R12/R15 (partial formalizations reviewed), and `CHANGELOG.md` |
| System and provider | Gemini, Google DeepMind |
| Model identifier / version | not available |
| Interface | coding agent (Antigravity, local session on the researcher's computer) |
| Date(s) of use | 2026-12-07 |
| Purpose | Transcribe Gergely Várhelyi-Tóth's personal statement-correspondence review at commit `1a1b2205e7b6c2f188dece4160006bd605e07669` into `metadata.yaml`, promote `R1` to `FORMALLY_VERIFIED`, update `verification.md`, `results.md`, `research-log.md`, and `CHANGELOG.md`, run `scripts/verify --report`, and prepare archival release instructions without performing external actions. |
| Nature of contribution | metadata transcription, documentation, archival release preparation |
| Prompts or workflow | Recorded `statement_review`, `statement_fingerprint`, and `definitions_fingerprint` for all 111 declaration entries in `metadata.yaml` from `scripts/audit` output; promoted `R1` to `FORMALLY_VERIFIED` (`VERIFIED`) while preserving `IN_PROGRESS` / `EXPLORATORY` on conditional and partial results and `NOT_STARTED` / `EXPLORATORY` on unformalized computations and heuristic SIS estimates; updated `verification.md`, `results.md`, `research-log.md`, and `CHANGELOG.md` with zero edits to Lean code. |
| Human modifications | Statement correspondence personally reviewed and signed off by Gergely Várhelyi-Tóth (2026-12-07). |
| Verification performed | Full post-commit `scripts/verify --report` (`errors: 0, warnings: 0, skipped: none`) and empty `git diff` on `Research/` relative to `1a1b220`. |
| Known limitations | External release actions (`git push` to `main`, creating an annotated Git tag, GitHub release, and Zenodo archival) are left for the researcher per `AGENTS.md` §6 and `PUBLISHING.md`. |

<a id="ai-12"></a>
## AI-12: merge of the local branch `hypercube-roadmap` with `main`

| Field | Value |
|---|---|
| Result(s) affected | R1–R17 (records only; no statement, proof or Lean change), manuscript |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | coding agent (Claude Code, cloud session in a Claude project, with read access to the researcher's computer) |
| Date(s) of use | 2026-12-07 |
| Purpose | The researcher asked to resolve the conflicts between the unpushed branch `hypercube-roadmap` (Gemini, AI-7 to AI-11) and `main`, on current `main`, and to explain the events for the other agent. |
| Nature of contribution | merge, documentation, manuscript edits |
| Prompts or workflow | The system copied the branch from the researcher's computer as a git bundle, renumbered the branch's AI records, merged it into a branch from `main`, resolved the conflicts as described in `research-log.md` (2026-12-07, "Merge of the local branch"), ported `main`'s manuscript changes into the expanded draft, and rebuilt the PDF with `make publish`. |
| Human modifications | None. |
| Verification performed | Before the merge, on the researcher's computer at `b85adeb`: `lake build Research` passed; `scripts/verify` (run with the repository's `.venv` Python) passed, `errors: 0, warnings: 0`; `scripts/audit --no-build --module Research.Projects.HypercubeGrayCodes`: 256 declarations, `Findings: none`. After the merge: the manuscript builds with pdfLaTeX without undefined references or overfull boxes; `metadata.yaml` parses. The gate on the merge commit is run by CI on the pull request. |
| Later the same day | After the automated review of PR #16: corrected the proof of the rank bound in R9 part 4 (citation of Cygan–Kratsch–Nederlof 2018 instead of a false step), the R8/R13 reproduction recipe and a thread-array overflow in four programs (`research-log.md`, "Corrections after the automated review"). |
| Known limitations | The manuscript edits merge two independently revised texts and have not been checked by the researcher. |

## AI-13: corrections after the researcher's check of the proofs of R7–R17

| Field | Value |
|---|---|
| Result(s) affected | R7, R9, R11, R12, R14 (status only), R15, R17; manuscript |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-07 |
| Purpose | Record the researcher's per-result check of the written proofs of R7–R17 and correct the gaps it found. |
| Nature of contribution | proof and statement corrections, manuscript edits, records |
| Prompts or workflow | The researcher sent a per-result report (gaps, counterexamples and suggested fixes). The system checked the arithmetic it could check directly (the R11 factorization, the R9, R14 and R17 numbers), checked in the job generator and in `cc_mod2.cpp` that the computations do not depend on the corrected statements, and wrote the corrections following the researcher's suggested fixes (`research-log.md`, 2026-12-07, "The researcher's check"). |
| Human modifications | The gaps, counterexamples and fixes are the researcher's. |
| Verification performed | Arithmetic recomputed in Python; `scripts/verify --metadata-only` passes (errors 0); the manuscript builds with pdfLaTeX (`make publish`) without undefined references or overfull boxes. The counterexamples on Q_5 (R7) and B_4 (R7(5)) were taken from the report and not recomputed. |
| Later the same day | The researcher re-checked the corrected proofs and found them complete; the system recorded the statuses (`PROOF_CANDIDATE`) and fixed the undefined β_(−1) in `results.md` R7(5) that the re-check pointed out. |
| Known limitations | None known beyond those in `metadata.yaml`. |

<a id="ai-14"></a>
## AI-14: revision 10 manuscript trim and missing citations

| Field | Value |
|---|---|
| Result(s) affected | None (manuscript presentation and bibliography only; `R1`–`R17` statements/proofs in `results.md`, `proof.md`, `metadata.yaml`, and Lean code unchanged) |
| System and provider | Gemini, Google DeepMind |
| Model identifier / version | not available |
| Interface | coding agent (Antigravity, local session on the researcher's computer) |
| Date(s) of use | 2026-12-07 |
| Purpose | Implement the researcher's pre-upload review fixes to trim `papers/hypercube-gray-codes/main.tex` into revision 10 on branch `rev10-trim` from `origin/main` (`9bb6fa8`) and add missing literature references. |
| Nature of contribution | manuscript editing, bibliography verification, documentation updates |
| Prompts or workflow | Verified `Kliem2021` (`arXiv:2110.07286`) and `DezaShklyar2010` (`arXiv:1003.4391`) via web search against arXiv/OEIS and added both entries to `papers/hypercube-gray-codes/references.bib` and `projects/hypercube-gray-codes/references.bib`. Updated `papers/hypercube-gray-codes/main.tex`: shortened the abstract and clarified that the Lean-checked $n = 7\text{--}10$ and $Q_6$-path divisibilities are conditional on the computed counts; cited `Kliem2021` and `DezaShklyar2010`; moved the immediate $|\mathrm{Stab}_{B_n}(P)| \mid 2$ and free-action divisibilities into `Remark 3.7` (`rem:path-trivial`); updated `Remark 2.1` (`rem:sharp`) to $4 \le n \le 10$; replaced `"calibrated"` SIS descriptions with `"heuristic"` and noted the ESS = 4,123 / 5M standard-error caveat; moved engineering details (threads, SIMD lanes, RNG streams, source filenames) to the experiment READMEs; removed `"A note on the bibliography of this draft"`, `"notably"`, and non-mathematical `"strictly"`; removed the duplicate sentence in Section 9; and added an explicit `Verification status and limitations` subsection at the end of Section 6. Updated `papers/hypercube-gray-codes/README.md` and `research-log.md`. |
| Human modifications | The researcher chose which review items to apply; the items come from the pre-upload review recorded in [AI-15](#ai-15). |
| Verification performed | Compiled a temporary copy (with `\pdfoutput=1` commented out only in `/tmp`) using `tectonic` with BibTeX (`0` undefined references/citations, `0` overfull boxes); verified `.venv/bin/python scripts/verify --metadata-only` passes (`errors: 0, warnings: 0`). |
| Known limitations | `papers/pdf/hypercube-gray-codes.pdf` was intentionally not rebuilt locally because `.github/workflows/papers.yml` requires a byte-identical `make publish` build from TeX Live 2023 on Ubuntu 24.04 (not installed locally); must be rebuilt with `make publish` on Ubuntu 24.04 before merging/uploading revision 10. |

<a id="ai-15"></a>
## AI-15: pre-upload review of the draft and completion of revision 10

| Field | Value |
|---|---|
| Result(s) affected | None (manuscript and records only; statements, proofs, metadata statuses and Lean code unchanged) |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-07 |
| Purpose | The researcher asked whether the draft is worth publishing as a preprint before the Zenodo upload, and then for the revision 10 edits (AI-14) to be completed. |
| Nature of contribution | review, literature check, manuscript editing, build |
| Prompts or workflow | Review of the 40-page draft at `9bb6fa8` against rev 9 (`65c0bb7`): checked the proofs of Theorem 1.1(4), Lemma 2.2 and Proposition 2.3 and the residue arithmetic of Theorem 1.2 from Table 1; searched OEIS (A066037, A091299, A003043), arXiv (2610.11941, 2506.21337, 2110.07286) and the web for prior divisibility results; found the missing Kliem citation; listed fixes (abstract length and conditional Lean wording, trivial path statements, SIS wording, engineering detail, Remark 2.1, Zenodo fields). On revision 10 (`945ba80`): removed seven duplicate copies of the verification-status paragraph (an edit had inserted it after every table) and kept one in Section 1; rewrote the abstract to attribute the stabilizer bound to Haanpää–Östergård and Gregor–Merino–Mütze, to state that the orbit counts are computational and not independently reproduced, to say that only parts of the involution, path-reflection, non-self-duality and Cut-and-Count results are formalized, and to stop presenting the Cut-and-Count parity reduction as a reduction of the 2-adic valuation of a(7) (it gives residues modulo 2 only); rebuilt the PDF with `make publish`; updated `papers/hypercube-gray-codes/README.md`. |
| Human modifications | None yet; the edits await the researcher's review in the pull request. |
| Verification performed | `make publish` with TeX Live 2023 (pdfTeX 1.40.25, Ubuntu packages): 39 pages, no undefined references, no overfull boxes; `grep` confirms one verification-status paragraph. The orbit counts were not recomputed. |
| Known limitations | No independent recomputation of any orbit count; zbMATH and MathSciNet were not queried directly. |

<a id="ai-16"></a>
## AI-16: Zenodo upload set and recording of the preprint

| Field | Value |
|---|---|
| Result(s) affected | R1–R17 (`publication` field only) |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-08 |
| Purpose | Prepare the Zenodo upload set for revision 10 and record the published preprint. |
| Nature of contribution | archival preparation, documentation |
| Prompts or workflow | Built `research-63e4088.zip` with `git archive` of `main` at `63e4088`, copied the committed PDF, and wrote the Zenodo field values (plain-text description, keywords, related identifier). The researcher filled in the form and published the record. After the researcher gave the DOI, checked the public record page and recorded the DOI in `metadata.yaml`, `research-log.md`, `README.md`, `papers/hypercube-gray-codes/README.md`, `CHANGELOG.md` and `CITATION.cff`. |
| Human modifications | The researcher chose the final form values and published the record. |
| Verification performed | `cmp` of the uploaded PDF with the committed PDF at `63e4088`; Zenodo record page read on 2026-12-08; `scripts/verify --metadata-only` (errors: 0). |
| Known limitations | The concept DOI (all versions) was not shown on the record page and is not recorded. |

<a id="ai-17"></a>
## AI-17: attempt on the evenness of the number of top-tier orbits

| Field | Value |
|---|---|
| Result(s) affected | None (open question in `metadata.yaml`; attempt record and experiment added) |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-08 |
| Purpose | The researcher asked for a meaningful, checkable next advance, chose an attempt to prove that O_max(n) is even for all n ≥ 5, and asked for the outcome to be reported whether or not a proof was found. After the first attempt, the researcher chose one more attempt on the palindromic-path terms. |
| Nature of contribution | literature search, mathematical reformulation, programs and computations, write-up of the attempt |
| Prompts or workflow | Web search for prior results on parity or symmetry classes of hypercube Hamiltonian cycles (OEIS A091299, arXiv:2610.11941, arXiv:2110.07286, the Chebiryak–Kroening classification; nothing relevant found). Wrote `toptier.py` (enumeration of the classes of maximal dihedral pairs and of G(h, s), canonical forms, search for pairing symmetries, Pósa-rotation exchange graph), derived the class-by-class reformulation and the parity identity, and wrote the attempt record. Second attempt: added the `reversal` and `switch` modes, tested a block-swap operation in a scratch script (not kept), derived the reduction of point 7 of the record, and corrected two values in the first version. |
| Human modifications | None yet; the record awaits the researcher's review in the pull request. |
| Verification performed | The program reproduces O_max(5..7) = 2, 20, 1326 both by the Burnside sum and by distinct canonical forms, every constructed cycle is checked to be a Hamiltonian cycle of Q_n, and the exchange-graph degree formula is asserted for every path. The reformulation and the identity were checked numerically in every class for n = 5, 6, 7. The new modes leave the earlier outputs unchanged (re-run and compared for n = 5, 6), every re-closed cycle of the `switch` mode is checked to be a Hamiltonian cycle, and the reversal-fixed counts of the `reversal` mode agree with the `exchange` mode. The proofs in the attempt record have not been checked by anyone else. |
| Known limitations | No proof of the target. The freeness of the action of N_s in the identity is checked by computation only (n ≤ 7). The Thomason reference was checked against a bibliography entry, not the original paper. |

## AI-18: third attempt on top-tier evenness; parity theorem for Hamiltonian paths

| Field | Value |
|---|---|
| Result(s) affected | None in `metadata.yaml` (open question text extended). Attempt record: points 8–11, Lemma A, Theorem T (proof drafts). |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-08 |
| Purpose | The researcher asked to continue the attempt of AI-17 "with even more effort". |
| Nature of contribution | mathematical statements and proofs (fixed-edge formula, E² = 0 for quotient Laplacians, Lemma A, Theorem T and its proof, the consequence for classes with free action), the conjecture that preceded Theorem T, programs and computations, literature search, write-up |
| Prompts or workflow | Scratch computations on the quotients Q_n/D (n ≤ 13) led to the observation E² = 0 and to the conjecture; it was tested exhaustively for K ≤ 6 and on random instances, proved for low rank via the Amitsur–Levitzki identity, and then in general via the spanning-tree formula after several approaches failed (deletion identities, bordered Amitsur–Levitzki, a test showing that the principal-minor function is not affine on the kernel). `parity.py` and `quotient.py` were written from the scratch scripts and re-run to produce the committed outputs. |
| Human modifications | None yet; the record awaits the researcher's review in the pull request. |
| Verification performed | Every step of the proof of Theorem T that has a finite check was tested: the tree formula against direct counts (200 random graphs), the reduced formula against direct counts (random L with L² = 0, K = 8, 10), the degree bound (K ≤ 18), and the two residual cases by exhaustion (420 and 60480 matrices). The fixed-edge formula reproduces O_max(5..9). The theorem itself was tested before the proof on all L with L² = 0 for K ≤ 6 and on random instances up to K = 14 (scratch scripts, not kept). No person has checked the proofs. |
| Known limitations | The target (evenness for all n) is not proved. Theorem T has not been reviewed and depends on a computation for K = 8. The enumeration of groups D in `quotient.py` is not proved complete. The novelty of Theorem T is unassessed (four web queries). The Amitsur–Levitzki paper and the two related papers named in the record were not read; only the bibliographic data of the first was checked. |

## AI-19: fourth attempt on top-tier evenness; correction, reduction to the odd part

| Field | Value |
|---|---|
| Result(s) affected | None in `metadata.yaml` (open question text extended). Attempt record: point 11 (hypothesis added), points 12, 13, Conjecture F. |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-08 |
| Purpose | The researcher asked to "continue and complete" the attempt of AI-18. |
| Nature of contribution | detection and correction of a gap in point 11 of AI-18 (missing hypothesis); mathematical statement and proof draft (point 13); a conjecture (Conjecture F); programs and computations; write-up |
| Prompts or workflow | Scratch computations of path counts modulo powers of 2 on random graphs and on the quotients; the reduction to the odd part was derived from the free action of the normalizer on vertex paths; while testing it, the stabilizer computation showed elements of N(D) that exchange the reflection classes, which exposed the gap in point 11. `oddpart.py` and `fixedpairs.py` were written from the scratch scripts and re-run to produce the committed outputs. |
| Human modifications | None yet; the record awaits the researcher's review in the pull request. |
| Verification performed | `oddpart.py check`: for n = 6, …, 9 the totals T and T_odd vanish modulo 2|W_2| in all 20 classes, and the class counts are even wherever a criterion claims it (the counts are known from `quotient_counts_n*.txt`). `fixedpairs.py`: Conjecture F on 1400 sampled graphs (K = 10, 12, 14), with counterexamples for K = 8. No person has checked the proof of point 13. |
| Known limitations | The target is not proved. Point 13 depends on point 8 and Theorem T (unreviewed). The criteria are evaluated class by class from computed normalizers; nothing is proved for general n. Conjecture F has no proof and its analogue for groups of order 4 or 8 was not tested. Some scratch observations (2-adic valuations of path counts in product graphs and in graphs of low rank) were not reproduced in the repository and are not recorded as results. |

## AI-20: follow-up on top-tier evenness; literature check, refutation of Conjecture F as stated

| Field | Value |
|---|---|
| Result(s) affected | None in `metadata.yaml` (open question text adjusted). Attempt record: points 14–19, Conjecture F marked as refuted in its first form, Conjecture F\* and the 2-group form. |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread), with web search |
| Date(s) of use | 2026-12-08 |
| Purpose | The researcher asked to check recent progress in the area and to invent new ideas to continue. |
| Nature of contribution | literature search; counterexample to the AI system's own Conjecture F (AI-19) and a corrected conjecture; a conjecture for 2-groups; an identity with proof (point 17); programs and computations; list of approaches; write-up |
| Prompts or workflow | Web searches and automated summaries of arXiv pages; scratch tests of three ideas (2-group form on Cayley graphs and perturbations, splitting the tree formula into orbits, automorphisms of Γ_odd). The split test exposed failures for K = 10 with 6 fixed vertices, which the earlier sampling had not covered; this was followed up with further samples by number of moved vertices. `groupform.py`, `split.py`, `hidden.py` were written from the scratch scripts and re-run to produce the committed outputs. |
| Human modifications | None yet; the record awaits the researcher's review in the pull request. |
| Verification performed | The 10-vertex counterexample was recounted by an independent depth-first search (42 paths; L² ≡ 0 and the automorphism checked). `split.py` asserts the tree formula against the direct count for every pair. The identity for I_4 was checked on 168 pairs of 8-vertex graphs by listing spanning trees (scratch script, not kept in the repository). The earlier outputs `fixedpairs.txt` and the scratch results were reproduced by the committed programs. No person has checked point 17. |
| Known limitations | The papers were not read; statements attributed to arXiv:1301.7250 and arXiv:2512.08600 come from automated summaries. All conjectures rest on samples of graphs with at most 16 vertices, drawn from one generator (invariant self-orthogonal codes) or from Cayley graphs; the right hypothesis on the moved vertices for the 2-group form is unknown. The target is not proved. |

## AI-21: check and recording of a computation-free proof of Theorem T

| Field | Value |
|---|---|
| Result(s) affected | None in `metadata.yaml`. Attempt record: proof of Theorem T (steps (v), (vi), remark), section "Revision of the proof of Theorem T". |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-08 |
| Purpose | The researcher supplied a review of the attempt record that proposed two arguments removing the computational cases (K, rank) = (6, 3) and (8, 4) from the proof of Theorem T. |
| Nature of contribution | verification of the two proposed arguments; write-up; one additional remark with proof (rank K/2, odd rank: degree at most (ρ−3)/2); changes to `parity.py` and regenerated outputs |
| Prompts or workflow | The system compared the review's arguments with the written proof, supplied the missing details (im L = im U, ker L = ker Uᵀ; zero diagonal after the congruence; the inequality for all even K ≥ 8; weight distribution of the self-dual code of length 6), tightened the assertion in `parity.py steps`, added a twin-pair count to `parity.py small`, and rewrote steps (v) and (vi). |
| Human modifications | The two arguments (common kernel vector; twin pairs) are the researcher's, from the review the researcher supplied; they do not come from this system. The review did not name its author; asked on 2026-12-08 who wrote it and whether an AI system was used in preparing it, the researcher answered: "I wrote it." This system's part is the check, the write-up and the remark on odd rank K/2. |
| Verification performed | Line-by-line check of both arguments. `parity.py steps`: improved degree bounds asserted on 411 sampled matrices with 1 ∈ im L (K = 6, 8, 10, 12, 14, 18), no violation; reduced formula against a direct count for K = 6, 8, 10. `parity.py small`: no odd count among 420 (K = 6) and 60480 (K = 8) matrices; three twin pairs in all 420. `scripts/verify --metadata-only`. No person has checked the revised proof. |
| Known limitations | The proof of Theorem T remains an unreviewed draft; its novelty is not assessed. The target of the attempt is not proved. |

## AI-22: reproduction and extension of the exhaustive searches for Conjecture F\*; literature checks

| Field | Value |
|---|---|
| Result(s) affected | None in `metadata.yaml`. Attempt record: points 20–22. |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread), with web search |
| Date(s) of use | 2026-12-08 |
| Purpose | The researcher reported exhaustive searches for counterexamples to Conjecture F\* (own program) and a literature search, and named the searches for 11 and 12 vertices as the next computational target. |
| Nature of contribution | independent reproduction of the researcher's computation by a second program with a different method; extension to further cases; checks of the cited literature; one derived remark (scope of Theorem T against the classical parity theorems) and a direct proof of a formula from the literature; write-up |
| Prompts or workflow | The system wrote `exhaust.c` (row-by-row enumeration through linear systems, full re-test of each graph, subset dynamic program), compared its two modes on the cases (8, 6) and (9, 6), compared its counts with the researcher's, and ran all cases with K ≤ 10, the cases with at least 4 moved vertices for K = 11 and with at least 6 for K = 12. Web searches and automated summaries were used for the literature. |
| Human modifications | The searches of point 20, the literature list and the division into two lines of work are the researcher's. The researcher's program is not in the repository (the text received was incomplete). |
| Verification performed | Agreement of `exhaust.c` with the researcher's reported counts in the four cases (graphs with L² = 0, pairs, nonzero counts); agreement of the modes `rows` and `brute`; the partial runs for (10, 8) and (10, 6) in 4 and 3 parts sum to the single-run numbers; every enumerated graph is re-tested for symmetry, invariance and L² = 0. `scripts/verify --metadata-only`. |
| Known limitations | The cases added here (K = 11, 12; 2 and 4 moved vertices for K ≤ 10; brute-force mode only for K ≤ 9) rest on one program. Literature: Berman (1986) and Cameron–Edmonds (1999) are quoted from slides through an automated summary, and the papers were not read; the bibliographic data of Berman's paper are incomplete. Conjecture F\* is not proved. |

<a id="ai-23"></a>
## AI-23: modulo 4 form of the minor-product identity for Conjecture F\*; partial reduction

| Field | Value |
|---|---|
| Result(s) affected | None in `metadata.yaml`. Attempt record `attempts/2026-12-31-conjecture-f-star-mod4.md`. |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-5 (as reported to the system in its session). For the second part (section 10 of the record) the session reported both claude-opus-5-5 and a switch to claude-opus-5-6; which one produced that part is not known. |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-22 (first exploration, interrupted), 2026-12-31 |
| Purpose | The researcher asked to try to prove Conjecture F\* in general and, on 2026-12-31, chose to start from a modulo 4 version of the minor-product identity found by the literature search for Theorem T. |
| Nature of contribution | proof ideas and proofs (Lemma 1 and its corollary, Lemmas 2–5, Theorem 6, Corollary 7, Proposition 8; in a second part the same day Lemma 9, Corollary 10 and the reformulation (10.2) of the case K = 2 rank L); computation; exposition |
| Prompts or workflow | The system derived the integer form of the identity, tested candidate decompositions numerically, proved the pieces that held, reused the counting lemma and the Plücker/Cauchy–Binet steps of the derivation in pull request 24 (restated with proofs), and wrote programs that assert each step on exhaustive lists and random samples. |
| Human modifications | None. The choice of route is the researcher's. The researcher reviewed pull request 26 on 2027-01-01 and requested no change (research log, entry of 2027-01-01). |
| Verification performed | `fstar_mod4.py`, `oddk.py`, `betacheck.py`, `zcount.py`: all assertions passed on the inputs listed in the experiment README (65,283 pairs (u, v)); second part: `lift_k2r.py`, `lowrank.py`, `quotient_involutions.py`, all assertions passed (README). Until 2026-12-31 no person had checked the proofs. On 2027-01-01 the researcher reviewed pull request 26 and wrote that they were satisfied; how closely the proofs were checked is not stated (research log, entry of 2027-01-01). `scripts/verify --metadata-only`. |
| Known limitations | Conjecture F\* is not proved: the case K = 2 rank L, the case K ≡ 3 (mod 8) and the case of 8 moved vertices (except at low rank, Corollary 10) remain open; statement (10.2) is only observed. The proofs are drafts without a recorded line-by-line check by a person, and they depend on two steps of the unreviewed derivation in pull request 24, restated here. Novelty is not assessed. Nothing is formalized. |

<a id="ai-24"></a>
## AI-24: re-check of the modulo 4 reduction; order-of-vertices identity; Conjecture F\* for K ≡ 1 (mod 4)

| Field | Value |
|---|---|
| Result(s) affected | None in `metadata.yaml`. Attempt record `attempts/2026-12-31-conjecture-f-star-mod4.md`, sections 11 to 14 and two added notes in section 6. |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-31 |
| Purpose | The researcher asked to continue all open cases of the attempt on Conjecture F\* and, before that, to rethink all of it. |
| Nature of contribution | re-check of the proofs of sections 1 to 10 (one unmentioned case found and noted); proof ideas and proofs (Lemma H′, Lemma H, Theorem H, Corollary 11, equation (12.1), Lemma 12.2, Theorem 12.3, Lemma 12.4, Remark 12.5, equations (13.1), (13.2), Lemma 13.3); observations (12.6), (12.7), (13.4); computation; exposition |
| Prompts or workflow | The system re-derived each proof of the record, then looked for a route that avoids integer lifts: counting Hamiltonian paths by the order of a moved vertex and its image, and a parity identity for that count with two minors. It translated the resulting sum into statements about self-dual codes, tested each step numerically before and after proving it, and wrote programs that assert each step on random samples. Several routes to the remaining statement (12.6) were tried and abandoned (section 14 of the record). A full transcript is not retained in the repository. |
| Human modifications | None. The researcher reviewed pull request 26 on 2027-01-01 and requested no change (research log, entry of 2027-01-01). |
| Verification performed | `theta_order.py`, `odd_graph_theta.py`, `selfdual_theta.py`, `even_graph_theta.py`: all assertions passed on the inputs listed in the experiment README; `theta_direct.py`, `extremal_types.py` and `even_tau_split.py` only report counts (observations (12.6), (12.7), (13.4)). Until 2026-12-31 no person had checked the proofs. On 2027-01-01 the researcher reviewed pull request 26 and wrote that they were satisfied; how closely the proofs were checked is not stated (research log, entry of 2027-01-01). `scripts/verify --metadata-only`. |
| Known limitations | Conjecture F\* is not proved: K = 2 rank L (all hypercube quotient classes) and odd K ≡ 3 (mod 4) with K = 2 rank L + 1 remain open; (12.6), (12.7) and (13.4) are observations on random samples only. Two programs written during the work had errors that were found by failing assertions or by implausible output and corrected before the recorded runs (an enumeration that counted subcodes more than once; a sampling error in `extremal_types.py`). The exploratory programs behind the routes listed as tried were not kept. The proofs are drafts without a recorded line-by-line check by a person. Novelty is not assessed. Nothing is formalized. |

<a id="ai-25"></a>
## AI-25: Conjecture F\* for K = 2 rank L: the split by the involution, and a proof for K ≡ 2 (mod 4)

| Field | Value |
|---|---|
| Result(s) affected | None in `metadata.yaml`. Attempt record `attempts/2026-12-31-conjecture-f-star-mod4.md`: sections 15 and 16, the fourth outcome paragraph, and dated notes in sections 5, 6, 9, 13 and 14. |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-31 |
| Purpose | The researcher's request to continue all open cases of the attempt on Conjecture F\* was taken up for the case K = 2 rank L. The choice to try the four parts of observation (13.4) one at a time was made within the AI workflow; it was not a specific instruction of the researcher. |
| Nature of contribution | proof ideas and proofs (relation (T3), Proposition 15.1, Lemma 15.2, Lemma 15.3, Theorem 15.4, Corollary 15.5, Remark 15.6, Lemma 15.7, Theorem 15.8, Corollary 15.9, Proposition 15.10); observation (15.11); computation; exposition |
| Prompts or workflow | The system split the sum Θ of the third part by the involution, found the factorisation of the invariant terms through the pair matrix by row and column operations, and proved that the factor depending on the pair matrix vanishes for an odd number of moved pairs by extending the row space of the pair matrix to a self-dual code. While testing the remaining parts it computed the related count \|X\| without any automorphism, found it divisible by 4 from K = 10 on in all samples, and then looked for a proof: additivity of the count in the bilinear form, reduction to coordinate forms, and a determinant identity for complementary bases, first observed on small matrices and then proved by a Laplace expansion. Each step was tested numerically before and after proving it, and programs asserting each step were written. Routes for even K/2 were considered and abandoned (section 15 of the record). A full transcript is not retained in the repository. |
| Human modifications | None. The researcher reviewed pull request 26 on 2027-01-01 and requested no change (research log, entry of 2027-01-01). |
| Verification performed | `inv_split.py`, `pair_phi.py`, `closed_count.py`, `quotient_pair_rank.py`, `comp_bases.py`, `x_forms.py`, `x_nosym.py`: all assertions passed on the inputs listed in the experiment README; `g_nosym.py` and the mode `nosym` of `fstar_mod4.py` only report counts. The numbers quoted in the record were recomputed by script from the recorded outputs, and a sample of the commands listed in the README was rerun and reproduced the recorded output. The outputs of `quotient_involutions.py` for n = 7 to 11 were reproduced unchanged after its reorganisation. Until 2026-12-31 no person had checked the proofs. On 2027-01-01 the researcher reviewed pull request 26 and wrote that they were satisfied; how closely the proofs were checked is not stated (research log, entry of 2027-01-01). `scripts/verify --metadata-only`. |
| Known limitations | Conjecture F\* is not proved. K = 2 rank L with K ≡ 0 (mod 4), which contains every open class of the hypercube question, remains open; so do exactly 8 moved vertices for K = 2 rank L, and the cases left open in AI-24 for odd K. Corollary 15.9 depends on Theorem 6 of the same record (AI-23), a draft of the same standing. Observation (15.11) rests on random samples and a few named codes. For an even number of moved pairs with a pair matrix of rank m/2, and for the two parts over index sets that are not invariant, no proof was found. Two errors in the first version of `x_forms.py` were found by failing assertions and corrected before the recorded runs (an assertion stated for a rank where the lemma does not apply; a wrong lookup of the coefficient vector of a codeword). Background runs were lost twice when the container was restored and were repeated. The exploratory programs behind the routes listed as tried were not kept. The identity of Lemma 15.7 may be known; no literature search was made for section 15. The proofs are drafts without a recorded line-by-line check by a person. Nothing is formalized. |

<a id="ai-26"></a>
## AI-26: Conjecture F\* for K = 2 rank L with K ≡ 0 (mod 4), and for K ≡ 3 (mod 4): the triple intersection form

| Field | Value |
|---|---|
| Result(s) affected | None in `metadata.yaml`. Attempt record `attempts/2027-01-01-conjecture-f-star-triple-form.md`; dated notes in `attempts/2026-12-31-conjecture-f-star-mod4.md` (head, after observations (12.6) and (15.11), section 16), in `attempts/README.md` and in `conjectures.md` of the project `symmetric-hamiltonian-paths-mod4`. |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2027-01-01 |
| Purpose | On 2027-01-01 the researcher accepted the offer of another attempt at the open hypercube case of Conjecture F\* ("Yes do it"): K = 2 rank L with K ≡ 0 (mod 4), where by Proposition 15.10 of the record of 2026-12-31 the target is the evenness of the numbers of observation (15.11). The choice of the method was made within the AI workflow. |
| Nature of contribution | proof ideas and proofs (Theorem 1, Corollaries 2 and 3, Lemmas 4 to 11 of the record); computation, including a complete enumeration of the self-dual codes of length 12; exposition |
| Prompts or workflow | The system reduced the five kinds of intersection numbers to counts of minimal words of weight ρ = K/2 with point conditions and bracket conditions (parity form of the brackets, Cauchy–Binet), computed for which configurations these counts are odd at ρ = 4, and computed the algebraic degree of the indicator function of the minimal words of weight ρ on random codes, which was ρ/2 − 2 in all samples. It then found the explanation: these words are the words c for which the alternating form (a, b) ↦ \|a ∩ b ∩ c\| mod 2 has the largest possible rank, and the indicator is a quotient of Pfaffians. The bracket conditions were expressed by the same forms bordered by two functionals. Each lemma was tested numerically before and after it was written down; the proofs were then re-derived in writing and the record re-read against the statements of the earlier records that it cites. The programs were rewritten for the repository, and every recorded run was repeated once and reproduced the outputs byte for byte. A full transcript is not retained in the repository. |
| Human modifications | None. |
| Verification performed | `sdcode.py` (self-test), `five_types.py`, `triple_form.py`, `bordered.py`, `chain.py`: all assertions passed on the inputs listed in the experiment README (random and named self-dual codes with ρ = 6, 8, 10, 12, and ρ = 4 for the reductions). `exhaustive12.py`: the 75,735 self-dual codes of length 12 were enumerated (the count agrees with the classical formula, and 2,000 codes built in another way were found in the list), and Theorem 1 and the evenness of Θ were asserted for every code, which verifies them for ρ = 6 independently of the written proof. The numbers quoted in the record were recomputed by script from the recorded outputs. No person has checked the proofs. `scripts/verify --metadata-only`. |
| Known limitations | Conjecture F\* is not proved in general: the case of exactly 8 moved vertices with K = 2 rank L and K ≥ 14 remains open, and for K = 8 only the exhaustive search exists. The proofs are drafts that no person has checked, and nothing is formalized. For ρ ≥ 8 the computational checks are samples. Corollary 2 depends on Proposition 15.10, Remark 15.6 and Theorem 6, and Corollary 3 on Lemma 12.4, equation (12.1) and Theorem H, of the record of 2026-12-31, drafts of the same standing (Theorem 6 and Theorem H are covered by Lean proofs in `symmetric-hamiltonian-paths-mod4`; Proposition 15.10 and Lemma 12.4 are not formalized, and equation (12.1) and Remark 15.6 only in the forms used there). The consequence for the hypercube question (n = 11, 12 and half of the open classes of n = 13) is stated conditionally only: it rests in addition on points 1 to 13 of the record of 2026-12-08, which are unreviewed drafts, and no result about O_max(n) or a(n) is recorded. A first version of one step (type B) was wrong and was corrected after a computed parity contradicted it (section 5 of the record). The exploratory programs written before the recorded ones were not kept. Novelty is not assessed and no literature search was made for this record. |
