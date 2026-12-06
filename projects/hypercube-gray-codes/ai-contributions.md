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
