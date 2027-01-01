# AI contributions

Record of material contributions by AI systems to this project, as required by
[`AI_POLICY.md`](../../AI_POLICY.md). Use the entry format in
[`templates/ai-contribution.md`](../../templates/ai-contribution.md), one entry per
contribution, with anchors `ai-1`, `ai-2`, ... referenced from `metadata.yaml`.

The results of this project were obtained in the project `hypercube-gray-codes` before this
project was created. The entries below summarize the contributions that concern R1 and R2
and refer to the original records in
[`../hypercube-gray-codes/ai-contributions.md`](../hypercube-gray-codes/ai-contributions.md).

<a id="ai-1"></a>
## AI-1: statement and first proof of R1; statement and proof of R2

| Field | Value |
|---|---|
| Result(s) affected | R1, R2 |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-08 |
| Purpose | In the project `hypercube-gray-codes` the researcher asked to continue an attempt on the parity of the number of top-tier orbits of Hamiltonian cycles of the hypercube. |
| Nature of contribution | conjecture, proof idea, proof, computation, literature lead, exposition |
| Prompts or workflow | Computations on quotients of the hypercube led to the observation that the Laplacian of the odd part of a quotient squares to zero over F_2 and to the conjecture that became R1. It was tested exhaustively for K ≤ 6 and on random instances, proved first for low rank through the Amitsur–Levitzki identity (R2), and then in general through a spanning-tree formula, with two cases, (K, rank) = (6, 3) and (8, 4), settled by enumeration. Original record: AI-18 of `hypercube-gray-codes`. |
| Human modifications | None at that stage. |
| Verification performed | Each step with a finite check was tested by `parity.py` (tree formula, reduced formula, degree bound, the two cases by exhaustion). No person had checked the proofs. |
| Known limitations | Proof drafts. Novelty unassessed. The Amitsur–Levitzki paper was not read; the theorem is quoted in its standard form. |

<a id="ai-2"></a>
## AI-2: check and write-up of the researcher's arguments; remark on odd rank K/2

| Field | Value |
|---|---|
| Result(s) affected | R1 |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-08 |
| Purpose | The researcher supplied two arguments that remove the computational cases from the proof of R1 (a common kernel vector improving the degree bound; twin pairs for rank 3 on 6 vertices). |
| Nature of contribution | verification of the researcher's arguments, exposition, one additional remark with proof (rank K/2 with odd rank), computation |
| Prompts or workflow | The system compared the arguments with the written proof, supplied details, rewrote steps (v) and (vi), and tightened the assertions in `parity.py`. Original record: AI-21 of `hypercube-gray-codes`. |
| Human modifications | The two arguments are the researcher's. |
| Verification performed | Line-by-line check; improved degree bounds asserted on 411 sampled matrices; three twin pairs in all 420 graphs of the case (6, 3). No person has checked the revised proof as a whole. |
| Known limitations | The proof of R1 remains an unreviewed draft. |

<a id="ai-3"></a>
## AI-3: creation of this project; scope of R1 against the classical theorems

| Field | Value |
|---|---|
| Result(s) affected | R1, R2 (records only) |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread), with web search |
| Date(s) of use | 2026-12-08 |
| Purpose | The researcher decided to set up "Theorem T" as a project of its own after the hypercube attempt record was merged. |
| Nature of contribution | exposition (problem statement, results, self-contained proofs, background), literature lead (the observation that the classical parity theorems cover graphs whose inner vertices have odd degree; original record: AI-22 of `hypercube-gray-codes`) |
| Prompts or workflow | The project was created with `scripts/new-project`; the proofs were copied from the attempt record and made self-contained; the proof of R2 was written out in full (the attempt record had it in condensed form). |
| Human modifications | None yet. |
| Verification performed | `scripts/verify --metadata-only`; bibliographic data of the three entries in `references.bib` checked against the AMS page and the arXiv pages. |
| Known limitations | Statements of Berman, Cameron–Edmonds and Thomason are quoted from slides through an automated summary. No Lean code was written. |

<a id="ai-4"></a>
## AI-4: literature search of 2026-12-31

| Field | Value |
|---|---|
| Result(s) affected | R1, R2 (novelty records) |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-6 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread), with web search, an automated page reader, and access to arXiv and the zbMATH Open interface |
| Date(s) of use | 2026-12-31 |
| Purpose | The researcher chose to finish Theorem T; this part is the search for prior results. |
| Nature of contribution | literature lead (R2 is known; the theorem on orthogonal and involutory matrices as closest prior work to R1), short derivation of R2 from a published determinant identity, reduction of Theorem II.3.3.2 of arXiv:1710.01783 over F_2 to the classical condition, computation, exposition |
| Prompts or workflow | Searches by statement, by method and by citation from Cameron–Edmonds and arXiv:1710.01783; comparison of the hypotheses with those of R1 and R2; script `experiments/2026-12-31-determinant-identity/check.py`. |
| Human modifications | None yet. An automated review (Codex) of the pull request pointed out the misprint for n = 2 in Theorem II.3.2.3. |
| Verification performed | Determinant identity compared with direct counts on 200 random matrices; `scripts/verify --metadata-only`. |
| Known limitations | Most sources were seen only through automated summaries (levels of reading in `background.md`). MathSciNet not consulted. The arguments in `background.md` have not been checked by the researcher. |

<a id="ai-5"></a>
## AI-5: Lean proof of R1

(AI-4 is the literature search of the same day, recorded above.)

| Field | Value |
|---|---|
| Result(s) affected | R1 |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-6 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-31 |
| Purpose | The researcher chose to finish Theorem T; this part is the Lean proof. |
| Nature of contribution | formalization; variant of steps (i) to (iii) of the proof (sets containing v and not u, "next vertex" maps instead of spanning trees); exposition |
| Prompts or workflow | The system read the written proof, chose a variant that avoids the general matrix-tree theorem, wrote the Lean files and compiled them until they were accepted. |
| Human modifications | None. The researcher reviewed the formal statement on 2027-01-01 and accepted it (`verification.md`). |
| Verification performed | `scripts/verify` (see `verification.md`). |
| Known limitations | Steps (i) to (iii) and the twin-pair argument of the written proof are not checked in their written form. |

<a id="ai-6"></a>
## AI-6: deep literature search and alternative proof of R1

| Field | Value |
|---|---|
| Result(s) affected | R1 (novelty record, alternative proof) |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-6 for the coordinating session (as reported to the system in its session); the subordinate sessions were started without a different model being chosen |
| Interface | Claude Code (cloud session, project thread) with four parallel research sessions and one writing session |
| Date(s) of use | 2026-12-31 |
| Purpose | The researcher asked for a deep search on whether R1 is known. |
| Nature of contribution | literature lead (Kliem; Theorems 2 and 3 of Cameron–Edmonds for Cayley graphs), proof (alternative proof of R1 from arXiv:1710.01783, Theorem II.3.2.2), counterexample (analogue over GF(4)), exposition |
| Prompts or workflow | Separate sessions searched the parity theorems, algebra in characteristic 2 and other terminology; one was asked to show that R1 is a corollary of known results without first reading this project. |
| Human modifications | None yet. |
| Verification performed | The alternative proof was read line by line in two further AI passes. Its intermediate identities were tested on random matrices of maximal rank for 5 ≤ K ≤ 10. The GF(4) example is recomputed by `experiments/2026-12-31-determinant-identity/check.py`. |
| Known limitations | No person has checked the alternative proof. Several sources were seen only as automated summaries; Bondy–Halberstam 1986 was not obtained. |
