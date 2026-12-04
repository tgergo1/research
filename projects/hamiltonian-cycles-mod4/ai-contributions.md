# AI contributions

Record of material contributions by AI systems to this project, as required by
[`AI_POLICY.md`](../../AI_POLICY.md). Use the entry format in
[`templates/ai-contribution.md`](../../templates/ai-contribution.md), one entry per
contribution, with anchors `ai-1`, `ai-2`, ... referenced from `metadata.yaml`.

AI involvement in this project is **material**: the statements, the proofs, the computations,
the Lean development and the first drafts of all texts were produced by an AI system at the
researcher's request. The researcher posed the questions, chose the direction and decided
what to keep. On 2026-12-03 the researcher reviewed the statement correspondence in the form
recorded in [`verification.md`](verification.md) and under AI-6 below. On the same day the
researcher reported that they had checked the written proofs and found no issues, without
notes per proof (`verification.md`, AI-8). Each entry describes the state at
its date.

The entries below were written by the AI system itself on 2026-12-03. The model identifier is
given as "not available": the sessions did not record which model served each of them, and an
identifier is not guessed here. The researcher can add it from the account's records.

<a id="ai-1"></a>
## AI-1: Theorem R1 and its consequences (statement, proofs, computation)

| Field | Value |
|---|---|
| Result(s) affected | R1, R4, R5, R6, R7, R8, R9, K1 |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-02 |
| Purpose | Asked by the researcher to find something new about Hamiltonian cycles after surveying recent public repositories of AI-assisted mathematics (prompt quoted in `problem.md`). |
| Nature of contribution | conjecture (from computation), proof idea, proof, computation |
| Prompts or workflow | The system read the repositories named in the prompt, computed the numbers of Hamiltonian cycles through three-edge paths for all small cubic bipartite graphs, observed that their parity is constant in each graph, and proved it (Lemma R4, Theorem R1), with the corollaries and Proposition R9. It also recorded the unproved pattern K1. The conversation is kept in the researcher's project thread and is not part of this repository. |
| Human modifications | None recorded. |
| Verification performed | Lean proofs of R4 and R1 (AI-3); exhaustive computation for n ≤ 24 (`experiments/2026-12-02-exhaustive-checks/`), reproduced on 2026-12-03. The written proofs were not yet checked line by line by the researcher. |
| Known limitations | The proofs in `proof.md` are AI-written. R8 is a known lemma whose original source was not seen. The hypothesis of R7 rests on a manuscript that was not verified. |

<a id="ai-2"></a>
## AI-2: the formula modulo 4 and pairs of vertices (proofs)

| Field | Value |
|---|---|
| Result(s) affected | R2, R3, R10, R11, R12, R13, R14, R15, R16 |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-02 |
| Purpose | Asked by the researcher to prove the formula modulo 4 that the computations of AI-1 had shown, and to formalize it (prompt quoted in `problem.md`). |
| Nature of contribution | proof idea, proof, computation |
| Prompts or workflow | The system introduced the reduction at an edge, proved Lemmas R10 to R13 and Theorem R2 by induction, and obtained Lemma R15 and Theorem R3 by the same method. Each step of the two inductions was checked by a program on all graphs with n ≤ 22. The conversation is kept in the researcher's project thread. |
| Human modifications | None recorded. |
| Verification performed | Lean proofs (AI-3) of R2, R3, R11, R14, R15, R16 and of R10 in the form described in `results.md`; exhaustive computation for n ≤ 22, reproduced on 2026-12-03. The written proofs were not yet checked line by line by the researcher. |
| Known limitations | R12 and R13 have no Lean statement of their own. R10 is formalized for S = ∅ on induced subgraphs, not for a general edge set S. |

<a id="ai-3"></a>
## AI-3: Lean formalization

| Field | Value |
|---|---|
| Result(s) affected | R1 to R7, R9 to R11, R14 to R16 (complete Lean proofs); R8, R12, R13 (partial) |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-02, 2026-12-03 |
| Purpose | Formalize the results in Lean 4 with Mathlib; on 2026-12-03, port the development to the toolchain of this repository. |
| Nature of contribution | formalization |
| Prompts or workflow | The system wrote all definitions, statements and proofs of the twelve Lean modules (about 8,100 lines), first with Lean 4.33.1 in the repository `tgergo1/hamiltonian-cycle-in-polynomial-time` (pull request 2), then ported them to Lean 4.36.0 and Mathlib v4.36.0 here. It chose the encodings (cycles as lists on a vertex subset; matchings as involutions). |
| Human modifications | None recorded. |
| Verification performed | `scripts/verify` passes (build, source scan, axiom audit, kernel replay); the report is in `verification.md`. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used. |
| Known limitations | Compilation does not establish that the formal statements say what `results.md` says. The definitions and statements were written by the AI system; the researcher's review of the correspondence is pending (draft in `verification.md`). Non-vacuity of the hypotheses is not witnessed by a Lean theorem. |

<a id="ai-4"></a>
## AI-4: literature search and reference check

| Field | Value |
|---|---|
| Result(s) affected | all (novelty assessment and attribution) |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) with web search and page reading |
| Date(s) of use | 2026-12-02, 2026-12-03 |
| Purpose | Search for prior statements of the results; check each reference against its source. |
| Nature of contribution | literature lead |
| Prompts or workflow | Web searches and reading of the papers found (2026-12-02); bibliographic check of each reference on publisher, arXiv and library pages (2026-12-03). The record is in `background.md`. |
| Human modifications | None recorded. |
| Verification performed | The six entries of `references.bib` added for this project were checked against the source pages named in that file. |
| Known limitations | The search queries of 2026-12-02 were not retained. No review database was used. Several classical references were seen only in reference lists of other papers (`background.md`). Summaries of the content of the papers read are AI-written and were not checked by the researcher. |

<a id="ai-5"></a>
## AI-5: exposition

| Field | Value |
|---|---|
| Result(s) affected | all (documentation and manuscript) |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-03 |
| Purpose | Write the project documentation of this directory and the manuscript draft in `papers/hamiltonian-cycles-mod4/`. |
| Nature of contribution | exposition |
| Prompts or workflow | The system wrote all files of this project directory from the research note of 2026-12-02 and drafted the manuscript. |
| Human modifications | None recorded. |
| Verification performed | `scripts/verify` validates `metadata.yaml`. The texts were not yet reviewed by the researcher. |
| Known limitations | The draft of the statement correspondence in `verification.md` is AI-written and is not a recorded review. |

<a id="ai-6"></a>
## AI-6: record of the statement review

| Field | Value |
|---|---|
| Result(s) affected | R1, R2, R3, R4, R5, R6, R11, R15 (raised to `FORMALLY_VERIFIED`); the notes of R7, R9, R10, R14, R16 |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-03 |
| Purpose | Write out the researcher's statement review in `metadata.yaml` and `verification.md`, and decide which results the review allows to raise. |
| Nature of contribution | exposition; preparation of the record of a review made by the researcher |
| Prompts or workflow | The researcher read the correspondence that the system had prepared (AI-3, AI-5) and stated agreement with it ("I agree"; then "Yes, I read it and agree" to the question whether to record the review and mark the results formally verified). The system then wrote the `statement_review` entries, taking their wording from the accepted correspondence, from `results.md` and from the Lean statements printed by `scripts/audit`, wrote the verification reports, and applied the rule stated in `verification.md` to decide which results are raised. |
| Human modifications | None recorded. |
| Verification performed | `scripts/verify` passes with the recorded reviews and fingerprints (output in `verification.md`). The researcher confirmed the review before the record was written and the change was proposed in a pull request. |
| Known limitations | The review itself is the researcher's, but its written form is not: the correspondence and the wording of every `statement_review` entry were written by the AI system that also wrote the Lean code. The researcher has not edited these entries. The choice of which results to raise was made by the AI system under the rule "when in doubt, the weaker status" and can be revised by the researcher. |

## AI-7: status correction

| Field | Value |
|---|---|
| Result(s) affected | R7, R9, R10, R12, R13, R14, R16 (lowered to `EXPLORATORY`) |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-03 |
| Purpose | Review of the repository's new content, and correction of statuses that claimed more than the recorded evidence. |
| Nature of contribution | review; metadata correction |
| Prompts or workflow | The system reviewed the project against `METHODOLOGY.md` and reported that `FORMALIZATION_IN_PROGRESS` presupposes a proof candidate, which requires the researcher's check of the written proof. The researcher asked for the reported points to be fixed ("Fix these"); the system lowered the statuses, updated the comment at the top of `metadata.yaml` and wrote the research-log entry. |
| Human modifications | None recorded. |
| Verification performed | Not run locally (no Mathlib build in the session); `scripts/verify` runs in the pull request's CI. No statement, Lean file or fingerprint changed. |
| Known limitations | None beyond those of the earlier entries. |

## AI-8: record of the check of the written proofs; definitions fingerprints

| Field | Value |
|---|---|
| Result(s) affected | R7, R9, R10, R12, R13, R14, R16 (raised to `FORMALIZATION_IN_PROGRESS`); R1 to R6, R11, R15 (definitions fingerprints added) |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-03 |
| Purpose | Write out the researcher's check of `proof.md`, raise the statuses it allows, and record the definitions fingerprints of the reviewed declarations. |
| Nature of contribution | exposition; metadata update |
| Prompts or workflow | The researcher reported in the project chat that they had checked the written proofs and had no notes (quoted verbatim in `verification.md`, "Check of the written proofs, 2026-12-03"); the project's coordinator relayed these messages and asked for the check to be recorded and for the definitions fingerprints to be added. The system raised the seven results, copied the definitions fingerprints from the output of the audit, and checked with `git diff` that the Lean files had not changed since the statement review. |
| Human modifications | None recorded. |
| Verification performed | `scripts/verify` (output in the counting project's `verification.md`, "Verification reports", same run). |
| Known limitations | The researcher gave no notes per proof. The definitions fingerprints add no review of the definitions; they only detect later changes. |

<a id="ai-9"></a>
## AI-9: update of the manuscript's verification statement and AI declaration

| Field | Value |
|---|---|
| Result(s) affected | none (manuscript `papers/hamiltonian-cycles-mod4/` only) |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-04 |
| Purpose | At the researcher's request, before they deposit the manuscript as a preprint, bring the section "Formal verification and reproducibility" and the declaration on the use of AI up to date with the researcher's check of 2026-12-03. |
| Nature of contribution | exposition |
| Prompts or workflow | The system rewrote the two passages from the record in `verification.md` ("Check of the written proofs, 2026-12-03"), changed the date line to a preprint of 2026-12-04, rebuilt the PDF and updated the paper's README. No statement, proof or status changed. |
| Human modifications | None recorded. |
| Verification performed | The manuscript builds (`make`, `make arxiv`); the `Papers` workflow checks that the committed PDF matches the source. |
| Known limitations | The declaration is written in the author's name by the AI system; it states only what `verification.md` records. |

<a id="ai-10"></a>
## AI-10: record of the Zenodo preprint

| Field | Value |
|---|---|
| Result(s) affected | R1 to R16, K1 (`publication` only) |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-04 |
| Purpose | Record the preprint that the researcher published on Zenodo. |
| Nature of contribution | metadata update; exposition |
| Prompts or workflow | The researcher reported that the record was published; the system read the public record page, compared the MD5 checksum of its PDF with the committed PDF, and wrote the publication fields, the research log entry and the README entries. |
| Human modifications | None recorded. |
| Verification performed | `scripts/verify --metadata-only`; CI on the pull request. |
| Known limitations | The record page was read through a web-fetching tool, not by a person. |
