# AI contributions

Record of material contributions by AI systems to this project, as required by
[`AI_POLICY.md`](../../AI_POLICY.md).

AI involvement in this project is **material**: the mathematics, the Lean development, the
experiments and the first drafts of all texts, including the manuscript, were produced by an
AI system at the researcher's request. The researcher chose the direction and decided what to
keep. The researcher's own check of the written proofs and of the statement correspondence is
not recorded yet.

The entries were written by the AI system itself on 2026-12-03. The model identifier is given
as "not available": the sessions did not record which model served each of them, and an
identifier is not guessed here. The researcher can add it from the account's records.

<a id="ai-1"></a>
## AI-1: the counting result on paper (R1 to R5)

| Field | Value |
|---|---|
| Result(s) affected | R1, R2, R3, R4, R5 |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-02 |
| Purpose | Find new results on Hamiltonian cycles from the recent formalised ETH development (prompt quoted in `problem.md`). |
| Nature of contribution | proof idea, proof, computation, literature lead |
| Prompts or workflow | The system read the `eth/` development, found that its grouping lemma applies to a network whose value is the number of Hamiltonian cycles, proved R1 to R3 and the cost on paper, checked the network numerically, and found the prior work of Wu and Wang. The conversation is kept in the researcher's project thread and is not part of this repository. |
| Human modifications | None recorded. |
| Verification performed | Lean proofs (AI-2); numerical checks in the external repository. The written proofs were not yet checked by the researcher. |
| Known limitations | The running-time statement is known (Wu and Wang). The ETH development has not been reviewed by a person. |

<a id="ai-2"></a>
## AI-2: the Lean development (R1 to R6) and the manuscript

| Field | Value |
|---|---|
| Result(s) affected | R1, R2, R3, R4, R5, R6 |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud sessions in a Claude project) |
| Date(s) of use | 2026-12-02 to 2026-12-03 |
| Purpose | Formalise the result in Lean on top of the `eth/` development ("Go with the lean"), and draft the manuscript. |
| Nature of contribution | formalization, exposition |
| Prompts or workflow | Lean 4.33.1 development in tgergo1/hamiltonian-cycle-in-polynomial-time, `lean/rounds`, merged there in PR #2 (merge commit 27c0831); manuscript drafted in this repository (earlier PR #2 of this repository). |
| Human modifications | None recorded. |
| Verification performed | Lean kernel, standard axioms only; rebuilt on 2026-12-03 (AI-3, `verification.md`). |
| Known limitations | The manuscript overstated the status of the ETH paper and the scope of "no gaps"; corrected on 2026-12-03 (AI-3). |

<a id="ai-3"></a>
## AI-3: entry into this repository, port to Lean 4.36, corrections of the manuscript

| Field | Value |
|---|---|
| Result(s) affected | R1 to R6; manuscript `papers/hamiltonian-cycle-count-lean` |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-03 |
| Purpose | The researcher's list of problems with the manuscript (quoted in `research-log.md`, 2026-12-03). |
| Nature of contribution | formalization (port), literature search, exposition |
| Prompts or workflow | Ported R1 to R4; rebuilt R5 and R6 externally; searched the literature; corrected the manuscript. |
| Human modifications | None recorded. |
| Verification performed | `scripts/verify` (see `verification.md`); Wu and Wang's names and corollary checked on arxiv.org. |
| Known limitations | The literature search is short and unsystematic (`background.md`). |

## AI-4: status correction and licence notice

| Field | Value |
|---|---|
| Result(s) affected | R1 to R4 (statement review set aside, lowered to `EXPLORATORY`), R5, R6 (lowered to `EXPLORATORY`); R3 (licence notice of the copied definition) |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-03 |
| Purpose | Review of the repository's new content, and correction of what the review found. |
| Nature of contribution | review; metadata correction; licence compliance |
| Prompts or workflow | The system reported that R5 and R6 had a status presupposing a researcher-checked proof, and that `eth/NOTICE` had not been checked or carried over. The researcher asked for the points to be fixed; the system fetched `eth/NOTICE` at the pinned commit, copied its pertinent attribution lines into the header of `Network.lean`, listed the copy in `LICENSING.md` and lowered the two statuses. It then asked the researcher, on a decision card, how to treat the statement review of R1 to R4; the researcher chose "Unmark now, re-review later", and the system removed the `statement_review` entries, lowered R1 to R4, listed the definitions to read in `verification.md` and brought the README files, the manuscript and `CHANGELOG.md` in line. |
| Human modifications | None recorded. |
| Verification performed | The `NOTICE` text was compared with the fetched file. `scripts/verify` runs in the pull request's CI; it was not run locally (no Mathlib build in the session). |
| Known limitations | The listing of the `eth/` folder could not be read, so the presence of a further licence file in that folder was not checked; the `NOTICE` itself refers to the repository's root `LICENSE` (Apache 2.0, checked). |

## AI-5: record of the second statement review

| Field | Value |
|---|---|
| Result(s) affected | R1 to R4 (raised to `FORMALLY_VERIFIED`); R5, R6 (notes only) |
| System and provider | Claude, Anthropic |
| Model identifier / version | not available |
| Interface | coding agent (Claude Code, cloud session in a Claude project) |
| Date(s) of use | 2026-12-03 |
| Purpose | Write out the researcher's second review of the statement correspondence of R1 to R4 and their check of `proof.md`, and decide which statuses the evidence allows. |
| Nature of contribution | exposition; preparation of the record of a review made by the researcher |
| Prompts or workflow | The system sent the researcher a guide for the review. The researcher reported in the project chat that they had read the definitions, the statements and the written proofs for about an hour and had no notes (quoted verbatim in `verification.md`, "Second statement review of 2026-12-03"); the project's coordinator relayed these messages and asked for the review to be recorded. The system restored the `statement_review` entries of commit `82a0756` with a new sentence stating the basis of the review, added the definitions fingerprints printed by the audit, wrote the verification reports, and kept R5 and R6 at `EXPLORATORY` under the rule "when in doubt, the weaker status". |
| Human modifications | None recorded. |
| Verification performed | `scripts/verify` (output in `verification.md`, "Verification reports"). |
| Known limitations | The researcher gave no notes per item, so the wording of every `statement_review` entry is the AI system's. The decision not to raise R5 can be revised by the researcher. |
