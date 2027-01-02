# AI contributions

Record of material contributions by AI systems to this project, as required by
[`AI_POLICY.md`](../../AI_POLICY.md). Use the entry format in
[`templates/ai-contribution.md`](../../templates/ai-contribution.md), one entry per
contribution, with anchors `ai-1`, `ai-2`, ... referenced from `metadata.yaml`.

The statements and proof drafts were obtained in the project `hypercube-gray-codes` before this
project was created. AI-1 summarizes them and refers to the original records in
[`../hypercube-gray-codes/ai-contributions.md`](../hypercube-gray-codes/ai-contributions.md). AI-3 does
the same for R6 and R7.

<a id="ai-1"></a>
## AI-1: statements and proof drafts of R1 to R5

| Field | Value |
|---|---|
| Result(s) affected | R1, R2, R3, R4, R5 |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as recorded in AI-23 to AI-25 of `hypercube-gray-codes`) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2026-12-31 |
| Purpose | In the project `hypercube-gray-codes` the researcher asked for a proof of Conjecture F\* with a modulo 4 form of the minor-product identity. |
| Nature of contribution | proof idea, proof, computation, exposition |
| Prompts or workflow | See AI-23 (R5, R4), AI-24 (R1, R2) and AI-25 (R3) of `hypercube-gray-codes`. |
| Human modifications | None recorded. |
| Verification performed | Programs that tested the steps on random samples and exhaustive lists (section 8 of the attempt record). No person had checked the proofs. |
| Known limitations | Only special cases of the conjecture are proved. |

<a id="ai-2"></a>
## AI-2: Lean proofs of R1 to R5

| Field | Value |
|---|---|
| Result(s) affected | R1, R2, R3, R4, R5 |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-6 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2027-01-01 |
| Purpose | The researcher asked to formalize the proved cases of Conjecture F\* ("Go for the lean"). |
| Nature of contribution | formalization; choice of the scope and of the formal statements; changes to three steps of the proofs (proof.md, "Difference from the record"); the example graph in `Examples`; creation of this project and its records |
| Prompts or workflow | The system read the attempt record, fixed the formal statements, designed Lean versions of the proofs and compiled them until they were accepted. The example graph was found by a random search with a short program, which was not kept; its properties are proved in Lean. |
| Human modifications | None. The researcher reviewed the formal statements on 2027-01-01 and accepted them (`verification.md`). |
| Verification performed | `scripts/verify` (see `verification.md`). The search program also counted the Hamiltonian paths between two fixed vertices in 1,620 random graphs that satisfy the hypotheses of R2, R3 or R4 (K = 9, 10, 13, 14, 15). All counts were divisible by 4, but 1,452 of them were 0 and most of the graphs have low rank, so this is weak evidence and only a check of the statements. |
| Known limitations | Lemma 15.7 (a), (b), Proposition 8 for K ≡ 3 (mod 8), and sections 10, 13 and 15 up to Theorem 15.4 of the attempt record are not formalized. |

<a id="ai-3"></a>
## AI-3: statements and first proof drafts of R6 and R7

| Field | Value |
|---|---|
| Result(s) affected | R6, R7 |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-fable-5-2 (as recorded in AI-26 of `hypercube-gray-codes`, pull request 29) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2027-01-01 |
| Purpose | In the project `hypercube-gray-codes` the researcher asked for another attempt at the open case of Conjecture F\*. |
| Nature of contribution | statements (Corollaries 2 and 3 of the attempt record of 2027-01-01), proof drafts, computation, exposition |
| Prompts or workflow | See AI-26 in [pull request 29](https://github.com/tgergo1/research/pull/29), which was not merged when this entry was written. |
| Human modifications | None recorded. |
| Verification performed | Programs described in AI-26, among them a complete enumeration of the self-dual codes of length 12. No check of the proofs by a person is recorded. |
| Known limitations | The proofs of R6 and R7 in this project are different ones (AI-4). |

<a id="ai-4"></a>
## AI-4: proofs and Lean proofs of R6 and R7

| Field | Value |
|---|---|
| Result(s) affected | R6, R7 |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-6 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2027-01-02 |
| Purpose | The researcher chose "Prove it in Lean now" when asked whether the new case of Conjecture F\* should be proved in Lean next. |
| Nature of contribution | proof ideas and proofs (Lemmas B1, B2 and B3 in `proof.md`, which replace the argument of the attempt record); formalization; choice of the formal statements; the example graphs; the records of 2027-01-02 |
| Prompts or workflow | The system read the attempt record, looked for a proof with fewer steps to formalize, wrote the Lean proofs and compiled them until they were accepted. The written proofs in `proof.md` were made from the Lean proofs. The example graphs were found by a random search with a short program, which was not kept; their properties are proved in Lean. |
| Human modifications | None. |
| Verification performed | `scripts/verify` (see `verification.md`). The search program also counted the Hamiltonian paths between two fixed vertices in random graphs that satisfy the hypotheses of R6 (3,000 samples with K = 12) or R7 (3,000 samples with K = 11). All counts were divisible by 4 (4,619 of them were 0). This is a check of the statements, not evidence for the proofs. |
| Known limitations | The researcher's review of the formal statements is not recorded, and no person has checked the written proofs. The proofs in the attempt record of 2027-01-01 are not checked by this work. No literature search was made. |
