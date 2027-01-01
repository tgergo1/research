# AI contributions

Record of material contributions by AI systems to this project, as required by
[`AI_POLICY.md`](../../AI_POLICY.md). Use the entry format in
[`templates/ai-contribution.md`](../../templates/ai-contribution.md), one entry per
contribution, with anchors `ai-1`, `ai-2`, ... referenced from `metadata.yaml`.

The statements and proof drafts were obtained in the project `hypercube-gray-codes` before this
project was created. AI-1 summarizes them and refers to the original records in
[`../hypercube-gray-codes/ai-contributions.md`](../hypercube-gray-codes/ai-contributions.md).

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
## AI-3: literature search for R1 to R5

| Field | Value |
|---|---|
| Result(s) affected | R1, R2, R3, R4, R5 (novelty entries only) |
| System and provider | Claude, Anthropic |
| Model identifier / version | claude-opus-5-6 (as reported to the system in its session) |
| Interface | Claude Code (cloud session, project thread) |
| Date(s) of use | 2027-01-01 |
| Purpose | The researcher chose a literature search to find out whether the proved cases of Conjecture F\* are known. |
| Nature of contribution | literature search; the short derivation of R1 for τ-invariant diagonals in `background.md`; test programs; wording of the novelty entries |
| Prompts or workflow | Web searches, queries to zbMATH Open, and reading of passages of the papers listed in `background.md`. The derivation was found while testing whether R1 follows from published statements. |
| Human modifications | None recorded. |
| Verification performed | `experiments/2027-01-01-literature-checks`. The derivation has not been checked by a person. |
| Known limitations | See the limits stated in `background.md`. |
