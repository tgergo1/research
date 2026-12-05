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
| Verification performed | Computations reproduced from the committed code (n = 4 to 7); independent brute force for n = 4 and n = 5; agreement with the known a(n), n ≤ 6. The proofs have not been checked by the researcher. No Lean formalization. |
| Known limitations | The searches are not formally verified. The literature search was a web search without MathSciNet or zbMATH. |
