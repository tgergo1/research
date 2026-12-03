# The number of Hamiltonian cycles of a cubic bipartite graph modulo 4

| | |
|---|---|
| Project identifier | `hamiltonian-cycles-mod4` |
| Lean namespace | `Research.Projects.HamiltonianCyclesMod4` (verified library: `Research/Projects/HamiltonianCyclesMod4.lean` and the twelve modules in `Research/Projects/HamiltonianCyclesMod4/`; exploratory: `Exploratory/HamiltonianCyclesMod4.lean`, empty) |
| Created | 2026-12-03 (the work itself dates from 2026-12-02; see [`research-log.md`](research-log.md)) |
| Status | See [`metadata.yaml`](metadata.yaml), which is the authoritative record |
| Manuscript | [`papers/hamiltonian-cycles-mod4/`](../../papers/hamiltonian-cycles-mod4/) (draft, not submitted) |

## Research question

For a connected cubic bipartite graph G: what is the number of Hamiltonian cycles of G modulo
4, and what is the parity of the number of Hamiltonian cycles through a prescribed path of
three edges, or in the graph obtained by deleting two vertices? The original question is
kept verbatim in [`problem.md`](problem.md).

## Contents

| File | Purpose |
|---|---|
| [`metadata.yaml`](metadata.yaml) | Machine-readable status of the project and of each result |
| [`problem.md`](problem.md) | Original problem statement, field, MSC codes, assumptions |
| [`background.md`](background.md) | Known results, literature, attribution |
| [`conjectures.md`](conjectures.md) | Proposed statements that are not proved |
| [`results.md`](results.md) | Precise statements of results, with status |
| [`proof.md`](proof.md) | Human-readable proofs |
| [`research-log.md`](research-log.md) | Dated log of work, including unsuccessful approaches |
| [`ai-contributions.md`](ai-contributions.md) | Record of material AI contributions |
| [`verification.md`](verification.md) | Formal verification record and statement correspondence |
| [`references.bib`](references.bib) | Bibliography (verified entries only) |
| [`attempts/`](attempts/) | Unsuccessful or superseded proof attempts worth keeping (none recorded) |
| [`experiments/`](experiments/) | Computational experiments for this project |

## Summary of current state

Written 2026-12-03. G is a connected cubic bipartite graph with n = 2m vertices and HC(G)
Hamiltonian cycles.

**Proved here** (written proofs in `proof.md`, produced with an AI system; on 2026-12-03 the
researcher reported that they had checked them and found no issues, without notes per proof):

- **R1.** All three-edge paths of G lie on the same number of Hamiltonian cycles modulo 2.
  This parity π(G) is also the parity of HC(G − u − v) for every edge uv.
- **R2.** HC(G) ≡ π(G)(m² + m + 2) (mod 4). So HC(G) is divisible by 4 if n ≡ 2 or 4 (mod 8),
  and HC(G) ≡ 2π(G) (mod 4) if n ≡ 0 or 6 (mod 8).
- **R3.** HC(G − x − y) ≡ π(G) (mod 2) for all vertices x, y of different colours.
- The lemmas and corollaries R4 to R6 and R9 to R16, and R7 under an explicit hypothesis.

**Lean.** Complete Lean proofs exist for R1 to R7, R9, R11 and R14 to R16, and for R10 in a
form that differs in generality from the written statement; R8, R12 and R13 are covered only
in part. `scripts/verify` passes (build, source scan, axiom audit, kernel replay; report in
`verification.md`). **Formally verified** in the sense of `VERIFICATION.md`, since the
researcher's statement review of 2026-12-03: R1 to R6, R11 and R15. The review was made on a
written correspondence prepared by the AI system that wrote the Lean code, which the
researcher read and accepted; since 2026-12-03 their definitions are also fingerprinted. R7,
R9, R10, R14 and R16 are not formally verified, because their Lean statements cover less than
the written statements; `verification.md` gives the reason for each. With the researcher's
check of the written proofs, they and R12, R13 have the status `FORMALIZATION_IN_PROGRESS`.

**Quoted from the literature.** The sign rule R8 and the facts named in `background.md`. Some
classical references were seen only in reference lists of other papers; this is stated where
they are used.

**Computational evidence.** All statements were checked on every connected cubic bipartite
graph with at most 22 vertices (R1, R2 and R4 up to 24 vertices); see `experiments/`.

**Conjectured.** K1: planar graphs with n ≡ 2 (mod 4) have π = 0 (18 graphs checked, no
proof).

**Novelty.** A search on 2026-12-02 found no prior statement of R1, R2 or R3
(`background.md`). The search is not a systematic review and the proofs are elementary, so the
results may be known; this has to be assessed by a specialist before any claim of novelty.

**Not reviewed, not published.** No independent review has taken place. The manuscript is a
draft.
