# Symmetric Hamiltonian cycles of the hypercube and the number of 7-bit Gray codes

| | |
|---|---|
| Project identifier | `hypercube-gray-codes` |
| Lean namespace | `Research.Projects.HypercubeGrayCodes` (verified: `Research/Projects/HypercubeGrayCodes.lean`; exploratory: `Exploratory/HypercubeGrayCodes.lean`) |
| Created | 2026-12-05 |
| Status | See [`metadata.yaml`](metadata.yaml), which is the authoritative record |

## Research question

What can be proved about the unknown number a(7) of Hamiltonian cycles of the 7-cube (that
is, of cyclic 7-bit Gray codes) from the action of the automorphism group of the cube? The
original prompts are in [`problem.md`](problem.md).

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
| [`attempts/`](attempts/) | Unsuccessful or superseded proof attempts worth keeping |
| [`experiments/`](experiments/) | Computational experiments for this project |

## Summary of current state

As of 2026-12-05 (statuses in [`metadata.yaml`](metadata.yaml)):

- **Proved (written proof, not yet checked by the researcher):** R1, the stabilizer of a
  Hamiltonian cycle of Q_n has order at most 2^(⌊log₂ n⌋+2); hence 8! divides a(7), sixteen
  times more than the divisibility by 7!/2 recorded in OEIS A066037. Part 4 adds, from a
  quoted lemma of Gregor, Merino and Mütze, the sharper bound 2^(⌈log₂ n⌉+1) for n ≥ 3.
- **Computed:** R2, the numbers of orbits with stabilizer of order 16 and 8 for n = 4 to 7;
  for n = 7 they are 1326 and 4,166,525.
- **Proved from the computation:** R3, 4 · 8! = 161280 divides a(7).
- **Formalized:** parts 1 to 3 of R1 are proved in Lean (`verification.md`); the researcher
  reviewed the statement correspondence on 2026-12-06. Part 4 and R2 to R6 are not formalized.
- **Computed:** R4, the numbers of orbits with stabilizer of order 4 for n = 4 to 7; for
  n = 7 it is 5,524,199,587,634.
- **Proved from the computations:** R5, 8 · 8! = 322560 divides a(7). It needs only the
  residues modulo 2^64 that were computed (`proof.md#exactness`).
- **Computed:** R6, the orbits of Q_6 by stabilizer order, from Burnside's lemma, which
  reproduces the published total 777739016577752714 (and the totals for n = 4, 5).
- Nothing is reviewed or published. The novelty has not been
  assessed by a specialist; R1 may be folklore (`background.md`).
- **Manuscript:** a draft of 2026-12-06 in
  [`papers/hypercube-gray-codes/`](../../papers/hypercube-gray-codes/)
  ([PDF](../../papers/pdf/hypercube-gray-codes.pdf)), not yet checked by the researcher.
