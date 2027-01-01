# Parity of Hamiltonian paths in graphs whose Laplacian squares to zero over F_2

| | |
|---|---|
| Project identifier | `square-zero-laplacian-parity` |
| Lean namespace | `Research.Projects.SquareZeroLaplacianParity` (verified: `Research/Projects/SquareZeroLaplacianParity.lean`; exploratory: `Exploratory/SquareZeroLaplacianParity.lean`) |
| Created | 2026-12-08 |
| Status | See [`metadata.yaml`](metadata.yaml), which is the authoritative record |

## Research question

If the Laplacian L of a simple graph on at least five vertices satisfies L² ≡ 0 (mod 2), is
the number of Hamiltonian paths between any two distinct vertices even, can this be
formalized, and is it new? The full, original problem statement is kept verbatim in
[`problem.md`](problem.md).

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

As of 2027-01-01:

- **Written proofs, not checked in full by the researcher:** Theorem R1 (the statement above) and
  Proposition R2 (the same conclusion for graphs given by a symmetric matrix over F_2 of rank
  at most (K − 2)/2, without the condition on the square). The proofs are in
  [`proof.md`](proof.md); the proof of R1 has no computational case. Each step of R1 that
  has a finite check was tested numerically
  ([`../hypercube-gray-codes/experiments/2026-12-08-top-tier-evenness/`](../hypercube-gray-codes/experiments/2026-12-08-top-tier-evenness/)).
- **Formally verified:** R1, with no additional axioms
  (`Research/Projects/SquareZeroLaplacianParity.lean` and its submodules, 2026-12-31; statement
  reviewed by the researcher on 2027-01-01, [`verification.md`](verification.md)). The Lean proof
  differs from the written one in some steps ([`proof.md`](proof.md)). R2 is not formalized.
- **Novelty:** R2 is known. For R1, classical parity theorems give the conclusion when all
  vertices other than the two ends have odd degree; for graphs with other vertices of even degree no
  earlier statement was found, but MathSciNet has not been consulted, and R1 can be derived from a
  published identity by about one page of linear algebra
  ([`background.md`](background.md)).
- **Origin:** the results arose in the project
  [`hypercube-gray-codes`](../hypercube-gray-codes/), where R1 is used for
  quotients of the hypercube. A conjectured refinement modulo 4 is recorded there, not here.
