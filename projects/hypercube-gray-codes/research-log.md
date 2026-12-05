# Research log

Dated, append-only record of the work on this project, including unsuccessful
approaches. Use the entry format in
[`templates/research-log.md`](../../templates/research-log.md). Corrections are made
by adding a new entry that references the earlier one, not by rewriting history.

## 2026-12-05 — Stabilizers of Hamiltonian cycles of Q_n, and a(7) modulo 4 · 8!

- **Goal:** Obtain exact information about the unknown number a(7) of Hamiltonian cycles of
  Q_7 from the action of B_7 = Aut(Q_7) (the researcher's choice, `problem.md`).
- **Work done:** The stabilizer of a Hamiltonian cycle was shown to embed in the dihedral
  group of the cycle, with cyclic rotation part of order at most 2^(⌊log₂ n⌋+1) (Theorem R1).
  This rules out the residues modulo odd primes that the proposal had suggested (see
  `problem.md`, refinements). The cycles with stabilizer of order at least 8 were enumerated
  for n ≤ 7 by searches in quotient graphs, in Python and in C, and counted by orbits
  (`experiments/2026-12-05-symmetric-cycles/`).
- **Results:** Proved (written proof, not yet checked by the researcher): R1, in particular
  8! divides a(7). Computational: R2, the orbit counts for n = 4 to 7. Proved from R2: R3,
  4 · 8! divides a(7). Checks: agreement with a(n) for n = 3 to 6 (non-trivially for n = 3
  and 5), brute force for n = 4 (and n = 5, see the experiment's README), agreement of the
  two implementations.
- **Problems and failed approaches:** The first n = 7 run without the reduction by
  conjugation of the reflections was too slow and was stopped; it is superseded by the
  recorded run and left no result.
- **Statement changes:** The research question was narrowed from residues modulo 2, 3, 5
  and 7 to residues modulo powers of 2 (`problem.md`).
- **AI involvement:** [`ai-contributions.md#ai-1`](ai-contributions.md#ai-1).
- **Next steps:** The researcher's check of `proof.md`. A Lean formalization of R1. The
  parity of the number of orbits with stabilizer of order 4 (a(7) modulo 8 · 8!).
