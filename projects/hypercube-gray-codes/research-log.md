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

## 2026-12-05 — Lean formalization of R1; brute force for n = 5; orbits with stabilizer of order 4

- **Goal:** The researcher asked for both proposed next steps: a Lean formalization of R1,
  and a(7) modulo 8 · 8!.
- **Work done:** R1 was formalized in `Research.Projects.HypercubeGrayCodes`: the stabilizer
  bound (as a divisibility), 2^n n! ∣ a(n) · 2^(⌊log₂ n⌋ + 2), 8! ∣ a(7), and the
  non-vacuity statement 0 < a(7) (binary reflected Gray code). The n = 5 brute force of the
  symmetric-cycles experiment was completed. For the orbits with stabilizer of order 4, a
  counting method (inclusion–exclusion in 32-vertex quotients and Möbius inversion over the
  stabilizer types) was written and validated (`experiments/2026-12-05-order-four/`).
- **Results:** The Lean proof builds and passes the axiom audit and kernel replay locally;
  the statement correspondence is drafted in `verification.md` and not reviewed, so the
  formalization is `IN_PROGRESS`. Brute force for n = 5: 906545760 cycles, 237675 orbits;
  orbits by stabilizer order 1, 2, 4, 8, 16: 234543, 3024, 90, 16, 2, in agreement with R2.
  The order-4 method gives 3 (n = 4) and 90 (n = 5), equal to the brute-force values, and the
  correct residue of a(6)/2880 modulo 8. The n = 7 computation is running.
- **Problems and failed approaches:** None. A first draft of the Lean non-vacuity proof hit
  Lean's default recursion depth and needed `set_option maxRecDepth`. Reflections that fix a
  vertex of a cycle are impossible for n ≥ 3 (an involution of B_n with a fixed vertex fixes
  at least 2^⌈n/2⌉ vertices), which simplified the counting (experiment README).
- **Statement changes:** None. The formal statements are the divisibility form of R1
  (`verification.md`).
- **AI involvement:** [`ai-contributions.md#ai-2`](ai-contributions.md#ai-2).
- **Next steps:** The researcher's review of the statement correspondence. The n = 7 result
  for a(7) modulo 8 · 8!.

## 2026-12-05 — a(7) modulo 8 · 8!

- **Goal:** The second half of the researcher's request: a(7) modulo 8 · 8!.
- **Work done:** The n = 7 counts of `experiments/2026-12-05-order-four/` (46 jobs) were run
  on the researcher's computer (Apple M5 Pro, 18 cores, 2 h 42 min), as the researcher chose
  for long runs. Two attempts to run them in the cloud container were interrupted by
  restarts of the container after 5 jobs; those 5 jobs and 2 more were used as a cross-check.
- **Results:** Computational: R4, 5,524,199,587,634 orbits with stabilizer of order 4 for
  n = 7 (and 3, 90, 220165 for n = 4, 5, 6). Proved from R2 and R4: R5, 8 · 8! divides a(7).
- **Problems and failed approaches:** The cloud runs did not survive restarts of the
  container; the program is resumable, but the long run was moved to the researcher's
  computer. On that computer the compiler has no OpenMP, so each job ran on one core.
- **Statement changes:** None.
- **AI involvement:** [`ai-contributions.md#ai-2`](ai-contributions.md#ai-2).
- **Next steps:** The researcher's review of the Lean statement correspondence and of
  `proof.md`. The parity of the number of orbits with stabilizer of order 2 (a(7) modulo
  16 · 8!) would need a new method (64-vertex quotients).
