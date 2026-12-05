# Problem statement

## Original problem statement

The project did not start from a fixed mathematical statement. On 2026-12-05 the researcher
asked an AI system for a research direction "more exotic" than the open question K1 of the
project `hamiltonian-cycles-mod4`. The AI system proposed four directions. The first of them
read, in the system's words (excerpt, verbatim):

> **1. The 7-cube Gray codes (recommended)**
> - **The open number:** OEIS [A066037](https://oeis.org/A066037) counts the Hamiltonian
>   cycles of the n-cube, which are the same thing as cyclic Gray codes. It stops at n = 6
>   (about 3.6·10²²); the n = 7 value has never been computed. […]
> - **The idea:** the cube's symmetry group has order 645,120. If a group whose order is a
>   power of a prime p acts on the cycles, the count is congruent mod p to the number of
>   cycles that group leaves fixed. Those fixed cycles can be found by searching a much
>   smaller quotient graph. That could give the first exact facts about this number, such as
>   its residue mod 2, 3, 5 and 7, plus a Monte Carlo estimate of its size.

The researcher's reply, verbatim:

> Yes do 1

Source: the researcher's project thread, 2026-12-05. The proposal is the AI system's text and
is quoted because the researcher's reply refers to it.

## Research question

Let a(n) be the number of Hamiltonian cycles of the n-dimensional hypercube Q_n (OEIS
A066037; unknown for n = 7). What can be proved about a(7) from the action of the
automorphism group of Q_7 on its Hamiltonian cycles: which divisibility, and which residues?

## Classification

- Mathematical field: combinatorics (graph theory, enumeration)
- MSC 2020 codes: primary 05C45; secondary 05C30, 05E18, 94B25
- Keywords: hypercube, Hamiltonian cycle, Gray code, automorphism group, orbit counting

## Definitions and conventions

- Q_n has vertex set {0,1}^n (written as integers 0, …, 2^n − 1); two vertices are adjacent
  when they differ in one coordinate. N = 2^n.
- A Hamiltonian cycle is counted as a set of N edges (no starting point, no direction).
  a(n) is their number; a(3) = 6, a(4) = 1344, a(5) = 906545760,
  a(6) = 35838213722570883870720 (OEIS A066037, quoted).
- B_n = Aut(Q_n), the maps x ↦ π(x) ⊕ t with π a permutation of the coordinates and
  t ∈ {0,1}^n; |B_n| = 2^n n! (quoted, see `background.md`).
- For a Hamiltonian cycle C, Stab(C) is its stabilizer in B_n, and an *orbit* is an orbit of
  B_n on the set of Hamiltonian cycles. s(C) is defined by |Stab(C)| = 2^s(C) (Theorem R1
  shows that |Stab(C)| is a power of 2).

## Assumptions

Ordinary mathematics. Result R2 is a computation; R3 depends on it. No unproved hypothesis
is assumed.

## Refinements of the statement

| Date | Change | Reason |
|---|---|---|
| 2026-12-05 | The proposal's "residue mod 2, 3, 5 and 7" was replaced by residues modulo powers of 2. | The stabilizer of a Hamiltonian cycle is a 2-group (Theorem R1), so every orbit has a size divisible by the odd part of \|B_n\|; the orbit structure determines no residue of a(n) modulo an odd prime beyond the divisibility it already gives. The proposal's suggestion was mistaken in this respect. |
| 2026-12-05 | The Monte Carlo estimate of a(7) proposed in the same message was not attempted. | Deferred; it is not needed for the residues. |
