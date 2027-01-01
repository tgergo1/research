# Checks for the literature comparison of R1 to R5 and Lemma 15.7

- **Purpose:** supports the entries of 2027-01-01 in [`../../background.md`](../../background.md).
- **Method:** (1) On random graphs with an involution (2 or 3 moved pairs, 2 to 4 fixed
  vertices, symmetric matrix over F_2 with τ-invariant diagonal), compares the number N of
  Hamiltonian u–v paths with a before τa with the number of Hamiltonian cycles of the glued
  matrix C of the short derivation of R1, modulo 2, including the correction term for two moved
  pairs. For matrices M with 2 · rank M + 1 < K it asserts that both terms are even and that
  4 | Ham(u, v). (2) Tests that the parity of Ham(u, v) does not change under a principal pivot
  on a vertex set that avoids u and v (Lemma II.3.2.9 of arXiv:1710.01783, applied to paths), and
  that Ham(u, v) modulo 4 does not change for three moved pairs if the set is τ-invariant and
  avoids a and τa. (3) Tests the identity of Lemma 15.7 (a) on random integer matrices and the
  count of sets compatible with a noncrossing matching, for k = 1 to 5.
- **Environment:** Python 3.13, standard library only.
- **Command:** `python3 check.py > output.txt`
- **Randomness:** fixed seeds 1, 5 and 2 in the three parts.
- **Results (run 2027-01-01):** [`output.txt`](output.txt). No assertion failed. In part 1 the
  list for each pair (moved pairs, low rank) is: cases, cases with Ham(u, v) > 0, cases with an odd
  correction term. In part 3 the sign of the identity was + in all 100 matrices. These are tests,
  not proofs.
- **AI involvement:** [`../../ai-contributions.md#ai-3`](../../ai-contributions.md#ai-3).
