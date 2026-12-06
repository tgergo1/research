# Attempt: Direct Hamming-weight layered dynamic programming on Q_7

- **Date(s):** 2026-12-06
- **Target:** Exact enumeration of a(7), the number of undirected Hamiltonian cycles of Q_7 (Stage 5)
- **Outcome:** failed (demonstrated state-space storage obstruction at Level 3)
- **AI involvement:** [`ai-contributions.md#ai-6`](../ai-contributions.md#ai-6)

## Approach

Apply the bidirectional Hamming-weight dynamic programming method of Haanpää and Östergård
(`Math. Comp.` 83 (2014), Section 2 and Section 3.1), which computed a(6), directly to Q_7:

1. Partition V(Q_7) into the 8 independent sets V_0, V_1, …, V_7 by Hamming weight, of sizes
   1, 7, 21, 35, 35, 21, 7, 1.
2. Compress partial Hamiltonian cycle structures `(S, T)` on each level V_i into canonical
   representatives under the coordinate-permutation group G' = S_7 of order 7! = 5040.
3. Use bit-complementation `x ↦ x ⊕ 1111111` (mapping V_i ↔ V_(7−i)) to glue Level 3 (|V_3| = 35)
   with Level 4 (|V_4| = 35) across the middle edge cut E(V_3, V_4).

## Where it fails

By the vertex-degree conservation relation `N_(i−1) + N_i = 2 |V_i|` (Haanpää and Östergård,
p. 981), every Hamiltonian cycle of Q_7 uses `N_0, …, N_6 = 2, 12, 30, 40, 30, 12, 2` edges
between consecutive Hamming layers.

- **Levels 1 and 2 succeed easily:** `experiments/2026-12-06-q7-feasibility/level_census.cpp`
  computes Level 1 (1 canonical structure, multiplicity 21) and Level 2 (`|V_2| = 21`, `N_1 = 12`:
  `26,062,800` raw structures collapsing to `83,267` exact `S_7`-canonical structures of total
  multiplicity `549,262,770`, out of the Burnside upper bound `1,746,824`).
- **Combinatorial explosion on Level 3 (|V_3| = 35, N_2 = 30):** On V_3, a structure `(S, T)` with
  `s` open paths (`2s` endpoints in V_3, each incident to 1 edge from V_2), `t = |T|` isolated
  vertices (0 edges from V_2), and `u = 35 − 2s − t` internal vertices (2 edges from V_2) satisfies
  `2s + 2(35 − 2s − t) = 30`, hence `s + t = 20` and `u = 15 − s` (`1 ≤ s ≤ 15`). Dividing the
  total number of such endpoint structures on V_3 by `|S_7| = 5040` gives

      (1 / 5040) Σ_(s=1..15) 35! / ((15 − s)! (20 − s)! s! 2^s) ≈ 1.533 × 10^19.

  On Q_6 Level 3 (`|V_3| = 20, N_2 = 20, |S_6| = 720`), the analogous bound is `454,867,668`, of
  which `424,087,628` (`93.2%`, Table 1 of Haanpää and Östergård) are actually realized by valid
  partial cycles. Even a 1% realization rate on Q_7 Level 3 exceeds `1.5 × 10^17` canonical states
  (hundreds of petabytes of memory), and gluing across the `N_3 = 40`-edge cut between V_3 and V_4
  faces `s ≤ 20` open paths.

## What was learned

1. Unmodified Hamming-weight layering hits a sharp storage barrier between Level 2 (`|V_2| = 21`)
   and Level 3 (`|V_3| = 35`) on Q_7.
2. By contrast, on the 64-vertex involution quotients of Q_7 (Stage 4), 9 of the 10 active
   quotients admit palindromic layered partitions with `max |V_i| = 20` (matching Q_6 rather than
   Q_7).
3. Across an odd-dimension bipartite middle edge cut `E(V_3, V_4)` with `2s` edges (`s` paths), the
   bipartite matching-gluing matrix `B_s` on `K_(s,s)` has rational rank smaller than `s!`
   (`1, 2, 6, 20, 70 = C(2s−2, s−1)` for `1 ≤ s ≤ 5`, `experiments/2026-12-06-modular-gluing/snf_gluing.py`),
   and `F_2`-rank `2^(s−1)`, indicating that rank-compressed or out-of-core bucketed gluing is a
   necessary ingredient for any future exact attack on a(7).

## References

- Haanpää and Östergård, `Math. Comp.` 83 (2014), 979–995, Section 2 and Section 3.1.
- [`experiments/2026-12-06-q7-feasibility/`](../experiments/2026-12-06-q7-feasibility/)
- [`experiments/2026-12-06-modular-gluing/`](../experiments/2026-12-06-modular-gluing/)
