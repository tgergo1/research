# Attempt: Exact middle-cut enumeration of Hamiltonian paths on Q_6 (OEIS A091299(6))

- **Date(s):** 2026-12-06
- **Target:** Exact enumeration of A091299(6) and A284673(6) (= Fix((1+)^6(1-)) on Q_7) via S_6-canonical Hamming-layer dynamic programming
- **Outcome:** failed for n = 6 at Level 3 due to multi-billion canonical state barrier; succeeded completely for 2 <= n <= 5 and yielded exact S_6- and S_7-canonical Level-2 path-structure censuses
- **AI involvement:** [`ai-contributions.md#ai-6`](../ai-contributions.md#ai-6)

## Approach

By Theorem R12(1)–(2), the reflection fixed-point count `Fix_{H(Q_7)}((1+)^6(1-))` equals
`A284673(6) = (1/2) A091299(6) = 32 h_{0 -> *}(Q_6)`, where `h_{0 -> *}(Q_6)` counts directed
Hamiltonian paths of `Q_6` starting at `0 = (0,...,0)` and ending at an odd-weight vertex
`z in V_1 u V_3 u V_5`. Fixing `0` preserves the full coordinate-permutation group `S_6` of order
`6! = 720`. Extending Haanpää and Östergård's bidirectional Hamming-layer framework
(`Math. Comp.` 83 (2014), Section 2 and Section 3.1) to Hamiltonian paths introduces an unpaired
terminal marker (`role = -3`) alongside paired open path endpoints (`role >= 0`), isolated vertices
(`role = -2`), and internal vertices (`role = -1`), splitting the boundary tables at the middle
cut `V_3` (`|V_3| = 20`) into three `S_n`-canonical tables:

1. `T_0`: partial cycle fragments starting at `0` with degree 2 at `0` and no interior endpoint;
2. `T_1`: partial path fragments starting at `0` (`d(0) = 1`, free terminal `-3`) with no interior
   endpoint in `V_1 u V_2`;
3. `T_{V_1,end}`: partial fragments on `V_0 u V_1 u V_2` with `d(0) = 2` and one degree-1 endpoint
   `z_* in V_1` (used via bit-complementation to glue endpoints `z in V_{n-1}`).

This algorithm was implemented with 128-bit packed states, 2-round coordinate-invariant signature
canonicalization, degree-profile bucketed gluing, and 256-bit exact arithmetic in
[`experiments/2026-12-06-q6-paths/q6_paths.cpp`](../experiments/2026-12-06-q6-paths/q6_paths.cpp).

## Where it fails on Q_6

- **Complete success on Q_2..Q_5 (`0.04 s`):** For `n = 2, 3, 4, 5`, `q6_paths.cpp` reproduces
  every per-layer Held–Karp path count (`n <= 4`), `a(2..5) = 1, 6, 1344, 906545760`,
  `A091299(2..5) = 8, 144, 91392, 187499658240`, `A284673(2..5) = 4, 72, 45696, 93749829120`, and
  `A006070(2..5) = 0, 48, 48384, 129480729600`.
- **Cluster-scale barrier on Q_6 Level 3 (`|V_3| = 20`):** As documented by Haanpää and Östergård
  (`Math. Comp.` 83 (2014), Table 1, p. 985), even the pure cycle table `T_0` on `Q_6` grows from
  `3,446` canonical structures on Level 2 (`|V_2| = 15`) to **`424,087,628` canonical structures**
  on Level 3 (`|V_3| = 20`), and gluing `T_0` with itself to obtain `a(6)` required **just under
  10 core-years** on an 80-core cluster (20 quad-core i7-870 nodes).
- **Additional multiplication from the free path endpoint (`-3`):** Distinguishing one unpaired
  terminal `-3` among the open path endpoints breaks symmetry within `S_6`-orbits and changes the
  edge-conservation count between `V_2` and `V_3` (`N_2 = 21` for `T_1` and `N_2 = 19` for
  `T_{V_1,end}`, vs. `N_2 = 20` for `T_0`). Already on Level 2 (`|V_2| = 15`), `q6_paths.cpp` gives
  `4,102` canonical states in `T_1` (`1.190x` `T_0`'s `3,446`) and `6,145` canonical states in
  `T_{V_1,end}` (`1.783x` `T_0`; similarly on `Q_7` Level 2, `94,970` and `154,994` vs. `83,267`),
  while on `Q_5` Level 3 (`|V_3| = 10`) `|T_1(V_3)| / |T_0(V_3)| = 906 / 306 = 2.96x` (plus `312`
  Way 1 and `468` Way 2 cut-endpoint states). Scaling `Q_6`'s `|T_0(V_3)| = 424,087,628` by this
  factor projects to well over `1.2 x 10^9` canonical states in `T_1(V_3)` alone (`>2 x 10^9`
  across `T_0`, `T_1`, Way 1, and Way 2; ~60–100+ GB of hash-table RAM and ~50+ core-years for
  canonicalization and gluing of `h_{0->V_3}(Q_6)` and `h_{0->V_5}(Q_6)`), far beyond a single
  workstation session.

## What was learned

1. Exact `A091299(6)` (and hence exact `Fix_{H(Q_7)}((1+)^6(1-))`) is a ~50-core-year distributed
   cluster computation rather than a single-node calculation, whereas **modulo-2 parity**
   (`A284673(6) mod 2`) compresses from `5` bits/slot (`{-3,-2,-1,0..19}`) to `2` bits/slot (`4^20`
   raw / `S_6` canonical states) by the Cut-and-Count reduction of Theorem R9(3)–(4).
2. The exact `S_n`-canonical middle-cut path decomposition (`T_0`, `T_1`, `T_{V_1,end}`, Way 1 &
   Way 2 cut-endpoint transitions) is verified end-to-end on `Q_2..Q_5` and provides the exact
   Level-2 path-structure census on `Q_6` and `Q_7`.

## References

- Haanpää and Östergård, `Math. Comp.` 83 (2014), 979–995, Section 3.1, Table 1 (p. 985).
- [`experiments/2026-12-06-q6-paths/`](../experiments/2026-12-06-q6-paths/)
