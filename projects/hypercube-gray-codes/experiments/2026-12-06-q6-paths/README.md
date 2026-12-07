# Exact middle-cut Hamiltonian path enumeration on Q_2..Q_5 and canonical Level-2 path census on Q_6 and Q_7 (2026-12-06)

## Purpose

To implement and verify the `S_n`-canonical Hamming-layer dynamic programming framework for hypercube
Hamiltonian paths (`OEIS A091299` directed, `A284673` undirected, `A006070` non-cycle directed), connected
by Theorem R12(2) to the coordinate-reflection fixed-point count `|Fix_{H(Q_{n+1})}((1+)^n(1-))| = A284673(n)`:

1. Reproduce exact `a(n)`, `A091299(n)`, `A284673(n)`, and `A006070(n)` for `2 <= n <= 5` via middle-cut
   gluing across `T_0`, `T_1`, and `T_{V_1,end}`, cross-checked against independent Held–Karp dynamic
   programming (`2 <= n <= 4`) and OEIS values.
2. Compute the exact `S_6`-canonical (`|S_6| = 720`) and `S_7`-canonical (`|S_7| = 5,040`) Level-2
   path-structure censuses (`T_0`, `T_1`, `T_{V_1,end}`) on `Q_6` (`|V_2| = 15`) and `Q_7` (`|V_2| = 21`),
   quantifying the canonical-state expansion induced by the unpaired path terminal (`role = -3`).

## Method

Fixing the start vertex at `0 = (0, ..., 0)` (`A091299(n) = 2^n h_{0 -> *}(Q_n)`, Theorem R12(1))
preserves the coordinate-permutation group `S_n` (`|S_n| = n!`) and forces the end vertex `z` to have odd
Hamming weight (`wt(z) in {1, 3, ...}`, Theorem R12(1)). Partitioning `Q_n` into Hamming-weight layers
`V_0, ..., V_n` with middle cut `k = floor((n + 1)/2)`, `q6_paths.cpp` builds three `S_n`-canonical
boundary tables encoded as 128-bit packed 5-bit/slot role vectors (`-3` unpaired path terminal, `-2`
isolated, `-1` internal, `0..20` paired open-path labels; length metadata at bit 115):

- `T_0`: partial cycle fragments starting at `0` (`d(0) = 2`, no interior endpoint in `V_1 u ... u V_{k-1}`);
- `T_1`: partial path fragments starting at `0` (`d(0) = 1`, carrying the unpaired terminal `-3`) with no
  interior endpoint in `V_1 u ... u V_{k-1}`;
- `T_{V_1,end}`: partial fragments on `V_0 u V_1 u V_2` with `d(0) = 2` and one degree-1 endpoint in `V_1`
  (used via bit-complementation `x |-> 1 + x` to glue endpoints in `V_{n-1}`).

When the odd endpoint layer coincides with the cut layer `V_k` (`k` odd, e.g., `Q_2` at `V_1` and `Q_5` at
`V_3`), `h_{0 -> V_k}(Q_n)` splits into **Way 1** (`z in V_k` receives `d_L = 1, d_R = 0`, already attached
on the `0`-side) and **Way 2** (`z in V_k` has `d_L = 0, d_R = 1`, isolated on the `0`-side and attached
from `V_{k+1}`). Gluing buckets canonical states by sorted `(0, 1, 2)` degree profile for exact 256-bit
accumulation.

## Environment

- Hardware: Apple M5 Pro (arm64, 18 cores, 64 GB RAM), macOS.
- Toolchain: Apple `clang++` (`-O3 -std=c++17 -Wall -Wextra`).

## Reproduction Commands

From `projects/hypercube-gray-codes/experiments/2026-12-06-q6-paths/`:

```sh
clang++ -O3 -std=c++17 -Wall -Wextra -o /tmp/q6_paths q6_paths.cpp -lpthread
/tmp/q6_paths > q6_paths_results.txt
```

## Randomness

Completely deterministic (no random seeds).

## Results (run date: 2026-12-06, total runtime: 7.1 s)

Recorded in `q6_paths_results.txt`:

- **Exact middle-cut enumeration (`2 <= n <= 5`, `0.04 s`):**
  - `Q_2`: `a(2) = 1`, `h_{0->*}(Q_2) = 2`, `A091299(2) = 8`, `A284673(2) = 4`, `A006070(2) = 0`.
  - `Q_3`: `a(3) = 6`, `h_{0->*}(Q_3) = 18` (`h_{0->V_1} = 12`, `h_{0->V_3} = 6`, `h_{0->1->3} = 3`),
    `A091299(3) = 144`, `A284673(3) = 72`, `A006070(3) = 48`.
  - `Q_4`: `a(4) = 1,344`, `h_{0->*}(Q_4) = 5,712` (`h_{0->V_1} = 2,688`, `h_{0->V_3} = 3,024`,
    `h_{0->1->3} = 476`), `A091299(4) = 91,392`, `A284673(4) = 45,696`, `A006070(4) = 48,384`.
  - `Q_5`: `a(5) = 906,545,760` (`|T_0(V_3)| = 306`), `|T_1(V_3)| = 906` (`2.96x` `|T_0(V_3)|`),
    `h_{0->*}(Q_5) = 5,859,364,320` (`h_{0->V_1} = 1,813,091,520`, `h_{0->V_3} = 3,676,577,760`
    [`Way 1 = 2,093,944,800`, `Way 2 = 1,582,632,960`], `h_{0->V_5} = 369,695,040`,
    `h_{0->1->3} = 292,968,216`), `A091299(5) = 187,499,658,240`, `A284673(5) = 93,749,829,120`,
    `A006070(5) = 129,480,729,600`.
- **Exact Level-2 canonical path-structure census (`Q_6` and `Q_7`):**
  - `Q_6` (`|S_6| = 720`, `|V_2| = 15`, `0.04 s`):
    - `|T_0(V_2)| = 3,446` (total mult `3,502,620`, reproducing Haanpää–Östergård 2014, Table 1, p. 985);
    - `|T_1(V_2)| = 4,102` (total mult `2,965,140`, `1.190x` `|T_0|`);
    - `|T_{V_1,end}(V_2)| = 6,145` (total mult `8,576,550`, `1.783x` `|T_0|`).
  - `Q_7` (`|S_7| = 5,040`, `|V_2| = 21`, `7.06 s`):
    - `|T_0(V_2)| = 83,267` (total mult `549,262,770`);
    - `|T_1(V_2)| = 94,970` (total mult `475,098,540`, `1.141x` `|T_0|`);
    - `|T_{V_1,end}(V_2)| = 154,994` (total mult `1,295,182,476`, `1.861x` `|T_0|`).

For the Level-3 cluster-scale barrier on `Q_6` (`|T_0(V_3)| = 424,087,628` in Haanpää–Östergård 2014,
Table 1, p. 985; `>10^9` canonical states across `T_1`, `Way 1`, `Way 2`), see
[`../../attempts/2026-12-06-q6-paths-level3-barrier.md`](../../attempts/2026-12-06-q6-paths-level3-barrier.md).

## AI Involvement

Code and verification runs authored with AI assistance; see [`../../ai-contributions.md#ai-7`](../../ai-contributions.md#ai-7).
