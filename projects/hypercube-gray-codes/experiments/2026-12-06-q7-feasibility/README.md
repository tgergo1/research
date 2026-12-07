# Q_7 involution profile, S_7-canonical Hamming-level census, and calibrated SIS estimation (2026-12-06)

## Purpose

To evaluate the structural and statistical feasibility of determining the exact $2$-adic valuation
$v_2(a(7))$ and the exact value $a(7)$ of undirected Hamiltonian cycles of $Q_7$ (Theorem/Computation R9
and Computation R10), and to supply reproducible quantitative evidence for the Level-3 state-explosion
obstruction recorded in [`../../attempts/2026-12-06-q7-hamming-layer-explosion.md`](../../attempts/2026-12-06-q7-hamming-layer-explosion.md).

## Method

1. **Active $Q_7$ involution profile (`q7_involution_profile.py`).**
   Verifies the modulo-16 bifurcation $O_{16}(7) + 2 O_8(7) + 4 O_4(7) = 22{,}096{,}806{,}684{,}912 = 16 \cdot 1{,}381{,}050{,}417{,}807$,
   enumerates all 16 free involution conjugacy classes of $B_7$, classifies the 10 active $M = 64$ quotient jobs
   (6 half-turn `C` jobs with even `1-` count and 4 reflection `P` jobs with a single `1-` cycle) and 6 zero classes,
   records the required $2$-adic Burnside modulus $2^{v_2(|C_{B_7}(g)|)}$ for each class, and computes the minimum
   intra-layer edge count and single/pair-source BFS layer width of each $64$-vertex quotient multigraph
   (distinguishing the 7 bipartite pure-independent-layer quotients from the 3 non-bipartite reflection quotients).

2. **Exact $S_n$-canonical Hamming-weight level census (`level_census.cpp`).**
   Implements the Hamming-weight level extension of Haanpää and Östergård (*Math. Comp.* **83** (2014), Section 2)
   modulo the coordinate-permutation stabilizer $S_n = \mathrm{Stab}_{B_n}(0)$. Each structure on $V_i$ records
   isolated (`-2`), internal (`-1`), and paired-endpoint (`>= 0`) roles.
   - Uses a 2-round $S_n$-equivariant coordinate-signature canonicalizer parallelized over 18 `pthreads` across
     64 hash buckets, and **unconditionally cross-verifies** that the resulting canonical representatives have
     pairwise distinct exhaustive $n!$-permutation canonical forms for every $n \in \{4, 5, 6, 7\}$.
   - Cross-checks middle-level gluing on $Q_4$ ($a(4) = 1344$) and reproduces Haanpää and Östergård's published
     $Q_6$ Level-1 (`1`, multiplicity `15`) and Level-2 (`3,446`, multiplicity `3,502,620`) counts (p. 985),
     then computes the exact Level-2 $S_7$-canonical census of $Q_7$ ($|V_2| = 21$) broken down by open path count $s$.

3. **Calibrated Sequential Importance Sampling (`sis_q7.c`).**
   By $2$-arc transitivity of $B_n$, fixing $(c_0, c_1, c_2) = (0, 1, 3)$ gives initial weight $W_0 = n(n-1)/2$.
   At each step $t \in \{2, \dots, 2^n - 2\}$, candidate unvisited neighbours of $c_t$ are pruned **only** under
   sound necessary conditions for Hamiltonian completion (remaining degree $\le 0$ at an unvisited neighbour,
   forced degree-$1$ unvisited neighbours, premature cycle closure into $0$ before step $2^n - 1$, and periodic
   BFS connectivity of $(U \cup \{0\})$), preserving exact unbiasedness $\mathbb{E}[W] = a(n)$. Surviving candidates
   are sampled with Warnsdorff proposal weights $\propto (\mathrm{rem\_deg}(y) + 0.5)^{-\alpha}$ ($\alpha = 1.2$).
   Parallel threads use `xoshiro256**` with $2^{128}$-step `rng_jump()` streams seeded from `splitmix64(base_seed)`
   so thread streams are provably non-overlapping. Sample mean, standard error, and effective sample size (ESS)
   are evaluated in `long double` log-sum-exp arithmetic over all trials (including zero-weight dead ends).

4. **Calibrated Sequential Importance Sampling across Involution Quotients (`sis_q7_inv.c`).**
   Reads `prep_gen.py inv <n>` quotient jobs directly from `stdin` and estimates exact odd-holonomy cycle counts
   $F_{\mathrm{half}}(g)$ (`C` jobs, via exact 128-bit bundle weight $(\prod a(e_i) - \prod b(e_i))/2$) and
   directed $A \to A$ Hamiltonian path counts $W_P(g) = 2 F_{\mathrm{refl}}(g)$ (`P` jobs, uniform start in $A$
   with $W_0 = |A|$) using sound degree/endpoint/BFS pruning and Warnsdorff weights ($\alpha = 1.2$) over 18
   $2^{128}$-jumped `xoshiro256**` thread streams.

## Environment

- Hardware: Apple M5 Pro (arm64, 18 cores, 64 GB RAM), macOS.
- Toolchain: Apple `clang` / `clang++` (`-O3`, C11 / C++17), Python 3.

## Reproduction Commands

From this directory (`projects/hypercube-gray-codes/experiments/2026-12-06-q7-feasibility/`):

```sh
python3 q7_involution_profile.py > q7_involution_profile.txt

clang++ -O3 -std=c++17 -Wall -Wextra -o level_census level_census.cpp -lpthread
./level_census > level_census_results.txt

clang -O3 -Wall -Wextra -o sis_q7 sis_q7.c -lm -lpthread
(
  ./sis_q7 3 50000 1.2 20261206
  ./sis_q7 4 500000 1.2 20261206
  ./sis_q7 5 1000000 1.2 20261206
  ./sis_q7 6 2000000 1.2 20261206
  ./sis_q7 7 5000000 1.2 20261206
) > sis_results.txt

clang -O3 -Wall -Wextra -o sis_q7_inv sis_q7_inv.c -lm -lpthread
(
  python3 ../2026-12-06-general-quotients/prep_gen.py inv 5 | ./sis_q7_inv 500000 1.2 20261206
  echo ""
  python3 ../2026-12-06-general-quotients/prep_gen.py inv 6 | ./sis_q7_inv 500000 1.2 20261206
  echo ""
  python3 ../2026-12-06-general-quotients/prep_gen.py inv 7 | ./sis_q7_inv 1000000 1.2 20261206
) > sis_q7_inv_results.txt
```

## Randomness

- `q7_involution_profile.py` and `level_census.cpp` are completely deterministic.
- `sis_q7.c` uses `base_seed = 20261206` (`xoshiro256**` initialized via `splitmix64(20261206)` with $2^{128}$ jumps across threads; note output depends on `sysconf(_SC_NPROCESSORS_ONLN)` = 18 threads on the test machine because total trials are partitioned across threads).

## Results (run date: 2026-12-06)

- **`q7_involution_profile.txt`:**
  - $O_{16}(7) + 2 O_8(7) + 4 O_4(7) = 22{,}096{,}806{,}684{,}912 = 16 \cdot 1{,}381{,}050{,}417{,}807$, so $a(7)/8! \equiv 8 O_2(7) \pmod{16}$.
  - 7 of the 10 active $M = 64$ involution quotients (all 6 `C` jobs plus `P 1+1+1+1+1+1+1-` $\cong Q_6$) are bipartite with `0` intra-layer edges (`[2, 10, 20, 20, 10, 2]` of width $20$ on 6 jobs, `[2, 12, 24, 20, 6]` of width $24$ on `C 1+1-1-1-1-1-1-`); the 3 reflection quotients with $2$-cycles (`P 1+1+1+1+1-2+`, `P 1+1+1-2+2+`, `P 1-2+2+2+`) are non-bipartite with width-$20$ layerings `[2, 10, 20, 20, 10, 2]` containing `16`, `24`, and `28` intra-layer edges. Required moduli are $2^8$ (`1-2+2+2+`), $2^9$ (3 jobs), $2^{10}$ (2 jobs), and $2^{11}$ (4 jobs).
- **`level_census_results.txt`:**
  - $Q_4$: Level 1 = `1` (`6`), Level 2 = `12` (`384`), glued $a(4) = 1344$.
  - $Q_5$: Level 1 = `1` (`10`), Level 2 = `170` (`30,750`).
  - $Q_6$: Level 1 = `1` (`15`), Level 2 = `3,446` (`3,502,620`), matching Haanpää and Östergård (2014), p. 985.
  - $Q_7$: Level 1 = `1` (`21`), Level 2 (`|V_2| = 21`) = `26,062,800` raw structures $\to$ **`83,267`** exact $S_7$-canonical structures (total multiplicity `549,262,770`), distributed by open path count $s \in \{1, \dots, 6\}$ as `69, 1895, 13033, 31750, 28737, 7783` (all 83,267 verified distinct under exhaustive $S_7$ canonicalization).
- **`sis_results.txt`:**
  - Calibration: $n = 3$ gives `6.00000` (exact `6`); $n = 4$ gives `1345.36 ± 0.113%` (exact `1344`, $+0.89\sigma$); $n = 5$ gives `9.05719e8 ± 0.192%` (exact `9.06546e8`, $-0.48\sigma$); $n = 6$ gives `3.58494e22 ± 0.411%` (exact `3.58382e22`, $+0.08\sigma$).
  - $Q_7$ (`5,000,000` trials, `180,180` completed cycles, `ESS = 4123.3`):
    $$\widehat{a(7)} = (1.652 \pm 0.026) \times 10^{53}, \quad \log_{10} a(7) \approx 53.218 \pm 0.007, \quad \log_2 a(7) \approx 176.79 \pm 0.02.$$
- **`sis_q7_inv_results.txt`:**
  - Calibration (`500,000` trials/job): all 6 active $Q_5$ jobs and all 9 active $Q_6$ jobs agree with exact `inv_n5.txt` and `inv_n6.txt` counts within $1.2\sigma$ (total $Q_6$ involution sum `3.4975e9 ± 7.70e6` vs exact `3.5011e9`, $-0.46\sigma$; `A091299(5)` `1.8678e11 ± 6.31e8` vs exact `1.8750e11`, $-1.13\sigma$).
  - $Q_7$ (`1,000,000` trials/job across all 10 active $M = 64$ involution quotients):
    - `P 1+1+1+1+1+1+1-` ($Q_6$ Hamiltonian paths): $\widehat{\mathrm{A091299}(6)} = (2.409 \pm 0.022) \times 10^{25}$ directed paths (`ESS = 11,867.1`, relative SE `0.91%`), $\widehat{\mathrm{A284673}(6)} = \widehat{\mathrm{Fix}}_{\mathrm{refl}} = (1.204 \pm 0.011) \times 10^{25}$ undirected paths.
    - Total Burnside involution sum $\sum_{\mathrm{ord}(g)=2} \mathrm{Fix}(g) \approx (1.416 \pm 0.006) \times 10^{30}$ (normalized `/ |B_7| = (2.195 \pm 0.010) \times 10^{24}$), yielding $\widehat{O_2(7)} = (4.390 \pm 0.019) \times 10^{24}$ (relative SE `0.44%`).

## AI Involvement

Code and verification runs authored with AI assistance; see [`../../ai-contributions.md#ai-7`](../../ai-contributions.md#ai-7).
