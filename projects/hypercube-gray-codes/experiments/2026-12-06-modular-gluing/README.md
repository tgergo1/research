# Modular matching-gluing rank spectrum and 2-bit Cut-and-Count parity solver (2026-12-06)

## Purpose

To determine how much cheaper parity ($\bmod\, 2$) and low $2$-adic modulus ($\bmod\, 2^k$) counting of
Hamiltonian cycles in hypercubes and their quotient multigraphs is than exact integer enumeration
(Theorem R9, parts 3–4, and Computation R10, parts 1–2).

## Method

1. **Exact $2$-adic Smith Normal Form spectrum of perfect-matching gluing (`snf_gluing.py`).**
   For $s \in \{1, 2, 3, 4, 5\}$ open paths ($2s$ boundary endpoints), `snf_gluing.py` constructs in
   exact arbitrary-precision Python integers:
   - $H_s$ of size $(2s - 1)!! \times (2s - 1)!!$ over all perfect matchings of $\{0, \dots, 2s-1\}$,
     with $(H_s)_{M_1, M_2} = 1$ if $M_1 \cup M_2$ is a single $2s$-cycle and $0$ otherwise;
   - $B_s$ of size $s! \times s!$ over bipartite perfect matchings of $K_{s,s}$ (modeling odd-dimension
     middle-cut gluing across $E(V_{\lfloor n/2 \rfloor}, V_{\lceil n/2 \rceil})$).
   It computes the exact integer Smith Normal Form invariant factors $d_1 \mid d_2 \mid \dots \mid d_r$
   and their $2$-adic valuations $v_2(d_i)$, determining $\mathrm{rank}_{\mathbb{Z}/2^k\mathbb{Z}}(H_s)$
   and $\mathrm{rank}_{\mathbb{Z}/2^k\mathbb{Z}}(B_s)$ for every $k \ge 1$.

2. **2-bit-per-slot Cut-and-Count frontier parity solver (`cc_mod2.cpp`).**
   Implements Theorem R9(3) for odd-holonomy Hamiltonian cycles in quotient multigraphs up to $M = 64$:
   - Reduces parallel edge multiplicities $(m_{\mathrm{even}}, m_{\mathrm{odd}})$ modulo $2$ upfront,
     dropping any vertex pair whose even and odd bundles are both even.
   - Chooses an elimination ordering via the same 300-trial greedy + 60,000-step profile local search
     (`mt19937 rng(12345)`) as `qfdp.cpp`.
   - Tracks 4 states (2 bits) per active frontier slot (`0`: degree 0; `1`: degree 1, side 0; `2`: degree 1,
     side 1; `3`: degree 2) with root $r_0$ pinned to cut side $0$, accumulating `(even_holonomy, odd_holonomy)`
     in $\mathbb{F}_2^2$ without Motzkin/Bell partner-matching labels.

3. **Parity and compression benchmark (`bench_mod2.py`).**
   Verifies `cc_mod2` modulo 2 against exact 128-bit frontier DP (`qfdp`) across 60 random holonomy
   multigraphs ($M \in [10, 14]$, with both odd and even counts) and hypercube cyclic/involution
   quotients of sizes $M = 8$ ($Q_5$), $M = 16$ ($Q_6, Q_7$), and $M = 32$ ($Q_6$).

## Environment

- Hardware: Apple M5 Pro (arm64, 18 cores, 64 GB RAM), macOS.
- Toolchain: Apple `clang++` (`-O3 -std=c++17`), Python 3.

## Reproduction Commands

From this directory (`projects/hypercube-gray-codes/experiments/2026-12-06-modular-gluing/`):

```sh
python3 snf_gluing.py > snf_gluing_results.txt

clang++ -O3 -std=c++17 -Wall -Wextra -o cc_mod2 cc_mod2.cpp
clang++ -O3 -std=c++17 -Wall -Wextra -o ../2026-12-06-general-quotients/qfdp ../2026-12-06-general-quotients/qfdp.cpp
python3 bench_mod2.py > cc_mod2_benchmarks.txt
```

## Randomness

- `snf_gluing.py` is completely deterministic.
- `cc_mod2.cpp` and `qfdp.cpp` use fixed seed `mt19937 rng(12345)` for vertex ordering selection only.
- `bench_mod2.py` uses fixed seed `random.Random(20261206)` to generate the 60 random test multigraphs.

## Results (run date: 2026-12-06)

- **`snf_gluing_results.txt`:**
  - General $H_s$ ($s = 1, \dots, 5$, sizes $1, 3, 15, 105, 945$): full rational rank $(2s - 1)!!$,
    $\mathbb{F}_2$-rank $2^{s-1}$ (`1, 2, 4, 8, 16`), rank $\bmod\, 4$ equal to `1, 3, 10, 34, 116`,
    and $\max v_2(\mathrm{SNF}(H_s)) = (s - 1) + v_2((s - 1)!)$ (`0, 1, 3, 4, 7`). Thus $\bmod\, 2$
    and $\bmod\, 4$ compress exponentially ($945 \to 16$ and $945 \to 116$ at $s = 5$), whereas high
    $2$-adic moduli ($\bmod\, 2^8$ or $\bmod\, 2^{11}$, needed for raw Burnside division on $Q_7$)
    already require full rank at $s \le 5$ unless quotient symmetry is factored out before reduction.
  - Bipartite $B_s$ on $K_{s,s}$ ($s = 1, \dots, 5$, sizes $1, 2, 6, 24, 120$): even over $\mathbb{Q}$,
    $B_s$ is rank-deficient for $s \ge 4$ with $\mathrm{rank}_{\mathbb{Q}}(B_s) = \binom{2s-2}{s-1}$
    (`1, 2, 6, 20, 70`), $\mathbb{F}_2$-rank $2^{s-1}$ (`1, 2, 4, 8, 16`), and $\max v_2(\mathrm{SNF}(B_s)) \in \{0, 0, 1, 1, 3\}$.
- **`cc_mod2_benchmarks.txt`:**
  - `60/60` exact parity matches against `qfdp` on random odd/even holonomy multigraphs (up to `57x` state compression).
  - Exact parity agreement on all tested $Q_5, Q_6, Q_7$ quotients; when doubled parallel bundles cancel
    modulo 2 (e.g., $Q_7$ order-8 `1-1-1-4-` and $Q_6$ involution `1+1+1+1+1-1-`), peak DP states drop
    by factors of $5\times$ to $58\times$ and wall time drops by an order of magnitude.

## AI Involvement

Code and verification runs authored with AI assistance; see [`../../ai-contributions.md#ai-7`](../../ai-contributions.md#ai-7).
