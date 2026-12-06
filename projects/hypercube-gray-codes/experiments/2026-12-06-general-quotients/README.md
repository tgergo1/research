# High-order symmetry classes of Q_8 and Q_9 via general quotient correspondences (2026-12-06)

## Purpose

To implement the arbitrary-dimension wreath-product quotient generator and Möbius recurrences
of Theorem R7 for $B_n = \mathrm{Aut}(Q_n) \cong \mathbb{Z}_2 \wr S_n$, and to compute the
top two stabilizer tiers of undirected Hamiltonian cycles of $Q_8$ and $Q_9$ (Computation R8):

- for $Q_8$ ($|B_8| = 2^8 \cdot 8! = 10{,}321{,}920$, maximum stabilizer order $16$ by Theorem R1(4)):
  $O_{16}(8) = O_{16}^{D_8}(8)$ and $O_8^{C_8}(8)$;
- for $Q_9$ ($|B_9| = 2^9 \cdot 9! = 185{,}794{,}560$, maximum stabilizer order $32$ by Theorem R1(4)):
  $O_{32}(9) = O_{32}^{D_{16}}(9)$ and $O_{16}^{C_{16}}(9)$.

## Method

By Theorem R1(4), no Hamiltonian cycle of $Q_8$ has a rotation of order $16$ (since $2^{\lceil \log_2 8 \rceil} = 8$)
and no Hamiltonian cycle of $Q_9$ has a rotation of order $32$ (since $2^{\lceil \log_2 9 \rceil} = 16$).
Consequently:

- $O_{16}(8) = O_{16}^{D_8}(8) = \Sigma_{D_8}(8)$ and $O_8^{C_8}(8) = \Sigma_{C_8}(8) - \tfrac{1}{2} O_{16}^{D_8}(8)$;
- $O_{32}(9) = O_{32}^{D_{16}}(9) = \Sigma_{D_{16}}(9)$ and $O_{16}^{C_{16}}(9) = \Sigma_{C_{16}}(9) - \tfrac{1}{2} O_{32}^{D_{16}}(9)$.

1. **Analytical wreath-product generator (`prep_gen.py`).** Conjugacy classes of $B_n$ are indexed by
   signed cycle partitions $\prod (L, s)^{\mu_{L,s}}$ ($\sum L \mu_{L,s} = n$, $s \in \{0, 1\}$), with
   $|C_{B_n}(h)| = \prod (2L)^{\mu_{L,s}} \mu_{L,s}!$ and $|N_{B_n}(\langle h \rangle)| = 2^{r-1}|C_{B_n}(h)|$
   for $\mathrm{ord}(h) = 2^r$. `prep_gen.py selftest` checks these formulas against exhaustive enumeration of
   $B_n$ for $n = 4, 5, 6$ and reproduces the committed job lists of $n = 7$.
   For dihedral jobs (`prep_gen.py dih_half <n> <2^r>`), reflections $s \in \beta_{-1} C_{B_n}(h)$ such that
   all involutions of $\langle h, s \rangle \cong D_{2^r}$ act freely and $s, hs$ each have signed type with
   a single `(1-)` cycle are enumerated analytically in $C_{B_n}(h)$, grouped by exact conjugation under
   a deterministic generating set of $C_{B_n}(h)$, and projected to the central half-turn quotient
   $\widetilde{Q} = Q_n / \langle h^{2^{r-1}} \rangle$ ($M = 2^n / 2^{r+1} = 16$ vertices for $(n, 2^r) \in \{(8, 8), (9, 16)\}$).

2. **Dihedral half-quotient counters (`dih_ie.c` and `dih_hk.c`).**
   - `dih_ie.c`: 18-thread 512-bit vector inclusion–exclusion over all $2^{16}$ vertex subsets of
     $\widetilde{Q}$, compiled both modulo $2^{64}$ (`dih_ie`) and modulo the prime $P = 2^{61} - 1$ (`dih_iep`,
     `-DMODP`). Because every walk count is bounded by $16 \cdot 9^{15} < 2^{57} < P < 2^{64}$, each modulus
     individually determines the count without overflow, and the two moduli cross-check each other.
   - `dih_hk.c`: an independent exact 128-bit bottom-up Held–Karp dynamic programming solver over subsets of
     $\{0, \dots, 15\}$, providing a third independent algorithm for all $D_8(Q_8)$ and $D_{16}(Q_9)$ jobs.

3. **Cyclic holonomy quotient counter (`count_cyc_mt.c`, `qfdp.cpp`).**
   For cyclic rotation subgroups $H = \langle h \rangle$ of order $8$ on $Q_8$ (7 even-translation classes, $M = 32$)
   and order $16$ on $Q_9$ (2 free classes: `1-8-` of even translation weight and `1+8-` of odd translation weight,
   $M = 32$), `count_cyc_mt.c` computes $F(C_{2^r}; H) = (W_1 - W_\chi)/4$ by 18-thread bipartite-accelerated
   512-bit SIMD inclusion–exclusion modulo $2^{64}$ and modulo $P = 2^{61} - 1$ (`-DMODP`). By the Chinese
   remainder theorem, the pair of residues determines $F$ uniquely below $2^{62} \cdot (2^{61} - 1) > 2^{122}$,
   strictly above the trivial walk upper bounds $32 \cdot 8^{31} = 2^{98}$ ($Q_8$) and $32 \cdot 9^{31} < 2^{103}$ ($Q_9$).
   `sym_enum.c` and `qfdp.cpp` provide independent verification on $4 \le n \le 7$ and low-width quotients.

4. **Möbius combination (`combine_high.py`).** Verifies triple agreement (`mod 2^64`, `mod (2^61-1)`, and Held–Karp DP)
   on every dihedral job, verifies CRT reconstruction and integer divisibility by $|C_{B_n}(h)|$ and $|N_{B_n}(H)|$
   on every cyclic and dihedral class, and prints `high_order_results.txt`.

## Environment

- Hardware: Apple M5 Pro (arm64, 18 cores, 64 GB RAM), macOS.
- Toolchain: Apple `clang` / `clang++` (`-O3`), Python 3.

## Reproduction Commands

From this directory (`projects/hypercube-gray-codes/experiments/2026-12-06-general-quotients/`):

```sh
python3 prep_gen.py selftest

clang -O3 -Wall -Wextra -o dih_ie dih_ie.c -lpthread
clang -O3 -Wall -Wextra -DMODP -o dih_iep dih_ie.c -lpthread
clang -O3 -Wall -Wextra -o dih_hk dih_hk.c
clang -O3 -Wall -Wextra -o count_cyc_mt count_cyc_mt.c -lpthread
clang -O3 -Wall -Wextra -DMODP -o count_cyc_mtp count_cyc_mt.c -lpthread

python3 prep_gen.py dih_half 8 8 > jobs_dih_n8_r8.txt
python3 prep_gen.py dih_half 9 16 > jobs_dih_n9_r16.txt
python3 prep_gen.py cyclic 8 8 > jobs_cyc_n8_r8.txt
python3 prep_gen.py cyclic 9 16 > jobs_cyc_n9_r16.txt

./dih_ie  < jobs_dih_n8_r8.txt  > dih_n8_r8_mod64.txt
./dih_iep < jobs_dih_n8_r8.txt  > dih_n8_r8_modp.txt
./dih_hk  < jobs_dih_n8_r8.txt  > dih_n8_r8_hk.txt

./dih_ie  < jobs_dih_n9_r16.txt > dih_n9_r16_mod64.txt
./dih_iep < jobs_dih_n9_r16.txt > dih_n9_r16_modp.txt
./dih_hk  < jobs_dih_n9_r16.txt > dih_n9_r16_hk.txt

./count_cyc_mt  < jobs_cyc_n8_r8.txt  > cyc_n8_r8_mod64.txt
./count_cyc_mtp < jobs_cyc_n8_r8.txt  > cyc_n8_r8_modp.txt

./count_cyc_mt  < jobs_cyc_n9_r16.txt > cyc_n9_r16_mod64.txt
./count_cyc_mtp < jobs_cyc_n9_r16.txt > cyc_n9_r16_modp.txt

python3 combine_high.py > high_order_results.txt
```

## Randomness

- `prep_gen.py`, `dih_ie.c`, `dih_hk.c`, `count_cyc_mt.c`, and `combine_high.py` are completely deterministic (no random seeds).
- `qfdp.cpp` uses the fixed seed `mt19937 rng(12345)` solely to choose a low-width vertex elimination ordering; the DP count itself does not depend on the ordering.

## Results (run date: 2026-12-06)

Recorded in `high_order_results.txt` (with raw job counts in `dih_n8_r8_*.txt`, `dih_n9_r16_*.txt`,
`cyc_n8_r8_*.txt`, `cyc_n9_r16_*.txt`; uncommitted `jobs_*.txt` are deterministically regenerated by `prep_gen.py`):

- **$Q_8$:**
  - $O_{16}(8) = O_{16}^{D_8}(8) = 22{,}122{,}320$ (exact match across `dih_ie`, `dih_iep`, and `dih_hk` on all 21 reflection-orbit jobs across the 7 even-translation classes of order 8).
  - $\Sigma_{C_8}(8) = 88{,}261{,}572{,}826{,}144$, giving $O_8^{C_8}(8) = 88{,}261{,}561{,}764{,}984$ (CRT match across `count_cyc_mt` and `count_cyc_mtp`).
- **$Q_9$:**
  - $O_{32}(9) = O_{32}^{D_{16}}(9) = 36{,}777{,}920$ (from class `1-8-`, $F = 73{,}555{,}840$ on each of its two dual reflection orbits; exact match across `dih_ie`, `dih_iep`, and `dih_hk`; class `1+8-` has zero valid reflection pairs).
  - $\Sigma_{C_{16}}(9) = 4{,}114{,}368{,}397{,}617{,}664$ (from `1-8-` with $F = 65{,}829{,}894{,}361{,}882{,}624$ and $|N(H)| = 256$; `1+8-` gives $F = 0$), giving $O_{16}^{C_{16}}(9) = 4{,}114{,}368{,}379{,}228{,}704$.

## AI Involvement

Code and verification runs authored with AI assistance; see [`../../ai-contributions.md#ai-6`](../../ai-contributions.md#ai-6).
