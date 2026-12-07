# Symmetric Hamiltonian paths of Q_1..Q_6 and P_2(6) parity (2026-12-07)

## Purpose

To compute the exact number $P_2(n)$ of $B_n$-orbits of undirected Hamiltonian paths of $Q_n$
with non-trivial symmetry ($|\operatorname{Stab}_{B_n}(P)| = 2$), together with the total path
orbit counts $P(n) = P_1(n) + P_2(n)$ for $1 \le n \le 5$ and the exact $Q_6$ fixed-point counts
establishing:

- **Theorem R15:** For every $n \ge 1$ and every undirected Hamiltonian path $P$ of $Q_n$,
  $|\operatorname{Stab}_{B_n}(P)| \mid 2$, every non-identity stabilizer element is a reflection
  involution of signed cycle type $(1^+)^f (1^-)^1 (2^+)^c$ ($f + 1 + 2c = n$), and its quotient
  $Q_n/\langle g \rangle$ is a **simple** $n$-regular-minus-bridges graph on $M = 2^{n-1}$ vertices.
- **Computation R16 & Corollary R17:** Exact evaluation of the three active $Q_6$ reflection classes
  on $M = 32$ vertices yields $P_2(6) = 28{,}739{,}648{,}360 = 8 \cdot 3{,}592{,}456{,}045$ (**even**),
  proving $2^6 \cdot 6! = 46{,}080 \mid \mathrm{A284673}(6)$,
  $2^7 \cdot 6! = 92{,}160 \mid \mathrm{A091299}(6)$, $92{,}160 \mid \mathrm{A006070}(6)$, and
  $2 \mid \mathrm{A342631}(6)$ (bypassing the $> 2 \times 10^9$ canonical Level-3 state barrier for
  direct exact enumeration of $\mathrm{A091299}(6)$).

## Method

1. **Simple reflection-quotient generator (`prep_paths.py`).**
   For each $c \in \{0, \dots, \lfloor (n-1)/2 \rfloor\}$ ($f = n - 1 - 2c$), the canonical
   representative $g = (1^+)^f (1^-)^1 (2^+)^c \in B_n$ has centralizer order
   $|C_{B_n}(g)| = 2^n f! c!$ and quotient graph $Q_n/\langle g \rangle$ on $M = 2^{n-1}$
   vertices, with bridge set $A_g = \{[x]_g : x \sim g(x)\}$ of cardinality $2^{n - 1 - c}$.
   Because every inter-orbit adjacency has multiplicity $1$, `prep_paths.py selftest` verifies
   quotient simplicity for $1 \le n \le 6$ and matches exact subset Held–Karp dynamic programming
   on $Q_1, \dots, Q_5$ against $P_2(1..5) = (1, 1, 3, 24, 11{,}854)$ and $\mathrm{A091299}(0..4)$.

   An undirected Hamiltonian path of $Q_n$ fixed by $g$ reverses along $g$ and therefore cuts the
   unique edge $\{x, g(x)\}$ at its midpoint ($2^{n-1}$-th vertex), lifting uniquely from either
   endpoint of a directed Hamiltonian path of $Q_n/\langle g \rangle$ starting in $A_g$ and ending
   at any vertex; hence $\operatorname{Fix}_{\mathcal{P}(Q_n)}(g)$ equals the count $W_P(g)$ of
   Hamiltonian paths of $Q_n/\langle g \rangle$ starting in $A_g$, and
   $P_2(n) = \sum_{c=0}^{\lfloor (n-1)/2 \rfloor} 2\,\operatorname{Fix}_{\mathcal{P}(Q_n)}(g) / |C_{B_n}(g)|$.

2. **Algorithm 1: Meet-in-the-middle 8-lane 64-bit SIMD inclusion–exclusion (`path_ie_mt.c`).**
   For $M \ge 3$, evaluates
   $$W_P(g) = \sum_{\emptyset \ne S \subseteq V} (-1)^{M - |S|}
     \langle A_S^{L_1} \mathbf{1}_{S \cap A_g},\; A_S^{L_2} \mathbf{1}_S \rangle,
     \qquad L_1 = \lfloor (M-1)/2 \rfloor,\; L_2 = M - 1 - L_1,$$
   across $18$ pthreads using `uint64_t` 8-lane vectors (`vector_size(64)`) in two independent
   residues: exact modulo $2^{64}$ (`path_ie_m64`) and modulo the Mersenne prime $P_{61} = 2^{61} - 1$
   (`-DMODP`, `path_ie_mp`). The CRT modulus $2^{64}(2^{61}-1) > 2^{125}$ strictly exceeds the
   walk upper bound $M n^{M-1} \le 32 \cdot 6^{31} < 2^{85.1}$.

3. **Algorithm 2: Constant-low-mask 16-lane 32-bit SIMD full-length inclusion–exclusion (`path_ie_v16.c`).**
   An independent second C implementation using 16-lane 32-bit SIMD vectors (`K_LO = 4` low-vertex
   lanes masked via `MASK_LO`) and separated active `hi_v` / `lo_v` neighbor lists, evaluated across
   three pairwise coprime moduli $\{2^{32},\, 268{,}435{,}399,\, 268{,}435{,}367\}$ (`CRT` modulus
   $> 2^{87.9} > 32 \cdot 6^{31}$).

4. **Third independent cross-check against `experiments/2026-12-05-order-four/` (`result4_n7.txt`).**
   By reflected Gray-code doubling (`Theorem R12(2)` and `Theorem R15(5)`), each active reflection
   $g = (1^+)^f (1^-) (2^+)^c \in B_n$ lifts to the $Q_{n+1}$ Klein four-group
   $V_4 = \langle (1^+)^n(1^-),\, \tilde{g} \rangle \le B_{n+1}$, whose path count in `result4_n7.txt`
   (computed independently by `count4.c` and `count5.c`) equals $\operatorname{Fix}_{\mathcal{P}(Q_6)}(g)$:
   - `1+1+1+1+1+1-` (`187,499,658,240`) matches `P 1+1+1+1+1+1-1-/1+1+1+1+1+1+1-/1+1+1+1+1+1+1-`,
   - `1+1+1+1-2+` (`795,005,945,856`) matches `P 1+1+1+1-1-2+/1+1+1+1+1+1+1-/1+1+1+1+1-2+`,
   - `1+1-2+2+` (`1,571,210,518,784`) matches `P 1+1-1-2+2+/1+1+1+1+1+1+1-/1+1+1-2+2+`.

5. **CRT combination (`combine_paths.py`).**
   Reconstructs both independent CRT values for $1 \le n \le 6$, asserts exact equality between
   `path_ie_mt.c` and `path_ie_v16.c` on every job, asserts $\mathrm{A091299}(n-1)$ on every
   $c = 0$ job, checks integer divisibility $2\,\operatorname{Fix}_{\mathcal{P}}(g) / |C_{B_n}(g)|$,
   and writes `symmetric_paths_results.txt`.

## Environment

- Hardware: Apple M5 Pro (arm64, 18 cores, 64 GB RAM), macOS.
- Toolchain: Apple `clang` (`-O3 -Wall -Wextra`), Python 3.

## Reproduction Commands

From `projects/hypercube-gray-codes/experiments/2026-12-07-symmetric-paths/`:

```sh
python3 prep_paths.py selftest

clang -O3 -Wall -Wextra -o /tmp/path_ie_m64 path_ie_mt.c -lpthread
clang -O3 -Wall -Wextra -DMODP -o /tmp/path_ie_mp path_ie_mt.c -lpthread
clang -O3 -Wall -Wextra -o /tmp/path_ie_v16_m32 path_ie_v16.c -lpthread
clang -O3 -Wall -Wextra -DMODP=268435399u -o /tmp/path_ie_v16_p1 path_ie_v16.c -lpthread
clang -O3 -Wall -Wextra -DMODP=268435367u -o /tmp/path_ie_v16_p2 path_ie_v16.c -lpthread

for n in 1 2 3 4 5 6; do
  python3 prep_paths.py gen "$n" > "/tmp/path_jobs_n${n}.txt"
  /tmp/path_ie_m64     < "/tmp/path_jobs_n${n}.txt" > "path_n${n}_mod64.txt"
  /tmp/path_ie_mp      < "/tmp/path_jobs_n${n}.txt" > "path_n${n}_modp.txt"
  /tmp/path_ie_v16_m32 < "/tmp/path_jobs_n${n}.txt" > "path_n${n}_v16_m32.txt"
  /tmp/path_ie_v16_p1  < "/tmp/path_jobs_n${n}.txt" > "path_n${n}_v16_p1.txt"
  /tmp/path_ie_v16_p2  < "/tmp/path_jobs_n${n}.txt" > "path_n${n}_v16_p2.txt"
done

python3 combine_paths.py > symmetric_paths_results.txt
```

## Exact Summary

| $n$ | $P_2(n)$ (reversible) | $P_1(n)$ (rigid) | $P(n) = P_1(n) + P_2(n)$ (total) | $\mathrm{A284673}(n)$ |
|---:|---:|---:|---:|---:|
| $1$ | $1$ | $0$ | $1$ | $1$ |
| $2$ | $1$ | $0$ | $1$ | $4$ |
| $3$ | $3$ | $0$ | $3$ | $72$ |
| $4$ | $24$ | $107$ | $131$ | $45{,}696$ |
| $5$ | $11{,}854$ | $24{,}408{,}091$ | $24{,}419{,}945$ | $93{,}749{,}829{,}120$ |
| $6$ | $28{,}739{,}648{,}360$ | unknown ($P_1(6) \equiv ? \pmod 2$) | unknown | divisible by $46{,}080$ |

Breakdown for $Q_6$:
- $(1^+)^5(1^-)$: $|C_{B_6}(g)| = 7{,}680$, $\operatorname{Fix}_{\mathcal{P}}(g) = 187{,}499{,}658{,}240 = \mathrm{A091299}(5)$, $48{,}828{,}036$ orbits ($= \mathrm{A342631}(5)$);
- $(1^+)^3(1^-)(2^+)$: $|C_{B_6}(g)| = 384$, $\operatorname{Fix}_{\mathcal{P}}(g) = 795{,}005{,}945{,}856$, $4{,}140{,}655{,}968$ orbits;
- $(1^+)(1^-)(2^+)^2$: $|C_{B_6}(g)| = 128$, $\operatorname{Fix}_{\mathcal{P}}(g) = 1{,}571{,}210{,}518{,}784$, $24{,}550{,}164{,}356$ orbits;
- Sum: $P_2(6) = 28{,}739{,}648{,}360 = 8 \cdot 3{,}592{,}456{,}045$.
