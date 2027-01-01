# Conjecture F\*: checks of the modulo 4 minor-product reduction (2026-12-31)

## Purpose

Computational checks of every step of the attempt
[`../../attempts/2026-12-31-conjecture-f-star-mod4.md`](../../attempts/2026-12-31-conjecture-f-star-mod4.md),
which reduces Conjecture F\* (for involutions moving 6, or at least 10, vertices) to the
statement that the path form of the minor-product identity has a multiple of 4 nonzero terms.
These checks are not part of the proofs, and they do not prove Conjecture F\*.

The third part of the attempt (sections 11 to 13: paths counted by the order of a and τa, the
case of odd K, the form of Θ for K = 2·rank L) has its own programs, listed separately below.
So has the fourth part (section 15: the split of Θ by τ, the pair matrix, and the count |X|
for K = 2·rank L without an automorphism).

## Programs

- `make_lists.sh OUTDIR`: compiles a copy of `../2026-12-08-top-tier-evenness/exhaust.c` with
  one added output line and writes the complete lists of graphs invariant under
  τ = (f, f+1)(f+2, f+3)⋯ with L² ≡ 0 (mod 2) for the nine cases (K, f) used below. The lists
  (up to 750,592 graphs) are not committed.
- `fstar_mod4.py`: for each graph and each pair u < v of fixed vertices, asserts Corollary 1′,
  the evenness of c_τ (m ≥ 2), the factorisation of Lemma 2 for every τ-invariant I, equation
  (2.2), n_Q ≡ 0 (mod 4) for m ≥ 3, Lemma 5 and Theorem 6 for m ∉ {1, 2, 4}; it records
  Ham(u, v) mod 4, |X| mod 4 and, for m = 4, the number of I_F with INV(I_F) ≢ 0 (mod 4).
  Integer determinants are computed exactly (Bareiss) for the τ-invariant I, and for all I
  when the environment variable `FULL` is set; Hamiltonian paths by a subset dynamic program.
  Mode `nosym` takes random graphs with L² ≡ 0 and no involution.
- `oddk.py`: for K = 2ρ + 1, asserts Proposition 8 (|X| ≡ (ρ + 1)z (mod 4)) for all pairs of
  vertices and records z mod 2.
- `zcount.py ρ SEED TRIALS`: counts z for random self-orthogonal even codes of dimension ρ and
  length 2ρ + 1.
- `betacheck.py s SEED`: n_Q and the matrix β of Lemma 3b for random self-dual codes of length
  2s.

- `lift_k2r.py K f CODES SEED [d4] [MAXPAIRS]` (section 10 of the record): random τ-invariant
  self-dual codes of length K = 2r with a basis permuted by τ (with `d4`: no words of weight
  2), a random τ-invariant S, a τ-adapted and a random integer lift; for each pair of fixed
  vertices asserts that Φ has even diagonal and even symmetric part, P ≡ 2⟨S⁻¹, ψ⟩ (mod 4),
  and, for the τ-adapted lift, that ψ is π-invariant and P ≡ Ham(u, v) (mod 4) (Lemma 9);
  records whether (10.2) holds and Ham(u, v) mod 4.
- `lowrank.py PATH K f [STEP]`: rank of L and Ham(u, v) mod 4 for a graph list; asserts
  Corollary 10 when m ≥ 2.
- `quotient_involutions.py N`: for the quotient graphs Γ_odd of the hypercube question (class
  enumeration of `../2026-12-08-top-tier-evenness/quotient.py`), the rank of L and the number
  of vertices moved by the involutions of W that fix a pair (U, V) with U ∈ A_odd, V ∈ B_odd.

Python 3 standard library; `betacheck.py` and `quotient_involutions.py` also use numpy, and the random mode of
`fstar_mod4.py` imports the generator of `../2026-12-08-top-tier-evenness/fixedpairs.py`.

Programs for the third part of the record (sections 11 to 13; Python 3 standard library, and a
C compiler for `theta_direct.c`):

- `theta_order.py SEED`: Lemma H′ on random graphs with random diagonals (no hypothesis on the
  Laplacian), Lemma H and Theorem H on random graphs with an involution.
- `odd_graph_theta.py S SEED GRAPHS QUADS`: equation (12.1) and Lemma H′ on random graphs with
  L² ≡ 0 and K = 2S − 1 vertices, built from a random self-dual code of length 2S.
- `selfdual_theta.py S SEED CODES TUPLES [MIND]`: for random self-dual codes of length 2S and
  random five coordinates, asserts Lemma 12.2 (a) and (b), the expansion after (CB) in the
  proof of Lemma 12.4, and Lemma 12.4; reports how often Θ = 1 and how often #𝒜 is odd.
- `theta_direct.c`, `theta_direct.py S SEED CODES TUPLES MIND`: direct evaluation of Θ for
  larger samples (observation (12.6)). Build with `cc -O2 -o theta_direct theta_direct.c`;
  the binary is not committed.
- `extremal_types.py S SEED CODES TUPLES KMAX`: parities of the numbers of extremal subcodes of
  each type of k coordinates (observation (12.7)).
- `even_graph_theta.py RHO SEED GRAPHS QUADS`: equations (13.1), (13.2) and Lemma 13.3 on random
  graphs with L² ≡ 0 and K = 2·RHO = 2·rank L.
- `even_tau_split.py K F CODES SEED [d4]`: for random τ-invariant self-dual codes and forms
  (generator of `lift_k2r.py`), the four parts of Θ_L(a, τa) of observation (13.4).

Programs for the fourth part of the record (section 15; Python 3 standard library, except
that `quotient_pair_rank.py` uses numpy through `quotient_involutions.py`):

- `inv_split.py`: for graphs with an involution, asserts Proposition 15.1 (i) to (iii),
  Ham(u, v) ≡ 2Θ^inv + |𝒢| (mod 4) for m ≥ 2, both factorisations of Lemma 15.2 for every
  τ-invariant index set, Q² = 0 when L² ≡ 0, and for odd m ≥ 3 that Φ = 0 (Lemma 15.3) and
  Θ^inv = 0 (Theorem 15.4). Modes: `file PATH K f [STEP]` (a list of `make_lists.sh`),
  `random K f TRIALS SEED` (random graphs with L² ≡ 0), `code K f CODES SEED [d4] [full]`
  (random graphs with K = 2·rank L from the generator of `lift_k2r.py`; with `full` only
  those whose pair matrix has rank m/2), `general K f TRIALS SEED` (random τ-invariant
  graphs with a random diagonal, no condition on the Laplacian).
- `pair_phi.py all M | random M CODES SEED`: the sum Φ for symmetric M × M matrices Q with
  Q² = 0 (all of them for M ≤ 6, or random ones of rank ⌊M/2⌋). Asserts Lemma 15.3 and the
  two steps of its proof, and for even M with rank Q = M/2 the formula Φ = Φ₁ + Φ₁ᵗ of the
  record; reports how often Φ ≠ 0.
- `closed_count.py K F CODES SEED [d4]`: random τ-invariant self-dual codes with τ-invariant
  forms (generator of `lift_k2r.py`). Asserts Remark 15.6 for the sets 𝒢₂, 𝒢₁ and X, and
  Corollary 15.5; reports the four parts of observation (13.4) and |𝒢₂|, |𝒢₁|, |X| mod 4.
- `quotient_pair_rank.py N [split]`: rank of the pair matrix Q for the involutions of the
  hypercube quotient graphs (enumeration of `quotient_involutions.py`); with `split`
  (feasible for N = 8) it also calls the checks of `inv_split.py` for every pair of fixed
  vertices. For this, `quotient_involutions.py` was reorganised into a generator
  `classes(N)` and a function `run(N)`; its printed output is unchanged (reproduced
  byte for byte for N = 7 to 11).
- `comp_bases.py all K | random K N SEED`: Lemma 15.7 (a) with exact integer determinants
  and Lemma 15.7 (b), for all binary K × 2K matrices (K ≤ 3) or random ones.
- `x_forms.py RHO SEED CODES PAIRS FORMS [MIND]`: for random self-dual codes of length
  2·RHO and random symmetric forms, asserts the steps of the proofs of Theorem 15.8 and
  Proposition 15.10 (seven groups of assertions, listed in its header).
- `x_nosym.py RHO SEED CODES PAIRS [MIND] [anyform] [golay] [code=NAMES]`: |X_ρ| and |X_{ρ−1}|
  modulo 4 for a self-dual code with a symmetric form and no automorphism (random codes, the
  extended Golay code, or direct sums of the codes i2, e8, e7e7, dN); asserts Remark 15.6
  for X_ρ and X_{ρ−1}, and for RHO ≤ 6 the agreement with the direct count from the minors
  of L.
- `g_nosym.py RHO SEED CODES QUADS [MIND]`: |𝒢₂| and |𝒢₁| modulo 4 without an automorphism
  (no assertion).

## Runs and outputs

| Command | Output | Pairs (u, v) checked |
|---|---|---|
| `fstar_mod4.py file g_7_3.txt 7 3` (all 240 graphs) | `check_7_3.txt` | 720 |
| `fstar_mod4.py file g_8_2.txt 8 2` (all 1,408) | `check_8_2.txt` | 1,408 |
| `fstar_mod4.py file g_8_4.txt 8 4` (all 3,584) | `check_8_4.txt` | 21,504 |
| `fstar_mod4.py file g_9_1.txt 9 1` (all 2,688; no pair) | `check_9_1.txt` | 0 |
| `fstar_mod4.py file g_9_3.txt 9 3` (all 4,864) | `check_9_3.txt` | 14,592 |
| `fstar_mod4.py file g_10_2.txt 10 2 20` (every 20th) | `check_10_2_step20.txt` | 2,663 |
| `fstar_mod4.py file g_10_4.txt 10 4 40` (every 40th) | `check_10_4_step40.txt` | 19,512 |
| `fstar_mod4.py file g_11_3.txt 11 3 300` (every 300th) | `check_11_3_step300.txt` | 2,244 |
| `fstar_mod4.py random 12 2 150 1`, `random 12 6 150 4`, `random 13 3 60 3`, `random 14 2 60 2` | `check_random_*.txt` | see files |
| `fstar_mod4.py nosym 8 30 1` | `nosym_8.txt` | 840 |
| `oddk.py g_7_3.txt 7`, `oddk.py g_9_3.txt 9`, `oddk.py g_11_3.txt 11 100`, `oddk.py g_11_5.txt 11 400 5` | `oddk_*.txt` | see files |
| `zcount.py 5 1 300`, `zcount.py 9 2 40`, `zcount.py 3 3 200` | `zcount.txt` | see file |
| `betacheck.py s 1` for s = 2, 3, 4 | `betacheck.txt` | – |
| `lift_k2r.py K f CODES SEED [d4] [MAXPAIRS]` for the 13 cases of the table in section 10 of the record (K, f, CODES, SEED and d4 in the first line of each output; MAXPAIRS 6 for K = 16, 3 for K = 18, none otherwise) | `lift_*.txt` | 1,619 per lift |
| `lowrank.py g_7_3.txt 7 3`, `g_8_4.txt 8 4`, `g_10_2.txt 10 2 20`, `g_11_3.txt 11 3 300` | `lowrank_*.txt` | see files |
| `quotient_involutions.py N` for N = 7, …, 11 | `quotient_involutions_n*.txt` | – |

Runs for the third part (each output file is the concatenated output of the commands listed):

| Commands | Output | Result |
|---|---|---|
| `theta_order.py 1` | `theta_order.txt` | 18,400 cases of Lemma H′ and 8,320 of Lemma H and Theorem H, all hold |
| `odd_graph_theta.py 3 1 40 20`, `4 2 60 30`, `5 3 40 30`, `6 4 20 20` | `odd_graph_theta.txt` | 4,200 cases, all hold; Θ = 1 occurs only for K = 7 |
| `selfdual_theta.py 3 1 20 30`, `4 2 20 40`, `4 3 10 40 4`, `5 4 20 40`, `6 5 20 40`, `6 6 10 40 4`, `7 7 12 30`, `8 8 12 30`, `8 9 8 30 4`, `10 10 3 20 4` | `selfdual_theta.txt` | 4,820 samples, all assertions hold; Θ = 1 and odd #𝒜 occur only for S = 4 |
| `theta_direct.py 4 1 20 50 0`, `5 2 20 50 0`, `6 3 30 100 0`, `7 4 20 60 0`, `8 5 30 100 0`, `8 6 30 100 4`, `9 7 20 50 0`, `10 8 30 60 0`, `10 9 20 60 4`, `12 10 12 25 0`, `12 11 8 25 4` | `theta_direct.txt` | Θ = 1 in 158 of 1,000 samples for S = 4 and in none of the 15,700 samples for S = 5 to 12 |
| `extremal_types.py 4 1 2 40 4`, `6 2 3 40 6`, `8 3 4 40 7`, `10 4 2 40 7` | `extremal_types.txt` | all types even for k ≤ S/2 when S = 6, 8, 10 |
| `even_graph_theta.py 3 1 40 20`, `4 2 40 30`, `5 3 30 30`, `6 4 12 20`, `7 5 4 10` | `even_graph_theta.txt` | 3,180 cases, all hold; Θ = 1 occurs for every RHO (no involution imposed) |
| `even_tau_split.py 8 4 40 1`, `8 2 40 2`, `10 4 30 3`, `10 2 30 4`, `12 6 15 5`, `12 4 12 6`, `12 2 12 7`, `12 8 12 19 d4`, `14 10 10 18 d4`, `16 12 8 20 d4`, `12 4 12 11 d4`, `14 6 10 14 d4`, `16 4 8 16 d4`, `16 8 8 17 d4`, `18 6 4 21 d4` | `even_tau_split.txt` | all four parts vanish for the 1,113 pairs with m ≥ 3; single parts are nonzero for m = 2 at K = 8 and K = 12 |

These runs of the third part took roughly 15 minutes together (not timed precisely). The samples are random and small compared with the
number of codes; observation (12.6) is not proved by them. For S = 12 the 20 codes are random
codes (with 0 to 14 words of weight 4), not extremal codes such as the Golay code.

Runs for the fourth part (each output file is the concatenated output of the commands
listed, in this order; every run ends with "all assertions passed", except `g_nosym.py`,
which asserts nothing):

| Commands | Output | Result |
|---|---|---|
| `inv_split.py file g_7_3.txt 7 3`, `file g_8_2.txt 8 2`, `file g_8_4.txt 8 4`, `file g_9_3.txt 9 3`, `file g_10_2.txt 10 2 20`, `file g_10_4.txt 10 4 40`, `file g_11_3.txt 11 3 300`, `file g_11_5.txt 11 5 400`; `random 12 2 60 1`, `random 12 6 40 2`, `random 13 3 60 3`, `random 14 2 30 4`; `code 12 2 30 1`, `code 12 6 20 2`, `code 12 4 20 4 d4`, `code 14 4 12 3`, `code 14 6 8 5 d4`, `code 16 2 6 6`; `general 8 2 300 1`, `general 8 4 300 4`, `general 9 3 200 2`, `general 10 2 100 3`; `code 12 4 60 33 full`, `code 14 2 300 31 full`, `code 16 4 40 32 full`, `code 18 6 4 35 full`, `code 18 2 40 34 full` | `inv_split.txt` | 83,931 pairs (u, v) with L² ≡ 0: for m ≥ 3 (61,707 pairs) always Θ^inv = 0, \|𝒢\| ≡ 0 and Ham ≡ 0 (mod 4); for m = 2 all four combinations occur. 2,800 pairs in mode `general`: all combinations occur for m = 2, 3, 4 |
| `pair_phi.py all M` for M = 2, …, 6; `random 7 200 1`, `random 8 60 2`, `random 9 60 3`, `random 10 20 4`, `random 11 12 5` | `pair_phi.txt` | Φ = 0 for every odd M ≥ 3; Φ ≠ 0 for some Q of rank M/2 for every even M (9 of 12 for M = 4, 120 of 420 for M = 6) |
| `closed_count.py 8 4 40 1`, `12 8 6 2`, `10 4 30 3`, `12 6 12 4`, `12 4 12 5 d4`, `14 4 8 6`, `14 8 4 7`, `16 8 3 8 d4`, `16 4 4 9 d4`, `10 6 40 10`, `10 2 20 12`, `14 2 6 13`, `14 6 6 14`, `18 12 2 15`, `18 8 1 16` | `closed_count.txt` | all four parts vanish for the 976 pairs with m ≥ 3; for m = 2 single parts are nonzero for 6 of 240 pairs (K = 8), 28 of 600 (K = 10), 0 of 168 (K = 12) |
| `quotient_pair_rank.py 8 split`, `11`, `12`, `13` | `quotient_pair_rank.txt` | table of pair-matrix ranks in section 15 of the record |
| `comp_bases.py all 1`, `all 2`, `all 3`, `random 4 300 1`, `random 5 100 2`, `random 6 30 3`, `random 7 6 4` | `comp_bases.txt` | the identity holds in every case; the number of complementary pairs of bases is ≡ 0 (mod 4) for K ≥ 2 and can be ≡ 4 (mod 8) |
| `x_forms.py 3 1 40 15 4`, `4 2 40 10 4`, `5 3 30 8 4`, `6 5 20 6 3`, `6 6 10 6 3 4`, `7 7 8 5 3`, `7 8 6 5 3 4`, `8 9 5 4 2`, `8 10 4 4 2 4`, `9 11 3 3 2`, `9 12 2 3 2 4`, `10 13 2 2 1 4` | `x_forms.txt` | \|X_ρ\| ≡ 0 (mod 4) for RHO = 5, 7, 9; for RHO = 6, 8, 10 no odd intersection among 65,160 and N₃ always even; for RHO = 4 odd intersections (1,560 of 16,110) and \|X_ρ\| ≡ 2 occur |
| `x_nosym.py` with the 44 argument lists given below | `x_nosym.txt` | \|X_ρ\| ≡ \|X_{ρ−1}\| ≡ 0 (mod 4) in all 11,457 samples with RHO = 5 to 12; the residue 2 occurs for RHO = 3 (268 of 600) and RHO = 4 (96 of 800, and 150 of 800 with arbitrary forms) |
| `g_nosym.py 4 1 40 20`, `5 2 40 20`, `6 3 20 20`, `7 4 10 20`, `8 5 8 12`, `8 6 8 12 4` | `g_nosym.txt` | \|𝒢₂\| + \|𝒢₁\| ≡ 2 (mod 4) occurs for every RHO (for example 91 of 800 for RHO = 5) |
| `fstar_mod4.py nosym 10 40 1` | `nosym_10.txt` | \|X\| ≡ 0 (mod 4) for all 1,800 pairs; Ham ≡ 2 for 56 |
| `fstar_mod4.py nosym 12 10 2` | `nosym_12.txt` | \|X\| ≡ 0 and Ham ≡ 0 (mod 4) for all 660 pairs |

Argument lists of the 44 runs of `x_nosym.py` (RHO SEED CODES PAIRS, then options), in the
order of `x_nosym.txt`: `3 1 40 15`; `4 2 40 20`; `5 3 40 20`; `6 4 40 20`; `6 5 20 20 4`;
`7 6 20 20`; `7 7 10 20 4`; `8 8 12 12`; `8 9 12 12 4`; `9 10 12 10`; `9 11 12 10 4`;
`10 12 8 6`; `10 13 8 6 4`; `11 14 5 4 4`; `12 15 3 3 4`; `5 16 40 20 anyform`;
`6 17 20 20 anyform`; `7 18 10 20 anyform`; `8 19 8 12 4 anyform`; `12 20 6 2 golay`;
`12 21 2 2 golay anyform`; `4 22 40 20 anyform`; `10 23 4 6 4 anyform`; `5 24 20 45 code=i2+e8`;
`5 25 20 45 code=i2+e8 anyform`; `6 26 10 66 code=d12`; `6 27 10 66 code=d12 anyform`;
`6 28 6 66 code=i2+i2+e8`; `7 29 6 91 code=e7e7`; `7 30 4 91 code=e7e7 anyform`;
`7 31 4 91 code=i2+d12`; `8 32 3 120 code=d16`; `8 33 3 120 code=e8+e8`;
`8 34 2 120 code=d16 anyform`; `8 35 2 120 code=e8+e8 anyform`; `8 36 2 120 code=i2+e7e7`;
`9 37 2 60 code=i2+d16`; `9 38 2 60 code=i2+e8+e8`; `10 39 2 30 code=d20`;
`10 40 2 30 code=e8+d12`; `10 41 2 30 code=d20 anyform`; `12 42 1 6 code=d24`;
`12 43 1 6 code=e8+e8+e8`; `12 44 1 6 code=d12+d12`. The first line of every block of the
output repeats these values.

Notes on the fourth part. The samples are random and small; observation (15.11) is not
proved by them. The 40 graphs of `nosym_10.txt` have ranks 2 (1 graph), 3 (4), 4 (21) and 5
(14), and the 10 graphs of `nosym_12.txt` have ranks 4 (1), 5 (6) and 6 (3); only those of
rank K/2 test Theorem 15.8, since X is empty for the others. These ranks were recomputed
from the seeds and are not printed by the program. The runs with RHO = 12 of `x_nosym.py`
need several gigabytes of memory. The runs were not timed precisely; single runs took from
a few seconds to several minutes. Exploratory programs for the routes listed as "tried"
in section 15 of the record were not kept.

`FULL=1 fstar_mod4.py file g_8_2.txt 8 2 7` (every 7th graph, all integer determinants) was
also run and passed; its output is not kept. Every run ended with "all assertions passed". No
count Ham(u, v) ≢ 0 (mod 4) occurred with m ≥ 3. In the cases with m = 4 ((10, 2) and
(11, 3), 4,907 pairs; (9, 1) has no pair of fixed vertices), no I_F with INV(I_F) ≢ 0
(mod 4) occurred and Ham ≡ |X| (mod 4) held for every pair, which Theorem 6 does not cover
for m = 4. With m = 2, n_Q = 2 occurs, as Lemma 3a predicts, and the counts ≡ 2 (mod 4) of
the exhaustive search of 2026-12-08 reappear (48 pairs for (7, 3), 672 for (8, 4)).

Limitations: the samples for K ≥ 12 are random and small; the random generator did not
produce rank Q = 3 for m = 6, so Lemma 3b for s ≥ 3 is tested only by `betacheck.py`.

## Environment

Cloud container, 4 cores; Python 3.13.18, numpy 2.5.3, gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0. Random seeds are the
last arguments of the commands above. Running time of all runs together: about 30 minutes.
