# Conjecture F\*: checks of the modulo 4 minor-product reduction (2026-12-31)

## Purpose

Computational checks of every step of the attempt
[`../../attempts/2026-12-31-conjecture-f-star-mod4.md`](../../attempts/2026-12-31-conjecture-f-star-mod4.md),
which reduces Conjecture F\* (for involutions moving 6, or at least 10, vertices) to the
statement that the path form of the minor-product identity has a multiple of 4 nonzero terms.
These checks are not part of the proofs, and they do not prove Conjecture F\*.

The third part of the attempt (sections 11 to 13: paths counted by the order of a and τa, the
case of odd K, the form of Θ for K = 2·rank L) has its own programs, listed separately below.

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

These runs took roughly 15 minutes together (not timed precisely). The samples are random and small compared with the
number of codes; observation (12.6) is not proved by them. For S = 12 the 20 codes are random
codes (with 0 to 14 words of weight 4), not extremal codes such as the Golay code.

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
