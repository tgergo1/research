# Conjecture F\*: checks of the modulo 4 minor-product reduction (2026-12-31)

## Purpose

Computational checks of every step of the attempt
[`../../attempts/2026-12-31-conjecture-f-star-mod4.md`](../../attempts/2026-12-31-conjecture-f-star-mod4.md),
which reduces Conjecture F\* (for involutions moving 6, or at least 10, vertices) to the
statement that the path form of the minor-product identity has a multiple of 4 nonzero terms.
These checks are not part of the proofs, and they do not prove Conjecture F\*.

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
