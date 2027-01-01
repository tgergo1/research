# Conjecture F\*: checks of the proof through the triple intersection form (2027-01-01)

## Purpose

Computational checks of every step of the attempt
[`../../attempts/2027-01-01-conjecture-f-star-triple-form.md`](../../attempts/2027-01-01-conjecture-f-star-triple-form.md)
("the record"), which proves, as an unreviewed draft, that for a binary self-dual code of
length 2ρ with ρ even and ρ ≥ 6 five numbers of sets of coordinates are even (Theorem 1 of
the record), and derives from this two cases of Conjecture F\*. The checks are not part of
the proofs. For ρ = 6 the enumeration below is complete, so Theorem 1 holds for ρ = 6
independently of the written proof; for ρ ≥ 8 the checks are samples.

## Programs

Python 3, standard library only. Codes are lists of integers (bit p = coordinate p).

- `sdcode.py`: library. Named self-dual codes (i₂, e₈, e₇e₇, d_N, the extended Golay code and
  their sums; the constructions of `../2026-12-31-f-star-mod4/x_nosym.py`), random self-dual
  codes from a walk through neighbours (with `MIND` = 4: without words of weight 2), brackets
  [I], sums over J of products of brackets, the minimal words of weight ρ, the forms
  B_c(a, b) = |a ∩ b ∩ c| mod 2, and the ranks of these forms bordered by two functionals. Run
  as a program it performs a self-test.
- `five_types.py RHO SEED CODES TUPLES MIND [NAMES]`: for random tuples of six coordinates,
  asserts the reductions of Lemma 6, Proposition 15.10 (c) and Lemma 12.4 of the record of
  2026-12-31, and, for ρ ≥ 6, that N_A, N_B, N_C, N_D, N_E and Θ are even.
- `triple_form.py RHO SEED CODES MIND [NAMES]`: asserts Lemma 4, the rank formula and the
  description of the minimal words of Lemma 7, the identity p = λx′ of Lemma 9 at every word,
  the degree bound of Lemma 9, and Theorem 1 (iii) for random point conditions.
- `bordered.py RHO SEED CODES PAIRS POINTS MIND [NAMES]`: asserts Lemma 10 (the three cases
  of (a) and the identity p̂ = μ̃x̂ at every word, the degree bound) and Lemma 11 and the
  identity of step (5.5) at every word for random points.
- `chain.py RHO SEED CODES TUPLES MIND [NAMES]` (ρ ≥ 6): asserts Steps 2 to 4 and the steps
  (5.1) to (5.9) of the proof of Theorem 1, with the polynomial values at the word 0.
- `exhaustive12.py [SAMPLES]`: lists all self-dual codes of length 12 by closing the sum of
  six copies of i₂ under the neighbour relation, asserts that their number is
  75,735 = 3 · 5 · 9 · 17 · 33 and that SAMPLES codes built from random chains of
  self-orthogonal codes are in the list, and asserts for every code Theorem 1 (i), (ii),
  (iii) and the evenness of Θ (for one tuple of coordinates, which suffices because the set
  of all codes is invariant under permutations of the coordinates).
- `run_all.sh`: regenerates all recorded outputs (about 2 minutes).

Each program states in its docstring which statement of the record each output tag refers
to.

## Runs and outputs

All runs are those of `run_all.sh`; the seeds are fixed, and a second complete run
reproduced every output file byte for byte. Every run ends with "all assertions passed".

| Output | Commands | Content |
|---|---|---|
| `selftest.txt` | `sdcode.py` | self-test: numbers of minimal words of weight ρ of e₈, d₁₂, the Golay code and i₂⁴ (14, 32, 2576, 0); the sums over J against their definition |
| `five_types.txt` | `five_types.py` with (RHO SEED CODES TUPLES MIND NAMES) = (4 1 6 30 0 e8,i2x4), (4 5 4 40 4), (6 2 6 20 0 d12,i2+i2+e8,i2x6), (6 6 6 30 4), (8 3 6 10 4 d16,e8+e8,i2+e7e7,i2+i2+d12,i2x4+e8), (8 7 8 10 0), (10 4 4 4 4 d20,e8+d12,i2x3+e7e7,i2+i2+d16), (10 8 4 4 0), (12 5 2 3 4 golay,d24,e8+e8+e8,d12+d12) | ρ = 4: 400 tuples on 12 codes, the reductions hold, N_A, N_B, N_C are odd in 182, 121, 93 tuples and N_D, N_E in none. ρ = 6, 8, 10, 12: 616 tuples on 52 codes, all five numbers and Θ even; T₂ odd in 35 |
| `triple_form.txt` | `triple_form.py` with (RHO SEED CODES MIND NAMES) = (4 1 4 0 e8,i2x4), (6 2 6 0 d12,i2+i2+e8,i2x6), (6 6 6 4), (8 3 6 4 d16,e8+e8,i2+e7e7,i2+i2+d12), (8 7 8 0), (10 4 4 4 d20,e8+d12,i2x3+e7e7,i2+i2+d16), (10 8 4 0), (12 5 2 4 golay,d24,e8+e8+e8,d12+d12) | 57 codes, 42,528 words, 78,312 brackets for Lemma 4 (c); 15,840 counts with at most ρ/2 + 1 point conditions, all even; with ρ/2 + 2 conditions, 281 of 3,060 odd; largest degree of the indicator of the minimal words: 1, 2, 3, 4 for ρ = 6, 8, 10, 12 (and 3 for ρ = 4) |
| `bordered.txt` | `bordered.py` with (RHO SEED CODES PAIRS POINTS MIND NAMES) = (6 2 6 10 3 0 d12,i2+i2+e8,i2x6), (6 6 6 10 3 4), (8 3 6 6 2 4 d16,e8+e8,i2+e7e7,i2+i2+d12), (8 7 8 6 2 0), (10 4 3 4 1 4 d20,e8+d12,i2x3+e7e7), (10 8 3 4 1 0), (12 5 1 2 1 4 golay,d24,d12+d12) | 46 codes, 79,468 words for Lemma 10; 216,117 assertions for Lemma 11 and step (5.5); degrees of μ̃ at most ρ/2 − 3, attained |
| `chain.txt` | `chain.py` with (RHO SEED CODES TUPLES MIND NAMES) = (6 2 6 20 0 d12,i2+i2+e8,i2x6), (6 6 6 30 4), (8 3 6 8 4 d16,e8+e8,i2+e7e7,i2+i2+d12), (8 7 8 8 0), (10 4 3 4 4 d20,e8+d12,i2x3+e7e7), (10 8 3 4 0), (12 5 1 2 4 golay,d24,d12+d12) | 548 tuples on 46 codes; every step holds; T₂, m₂, Γ(zw; uv \| x̄ȳ) and Ω are odd in 34, 72, 42 and 68 tuples, so none of them is even by itself |
| `exhaustive12.txt` | `exhaustive12.py 2000` | 75,735 codes (54,945 with a word of weight 2, 20,790 of minimum weight 4); N_A, …, N_E, Γ(01; 23 \| 4), Γ(01; 23 \| 4̄) and Θ even for every code; the indicator of the minimal words of weight 6 has degree at most 1 for every code (32 such words in each code of minimum weight 4, none in the others); residues 2 modulo 4 occur for N_A, N_B, N_C, Γ and Θ, not for N_D and N_E |

## Limits

- For ρ ≥ 8 the codes and tuples are samples. The named codes include the extended Golay
  code and the codes d₂₄, e₈³, d₁₂² for ρ = 12, with few tuples each.
- The programs test the statements of the record on codes; they do not count Hamiltonian
  paths. The passage from Theorem 1 to graphs (Corollaries 2 and 3 of the record) rests on
  the record of 2026-12-31, whose checks are in `../2026-12-31-f-star-mod4/`.
