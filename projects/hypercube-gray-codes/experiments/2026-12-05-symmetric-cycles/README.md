# Hamiltonian cycles of Q_n with stabilizer of order 8 or 16 (2026-12-05)

## Purpose

To count, for 4 ≤ n ≤ 7, the orbits of B_n = Aut(Q_n) on the Hamiltonian cycles of the
hypercube Q_n whose stabilizer has order 16 or 8 (Computation R2), and from them the residue
of a(7)/8! modulo 4 (Corollary R3). The outputs are the only evidence for R2 and the
computational input of R3.

## Method

Notation as in `../../problem.md`; N = 2^n. By Theorem R1 a stabilizer has order at most 16
for n ≤ 7, and (proof of R3 in `../../proof.md`) every Hamiltonian cycle C with
|Stab(C)| ≥ 8 is of one of two kinds:

1. **C8.** C is invariant under a cyclic group H = ⟨h⟩ ≤ B_n of order 8 that acts freely on
   the vertices and rotates C by N/8 positions.
2. **D4.** Stab(C) is exactly a dihedral group ⟨h, σ⟩ of order 8 in which h has order 4 and
   rotates C by N/4 positions, and σ reflects C.

`prep.py` lists the elements of B_n as pairs (π, t), takes one representative of each
conjugacy class (classes of B_n are given by signed cycle types), keeps the classes of
elements h of order 4 or 8 for which ⟨h⟩ acts freely on the vertices, and computes the
normalizer N(H) of H = ⟨h⟩ by testing all elements of B_n. Distinct generators of the same
H have the same signed cycle type, so the classes of free cyclic subgroups correspond to
these representatives. For order 4 it also lists every involution σ ∈ N(H) ∖ H with
σhσ = h⁻¹.

`symcycles.c` then searches, for each job:

- **C8**: for g ∈ {h, h³}, every vertex sequence c_0 = 0, c_1, …, c_(N/8 − 1) whose vertices
  lie in distinct ⟨h⟩-orbits, with consecutive vertices adjacent and c_(N/8 − 1) adjacent to
  g(c_0). Setting c_(i + kN/8) = g^k(c_i) gives a Hamiltonian cycle on which g is the forward
  rotation by N/8. Each cycle invariant under H is produced exactly once: it passes through
  0, and in exactly one of its two directions the forward rotation by N/8 is h or h³ (the
  other two generators h⁵ = (h³)⁻¹ and h⁷ = h⁻¹ give the reverse direction). For each cycle
  the program tests the 2N reflections c_i ↦ c_(t − i) for being induced by an automorphism
  (the automorphism is determined by the images of 0 and of the unit vectors, and then
  checked on all vertices), and so classifies |Stab(C)| as 8 or 16.
- **D4**: for each σ, the cycles invariant under D = ⟨h, σ⟩ with h the forward rotation by
  N/4 and σ a reflection, parametrized by a fundamental segment of length N/8 between two
  reflection axes; segments whose vertices lie in distinct D-orbits give exactly the
  D-invariant cycles. A produced cycle is kept when the rotation by N/8 is not induced by an
  automorphism, that is, when the rotation part of its stabilizer is exactly H. Such a cycle
  has stabilizer exactly D and is produced 8 times: twice (two starting points on two
  axes) for each of the four reflections of D, all of which appear in the list of σ.
  To shorten the run, `prep.py` groups the σ into orbits under conjugation by twelve
  elements of N(H) chosen with the fixed seed `random.Random(1)`; the number of cycles found
  for σ is invariant under such conjugation, so each orbit is searched once and weighted by
  its size. The total does not depend on which elements are chosen.

Every produced cycle is checked to visit N distinct vertices with consecutive vertices
adjacent. `combine.py` applies the mass formula

    #orbits with rotation part conjugate to H and |Stab| = 2^s  =  #{C : rot(C) = H, |Stab(C)| = 2^s} · 2^s / |N(H)|,

which holds because the cycles of one orbit whose rotation part is exactly H form an orbit
of N(H) with stabilizer Stab(C). It asserts that every quotient is an integer, and computes
a(n)/(|B_n| / 16) modulo 4 as #orbits(16) + 2 · #orbits(8) (proof of R3).

`symcycles.py` is a first, independent Python implementation of the same searches (without
the reduction by conjugation, removing duplicates by edge sets instead of by the multiplicity
argument). It is practical for n ≤ 6.

## Independent checks

- `brute4.py`: all Hamiltonian cycles of Q_4 by plain search, the stabilizer of each by
  testing all 384 automorphisms, and the orbits by stabilizer order. No symmetry argument is
  used.
- `brute5.c`: all Hamiltonian cycles of Q_5 by plain search (each once), the order of the
  stabilizer of each by testing all 64 dihedral relabellings; numbers of cycles by
  stabilizer order. It takes an optional prefix (0, c1, c2) so that the search can be split
  into 20 independent runs; `brute5_sum.py` adds up their outputs and converts cycles to
  orbits (an orbit with stabilizer of order s contains 3840/s cycles).
- The known values of a(n) for n = 3, …, 6 (OEIS A066037) against the residue that the
  counts predict.

## Environment

Python 3.13.18 (standard library only), gcc 13.3.0 (Ubuntu 13.3.0-6ubuntu2~24.04.1) with
`-O2`, Linux x86_64, 4 cores, in a cloud container.

## Commands

From this directory:

```sh
./run.sh 4; ./run.sh 5; ./run.sh 6        # seconds each; result_n4.txt ... result_n6.txt
./run.sh 7 4                              # about 15 minutes on 4 cores; result_n7.txt
python3 symcycles.py 6                    # Python implementation, n <= 6 (about 30 s)
python3 brute4.py                         # output: brute4_output.txt
gcc -O2 -o output/brute5 brute5.c
for c1 in 1 2 4 8 16; do for j in 0 1 2 3 4; do c2=$((c1 ^ (1 << j)))
  [ $c2 -ne 0 ] && output/brute5 $c1 $c2 > output/brute5_${c1}_$c2.txt
done; done                                # 16 non-empty runs; run them in parallel
python3 brute5_sum.py output/brute5_*.txt # output: brute5_output.txt
```

`run.sh` writes the job files and the per-job outputs to `output/`, which is not committed;
`raw_n7.txt` is a copy of `output/raw_n7.txt`.

## Randomness

`prep.py` uses `random.Random(1)` to choose the conjugating elements; the results do not
depend on the choice (see Method). No other program uses random choices.

## Results

Run date: 2026-12-05.

| n | \|B_n\| | orbits, \|Stab\| = 16 | orbits, \|Stab\| = 8 | predicted a(n)/(\|B_n\|/16) mod 4 | known value mod 4 |
|---|---|---|---|---|---|
| 3 | 48 | 0 | 1 | 2 | a(3)/3 = 2 |
| 4 | 384 | 0 | 2 | 0 | a(4)/24 = 56 ≡ 0 |
| 5 | 3840 | 2 | 16 | 2 | a(5)/240 = 3777274 ≡ 2 |
| 6 | 46080 | 20 | 568 | 0 | a(6)/2880 ≡ 0 |
| 7 | 645120 | 1326 | 4166525 | **0** | unknown |

(For n = 3 the largest rotation has order 4, so |Stab| ≤ 8; the line comes from
`python3 symcycles.py 3`.)

- The C and Python implementations agree job by job for n = 4, 5, 6.
- `brute4.py` gives 1344 cycles, orbits by stabilizer order {1: 1, 2: 3, 4: 3, 8: 2}, 9 orbits
  in total (OEIS A159344: 9).
- `brute5.c` (20 runs, four at a time, 35 minutes on the shared 4-core machine) gives
  906,545,760 cycles (= a(5)) in 237,675 orbits (OEIS A159344: 237675); orbits by
  stabilizer order: 234,543 (order 1), 3,024 (2), 90 (4), 16 (8), 2 (16). The numbers for orders 16 and 8 agree with the table
  above; the 90 orbits of order 4 agree with the count in `../2026-12-05-order-four`.
- n = 7: the C8 searches produced 16,284,096 cycles; the D4 searches produced 6,996,472,320
  triples, of which 6,993,295,872 belong to cycles whose rotation part is exactly H
  (874,161,984 cycles with stabilizer exactly ⟨h, σ⟩, counted with the weights of the
  reduction by conjugation). For each of the four C8 classes with
  cycles, the C total is exactly twice the number of cycles that the Python implementation
  finds for g = h alone (for example 2,747,136 = 2 · 1,373,568 for the class 1+1+1−4−), as
  it should be, since h and h³ are conjugate in B_n. Run time about 40 CPU minutes.
- n = 7 was run twice: once from the working copy of the programs, and once with `./run.sh 7 3`
  from the committed files (18 minutes on 3 cores). The two runs agree job by job.
- n = 7, details by class: `result_n7.txt`.

## AI involvement

The method, the programs and this record were produced by an AI system at the researcher's
request; see [`ai-contributions.md`](../../ai-contributions.md#ai-1).
