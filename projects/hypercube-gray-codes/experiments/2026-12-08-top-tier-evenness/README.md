# Top-tier Hamiltonian cycles by maximal dihedral class, and quotient graphs (2026-12-08)

## Purpose

Supporting computations for the attempt
[`../../attempts/2026-12-08-top-tier-evenness.md`](../../attempts/2026-12-08-top-tier-evenness.md)
on the open question whether the number O_max(n) of B_n-orbits of Hamiltonian cycles of Q_n
with the largest possible stabilizer (order 2^(⌈log₂ n⌉ + 1), Theorem R1(4)) is even for every
n ≥ 5. The program is new and shares no code with the earlier counters
(`2026-12-05-symmetric-cycles`, `2026-12-06-dihedral-check`, `2026-12-06-general-quotients`).

## Method

Notation as in the docstring of `toptier.py`. For n = 5, 6, 7 we have r = ⌈log₂ n⌉ = 3, and a
top-tier cycle has stabilizer D = ⟨h, s⟩ ≅ D_8 of order 16, with h a rotation of order 8.

1. `classes n`: lists one rotation h per signed cycle type for which ⟨h⟩ is cyclic of order
   2^r and acts freely, all reflections s with s² = 1, shs = h⁻¹ and all h^k s free, and the
   C(h)-classes of these s, computing C(h) and C(h, s) by brute force over B_n. For each class
   it enumerates G(h, s) by depth-first search over paths that meet each D-orbit once, closes
   every path under D, checks that the result is a Hamiltonian cycle, and counts the B_n-orbits
   among the cycles of G(h, s) by a canonical form of the transition word (least word under
   rotation, reversal and relabelling of coordinates in order of first appearance).
2. `pairing n`: for each class, lists every g ∈ B_n with g(Paths) = Paths or
   g(reversed Paths) = Paths, and how many of them do not normalize D (brute force over B_n).
3. `exchange n`: the Pósa-rotation exchange graph on the set T of D-transversal paths that start
   at a vertex y with s(y) adjacent to y. Rotations at the far end keep the start; a path P with
   end w has n − 1 − λ_A(w) − λ_B(w) − λ_rot(w) rotations, where λ_A, λ_B count reflections of the
   classes of s and of hs that move w to a neighbour, and λ_rot counts non-trivial rotations of D
   that do so. The program computes the orbits of N_s = {g : gs = sg, ghg⁻¹ ∈ ⟨h⟩} on T, checks
   that the action is free, and evaluates the terms of the identity in the attempt record, together
   with the number of pairs (P, A-reflection) fixed up to N_s by the reversal involution.
4. `reversal n` (added later the same day): for each such fixed pair, the element φ = h^k g that
   maps the path to its reverse, the order of ⟨h, s, φ⟩, whether it acts freely, and whether
   φ² = 1.
5. `switch n` (added later the same day): the numbers λ_A, λ_B over all vertices; for each path
   of Paths(h, s) the number a(c_0) of type-A reflections moving c_0 to a neighbour; and, when
   a(c_0) = 2, the map on B_n-orbits obtained by closing the path with the other type-A
   reflection instead of s (well defined on orbits, involution, fixed orbits).

Third attempt (two further programs, independent of `toptier.py`):

6. `parity.py` checks the steps of Theorem T of the attempt record (even number of Hamiltonian
   paths between any two vertices of a graph whose Laplacian squares to zero mod 2). Graphs are
   given by their Laplacian over F_2; Hamiltonian paths are counted directly by a subset
   dynamic program. Modes: `tree` (tree formula on random graphs), `steps K T SEED` (reduced
   formula and degree bound on random L with L² = 0, built as U S Uᵀ from a random
   self-orthogonal code), `small K` (all L with L² = 0 and rank K/2 for K = 4, 6, 8, from all
   self-dual codes and all invertible symmetric S), `al` (thresholds of Lemma A).
7. `quotient.py` builds the quotient multigraph Γ = Q_n/D for every maximal free dihedral group
   D = ⟨h, s⟩ found (h of every cycle type with a negative longest cycle of length 2^(r−1);
   s by a search over involutions with the properties of point 9 of the record), groups them
   into B_n-conjugacy classes, and computes N(D) by solving for the conjugating signed
   permutations (permutation part by propagation along the orbits of ⟨p_h, p_s⟩, translation
   part by linear algebra). Mode `classes n` prints K, the check E² = 0, the rank of E, |W|,
   the numbers of semi-edges and the stabilizer orders; mode `counts n` (n ≤ 9) adds the
   Hamiltonian path counts of Γ and O_D from the fixed-edge formula.

## Environment

- Hardware: cloud container (Linux, x86-64); run on 2026-12-08.
- Python 3 (standard library only); `quotient.py` also needs NumPy.

## Reproduction commands

From this directory:

```sh
for n in 5 6 7; do python3 toptier.py classes $n > classes_n$n.txt; done   # ~70 s
for n in 5 6;   do python3 toptier.py pairing $n > pairing_n$n.txt; done   # ~15 s
for n in 5 6 7; do python3 toptier.py exchange $n > exchange_n$n.txt; done # ~40 s
for n in 5 6 7; do python3 toptier.py reversal $n > reversal_n$n.txt; done # ~45 s
for n in 5 6 7; do python3 toptier.py switch $n > switch_n$n.txt; done     # ~150 s
(python3 parity.py tree; for K in 4 6 8; do python3 parity.py small $K; done) > parity_small.txt  # ~1 min
(python3 parity.py steps 8 300 1; python3 parity.py steps 10 200 2; \
 python3 parity.py steps 14 150 3; python3 parity.py steps 18 60 4) > parity_steps.txt             # ~1 min
python3 parity.py al > parity_al.txt                                                               # ~1 min
for n in 5 6 7 8 9; do python3 quotient.py counts $n > quotient_counts_n$n.txt; done               # ~1 min
for n in 10 11 12 13; do python3 quotient.py classes $n > quotient_classes_n$n.txt; done           # ~10 min, mostly n = 13
```

## Randomness

`parity.py` uses Python's `random` with the fixed seeds given on the command line (`steps`) or
in the program (`tree`: 1, `al`: 11). The other programs use none.

## Results

- `classes_n5.txt`, `classes_n6.txt`, `classes_n7.txt`: O_max(5) = 2, O_max(6) = 20,
  O_max(7) = 1326, both as Σ |G(h,s)| / |C(h,s)| over all classes (as in the Burnside formula of
  the earlier counters) and as the number of distinct canonical forms. These agree with
  Computation R2 and with `2026-12-06-dihedral-check`. In every class, the number of B_n-orbits
  among the cycles of G(h, s) equals 2 |G(h,s)| / |C(h,s)|, and |C(h,s)| divides |G(h,s)|:
  n = 5: 1 (one class); n = 6: 7, 3; n = 7: 60, 112, 219, 28, 104, 140 (each value listed once,
  the class of hs repeats it).
- `pairing_n5.txt`, `pairing_n6.txt`: for n = 6 the only g ∈ B_n with g(Paths) = Paths are the
  |C(h,s)| elements of C(h, s), and no g ∈ B_n maps the reversed paths onto Paths. For n = 5 there
  are such maps that do not normalize D (8 forward, 8 reversed); they exist because the quotient
  has only 2 vertices.
- `exchange_n5.txt`, `exchange_n6.txt`, `exchange_n7.txt`: N_s acts freely on T in every class;
  Σ λ_B over the N_s-orbits equals the number of B_n-orbits of the class (2; 14, 6; 120, 224, 438,
  56, 208, 280); the parity identity holds in every class; the reversal involution on pairs
  (P, A-reflection) has fixed orbits in every class (between 1 and 50; the first version of this README said 58), and half-edge orbits occur
  for n = 5 and n = 7.

- `reversal_n5.txt`, `reversal_n6.txt`, `reversal_n7.txt`: the fixed-pair counts agree with
  `exchange_n*.txt`; in every case φ² = 1 and ⟨h, s, φ⟩ has order 32 and acts freely.
- `switch_n5.txt`, `switch_n6.txt`, `switch_n7.txt`: for s = (1, …) (fixed flipped coordinate 0,
  in the 4-cycle of h), a(c_0) = 2 for every path in all classes except those where h has a
  (2−)-cycle, and there the switch is a well-defined involution on orbits without fixed orbits
  (2; 6; 120, 224, 56, 208, 280 orbits). In the classes (4−)(2−) and (4−)(2−)(1+), λ_A = λ_B = 1 at
  every vertex and a(c_0) = 1 for every path. For the other start, a(c_0) = 1 for every path.

- `parity_small.txt`: the tree formula agrees with a direct count on 200 random graphs. Among
  the matrices L with L² = 0 of rank K/2: 9 of 12 have an odd Hamiltonian path count for K = 4
  (the 4-cycles), 0 of 420 for K = 6 and 0 of 60480 for K = 8.
- `parity_steps.txt`: for every sampled L (K = 8, 10, 14, 18) the degree of the polynomial P of
  step (v) is at most ⌊rank/2⌋, and for K = 8, 10 the reduced formula of step (iv) gives the
  directly counted parity for all pairs (u, v) with the sampled u.
- `parity_al.txt`: no odd count when K − 2 ≥ 2·rank; odd counts occur just below the threshold.
- `quotient_counts_n5.txt` … `quotient_counts_n9.txt`: the fixed-edge formula gives
  Σ O_D = 2, 20, 1326, 22122320, 36777920, the known values of O_max(5..9). E² = 0 in every
  class. Per class: K, rank, |W|, stabilizers, the minimum 2-adic valuation of H(U, V) and O_D.
- `quotient_classes_n10.txt` … `quotient_classes_n13.txt`: the same structural data without
  path counts. The rank of E is K/2 in every class for n = 10, …, 13. The stabilizers in W of
  the semi-edges have odd order (on type A or on type B) in every class for n = 9, 10 and in one
  class each for n = 7, 8, 11, 12, 13; in all other classes both have even order.

## Interpretation

The counts reproduce known values and add per-class data. The outputs of `parity.py` support
the proof draft of Theorem T in the attempt record; the case K = 8, rank 4 of that theorem rests
on `parity_small.txt`. The outputs of `quotient.py` show in which classes Theorem T gives the
evenness of the class count (free action on the semi-edges) and in which it does not. The
enumeration of the groups D in `quotient.py` is not proved complete; it is supported by the
agreement of Σ O_D with the known values for n = 5, …, 9 only.
