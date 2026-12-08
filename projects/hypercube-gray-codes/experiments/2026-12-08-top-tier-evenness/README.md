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

Fourth attempt (two further programs):

8. `oddpart.py` (uses `quotient.py`) computes, for every conjugacy class of groups D, the
   subgroup W⁺ of W = N(D)/D that preserves the two classes of reflections, the kernel W_0 of
   the action of W on the vertices of Γ, the components and degrees of Γ_odd (edges of odd
   multiplicity), the vertices with an odd number of semi-edges of each type, and the 2-parts
   of the pointwise stabilizers of pairs of such vertices; it prints which criterion of the
   record (point 11, 13(b), 13(c)) gives the evenness of O_D. Mode `check n` (n ≤ 9) adds the
   totals T and T_odd of point 13 modulo 2|W_2| and the minimum 2-adic valuations of the path
   counts of Γ_odd (path counts modulo 2^64, by a subset dynamic program in NumPy).
9. `fixedpairs.py K F TRIALS SEED` samples graphs with L² = 0 (mod 2) invariant under an
   involution with F fixed vertices (L = U S Uᵀ from an invariant self-orthogonal code and an
   invariant symmetric S) and reports the minimum 2-adic valuation of the Hamiltonian path
   counts between two fixed vertices (Conjecture F of the record).

Follow-up to the fourth attempt (three further programs; `fixedpairs.py` gained the option
`show`):

10. `groupform.py` tests, on 16-vertex graphs, whether 2|P| divides the number of Hamiltonian
    u–v paths when L² = 0 (mod 2) and P is a 2-group of automorphisms fixing u and v: mode
    `cayley` on all Cayley graphs of Z_2^4 (P from the linear maps fixing the connection set
    and v), mode `perturbed SEED T` on graphs obtained from them by toggling cliques on
    P-orbits of kernel vectors of L.
11. `split.py K F TRIALS SEED` evaluates the tree formula exactly on the sampled graphs of
    `fixedpairs.py` and reports the two terms of point 17 of the record (free orbits of sets Y
    modulo 2, sum over invariant sets Y modulo 4), for the pairs (0, v) of fixed vertices.
12. `hidden.py n` (n ≤ 9) computes Aut(Γ_odd) by backtracking and compares it with the image
    of W: orders, stabilizers of the pairs (U, V), automorphisms exchanging U and V.

13. `exhaust.c` (C, no dependencies) enumerates all simple graphs on K vertices that are
    invariant under an involution with F fixed vertices and whose Laplacian satisfies L² = 0
    over F_2, and counts the Hamiltonian paths between every two fixed vertices (dynamic
    program over vertex subsets). Mode `rows` completes L row by row, solving at each row the
    linear system that L² = 0 imposes on the new entries; every graph reached is tested again
    in full. Mode `brute` runs through all invariant graphs and is used as a check. Optional
    arguments `PARTS PART` split the enumeration by the first row. It reproduces exhaustive
    searches reported by the researcher (attempt record, point 20) and extends them.

## Environment

- Hardware: cloud container (Linux, x86-64); run on 2026-12-08.
- Python 3 (standard library only); `quotient.py` also needs NumPy.
- `exhaust.c`: a C compiler with the GCC bit builtins (run here with gcc 13.3.0, `-O2`).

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
 python3 parity.py steps 14 150 3; python3 parity.py steps 18 60 4; \
 python3 parity.py steps 6 300 5; python3 parity.py steps 10 400 6; \
 python3 parity.py steps 12 300 7) > parity_steps.txt
python3 parity.py al > parity_al.txt                                                               # ~1 min
for n in 5 6 7 8 9; do python3 quotient.py counts $n > quotient_counts_n$n.txt; done               # ~1 min
for n in 10 11 12 13; do python3 quotient.py classes $n > quotient_classes_n$n.txt; done           # ~10 min, mostly n = 13
for n in 6 7 8 9; do python3 oddpart.py check $n > oddpart_check_n$n.txt; done
for n in 10 11 12 13; do python3 oddpart.py classes $n > oddpart_classes_n$n.txt; done             # ~2 min
(python3 fixedpairs.py 8 2 300 5; python3 fixedpairs.py 8 4 300 6; python3 fixedpairs.py 10 2 300 7; \
 python3 fixedpairs.py 10 4 300 1; python3 fixedpairs.py 12 2 200 8; python3 fixedpairs.py 12 4 200 2; \
 python3 fixedpairs.py 12 6 200 3; python3 fixedpairs.py 14 4 100 9; python3 fixedpairs.py 14 6 100 4) > fixedpairs.txt
(for a in "8 6 300 11" "10 8 300 12" "12 10 200 13" "10 6 300 14 show" "12 8 300 15 show" "14 10 150 16" \
 "12 6 300 17" "14 8 200 18" "14 6 200 19" "16 8 60 20"; do python3 fixedpairs.py $a; done) > fixedpairs_more.txt
python3 groupform.py cayley > groupform_cayley.txt                                                  # ~2 s
python3 groupform.py perturbed 1 600 > groupform_perturbed.txt                                      # ~12 s
(python3 split.py 8 4 80 3; python3 split.py 10 2 100 2; python3 split.py 10 4 100 1; python3 split.py 10 6 100 5; \
 python3 split.py 12 2 60 6; python3 split.py 12 4 60 4; python3 split.py 12 6 60 7; python3 split.py 14 4 30 8; \
 python3 split.py 14 6 30 9; python3 split.py 12 8 100 10; python3 split.py 14 8 40 11) > split.txt
for n in 7 8; do python3 hidden.py $n > hidden_n$n.txt; done                                        # ~4 s
gcc -O2 -o exhaust exhaust.c
(for a in "8 2" "9 3"; do ./exhaust brute $a; done; \
 for K in 5 6 7 8 9 10; do for f in $(seq $((K-2)) -2 2); do ./exhaust rows $K $f; done; done; \
 ./exhaust rows 11 5; ./exhaust rows 11 3; ./exhaust rows 11 7) > exhaust.txt                       # ~20 min
for f in 2 4 6; do for p in 0 1 2 3; do ./exhaust rows 12 $f 4 $p; done; done > exhaust_k12.txt     # ~75 min on 4 cores, the four parts of a case in parallel
```

## Randomness

`parity.py` uses Python's `random` with the fixed seeds given on the command line (`steps`) or
in the program (`tree`: 1, `al`: 11); `fixedpairs.py`, `split.py` and `groupform.py perturbed`
use it with the seed given on the command line. The other programs use none.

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
  (the 4-cycles), 0 of 420 for K = 6 and 0 of 60480 for K = 8. All 420 graphs for K = 6 consist
  of three disjoint pairs of twins (vertices with equal rows of L); for K = 8, 47040 of the
  60480 consist of four such pairs.
- `parity_steps.txt`: for every sampled L with 1 ∈ im L (K = 6, 8, 10, 12, 14, 18) the degree
  of the polynomial P of step (v) is at most ⌊(rank−1)/2⌋, and at most (rank−3)/2 when the rank
  is K/2 and odd (the program asserts both); for K = 6, 8, 10 the reduced formula of step (iv)
  gives the directly counted parity for all pairs (u, v) with the sampled u. A degree of −1
  means P = 0.
- `parity_al.txt`: no odd count when K − 2 ≥ 2·rank; odd counts occur just below the threshold.
- `quotient_counts_n5.txt` … `quotient_counts_n9.txt`: the fixed-edge formula gives
  Σ O_D = 2, 20, 1326, 22122320, 36777920, the known values of O_max(5..9). E² = 0 in every
  class. Per class: K, rank, |W|, stabilizers, the minimum 2-adic valuation of H(U, V) and O_D.
- `quotient_classes_n10.txt` … `quotient_classes_n13.txt`: the same structural data without
  path counts. The rank of E is K/2 in every class for n = 10, …, 13. The stabilizers in W of
  the semi-edges have odd order (on type A or on type B) in every class for n = 9, 10 and in one
  class each for n = 7, 8, 11, 12, 13; in all other classes both have even order.

- `oddpart_check_n6.txt` … `oddpart_check_n9.txt`, `oddpart_classes_n10.txt` …
  `oddpart_classes_n13.txt`: W⁺ = W in every class except n = 8, (4−)(4−) (|W| = 8,
  |W⁺| = 4), so the last statement of the previous item does not give the evenness for that
  class (correction, point 12 of the record). W_0 has order 2 in 5 classes each for n = 7, 8
  and one class for n = 6, and is trivial otherwise. Verdicts (classes settled by point 11 /
  13(b) / 13(c), not covered, open): n = 6: 0/1/0, 0, 1; n = 7: 1/5/0, 0, 0; n = 8: 0/5/1, 1,
  4; n = 9: 1/0/0; n = 10: 2/0/0; n = 11: 1/0/1, 0, 4; n = 12: 1/0/2, 0, 8; n = 13: 1/0/2, 0,
  22. For n = 6, …, 9, T ≡ T_odd ≡ 0 (mod 2|W_2|) in all 20 classes; in the open classes of
  n = 8 the path counts of Γ_odd between two vertices with a stabilizer of order 2 are
  divisible by 4.
- `fixedpairs.txt`: for K = 10, 12, 14 (1400 graphs) every count between two fixed vertices is
  divisible by 4; for K = 8 with 4 fixed vertices, 12 of 300 graphs have a count ≡ 2 (mod 4).

- `fixedpairs_more.txt`: further samples, including involutions that move only 2 or 4
  vertices. Counts ≢ 0 (mod 4) between two fixed vertices occur for K = 10 with 6 fixed
  vertices (33 of 300 graphs) and K = 12 with 8 fixed vertices (5 of 300), so the statement of
  the previous item fails for K ≥ 10 when the involution moves exactly 4 vertices (two
  examples are printed in the file). Over both files: 0 of 800 graphs fail when 2 vertices are
  moved, 50 of 1050 when 4 are moved, 0 of 1300 when 6 are moved, 0 of 1160 when 8 or more
  are moved.
- `groupform_cayley.txt`, `groupform_perturbed.txt`: no failure of the 2-group form (645 pairs
  on the 43 Cayley classes with |S| ≥ 3, stabilizer 2-parts 2 to 64; 600 perturbed graphs,
  574 not translation invariant, |P| = 2, …, 16).
- `split.txt`: the tree formula agrees with the direct count for every pair. With at least 6
  moved vertices both terms vanish in all 1460 pairs; with 4 moved vertices they fail in 45
  of 1440 pairs.
- `exhaust.txt`, `exhaust_k12.txt` (K = 12 in four parts per case; the totals are the sums
  over the parts: 3571712, 9846784 and 40910848 graphs with L² = 0 for 10, 8 and 6 moved
  vertices): the table of point 21 of the attempt record. No count between fixed
  vertices is ≢ 0 (mod 4) when the involution moves at least 6 vertices, for all K ≤ 12;
  counts ≡ 2 (mod 4) occur for (K, moved vertices) = (6, 2), (7, 4), (8, 4), (10, 4). The two
  modes agree for (8, 6) and (9, 6). The numbers of graphs with L² = 0 (1408, 4864, 53248,
  130048) and of nonzero counts (363000 in total) for (8, 6), (9, 6), (10, 8), (10, 6) agree
  with those reported by the researcher from a separate program.
- `hidden_n7.txt`, `hidden_n8.txt`: |Aut(Γ_odd)| exceeds the order of the image of W in every
  class (for example 384 against 32, 4608 against 96, 256 against 8 for n = 8).

## Interpretation

The counts reproduce known values and add per-class data. The outputs of `parity.py` support
the proof draft of Theorem T in the attempt record. Since the revision of 2026-12-08 that proof
has no computational case; `parity_small.txt` is an independent check of the cases K = 6,
rank 3 and K = 8, rank 4, which the first form of the proof settled by this enumeration. The outputs of `quotient.py` show in which classes Theorem T gives the
evenness of the class count (free action on the semi-edges) and in which it does not. The
enumeration of the groups D in `quotient.py` is not proved complete; it is supported by the
agreement of Σ O_D with the known values for n = 5, …, 9 only. The outputs of `oddpart.py`
extend this to the criteria of point 13 and show the classes that remain open;
`fixedpairs.txt` is sampling evidence for Conjecture F, not a proof. The follow-up outputs refute the
first form of Conjecture F and support, by sampling only, the corrected form and the form for
2-groups stated in the record. The outputs of `exhaust.c` confirm the corrected form by exhaustion
for all graphs on at most 12 vertices; this is evidence, not a proof, and it rests on the
correctness of the program (for four of the cases, on two independent programs).
