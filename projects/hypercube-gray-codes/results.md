# Results

Precise statements of the results of this project. Each result has an HTML anchor
(`<a id="r1"></a>`) that matches its `statement_ref` in `metadata.yaml` and follows the structure of
[`templates/theorem.md`](../../templates/theorem.md).

The status of each result is recorded in `metadata.yaml`; it is not repeated here. Notation
is fixed in [`problem.md`](problem.md): a(n) is the number of Hamiltonian cycles of Q_n,
B_n = Aut(Q_n), N = 2^n, and |Stab(C)| = 2^s(C). Theorem R1 has a Lean formalization of parts 1
to 3, whose statement correspondence the researcher reviewed on 2026-12-06
(`verification.md`); the other results are not formalized.

<a id="r1"></a>
## Theorem R1: stabilizers of Hamiltonian cycles and a divisibility of a(n)

**Statement.** Let n ≥ 2 and let C be a Hamiltonian cycle of Q_n.

1. Stab(C) is isomorphic to a subgroup of the dihedral group of order 2N; in particular
   |Stab(C)| is a power of 2.
2. The rotations of C that lie in Stab(C) form a cyclic subgroup of index at most 2, of
   order at most 2^(⌊log₂ n⌋ + 1). Hence |Stab(C)| ≤ 2^(⌊log₂ n⌋ + 2).
3. a(n) is divisible by 2^n n! / 2^(⌊log₂ n⌋ + 2). For n = 7 this number is 8! = 40320.
4. (Sharper form, using a quoted lemma.) If n ≥ 3, the rotations in Stab(C) form a group of
   order at most 2^⌈log₂ n⌉, so |Stab(C)| ≤ 2^(⌈log₂ n⌉ + 1) and a(n) is divisible by
   2^(n − ⌈log₂ n⌉ − 1) n!. For n = 2 this fails: Q_2 is a 4-cycle, its only Hamiltonian cycle
   has |Stab(C)| = |B_2| = 8 > 2^(⌈log₂ 2⌉ + 1) = 4, and a(2) = 1; parts 1 to 3 hold for n = 2.

Parts 3 and 4 differ only when n is a power of 2 (otherwise ⌈log₂ n⌉ + 1 = ⌊log₂ n⌋ + 2); for
n = 4 part 4 gives 48 | a(4) instead of 24, and for n = 8 it gives 16 · 8! instead of 8 · 8!.
For n = 5, 6, 7 they coincide.

**Assumptions.** None beyond n ≥ 2 for parts 1 to 3. Part 4 assumes n ≥ 3 and rests on
Lemma 3.2 of [`GregorMerinoMutze2022`], quoted and not re-proved here.

**Attribution.** Parts 1 and 2 are due to Haanpää and Östergård [`HaanpaaOstergard2014`]:
their Lemma 1 and Corollary 1 (the automorphism group of a Hamiltonian cycle of Q_n lies in the
dihedral group of the cycle and is a 2-group) and Lemma 5 and Corollary 3 (an automorphism has
order at most 2^(1+log₂ n), the group order at most 2^(2+log₂ n); since orders are powers of 2
this is the bound of part 2). Their Lemma 2 is Lemma Q0 (`proof.md#quotients`). The orbit
counting behind parts 3 and 4 is elementary. The sharper bound
on the rotations is due to Gregor, Merino and Mütze [`GregorMerinoMutze2022`]: their Lemma 3.2
states that for n ≥ 3 a k-symmetric Hamiltonian cycle of Q_n (one whose rotation by N/k
positions is induced by an automorphism) has k = 2^i < 2n, and 2^i < 2n is equivalent to
i ≤ ⌈log₂ n⌉; their Theorem 3.8 shows that 2^⌈log₂ n⌉ is attained for every n ≥ 3. Part 4 is
this lemma combined with part 1 and orbit counting. The proof of part 2 in `proof.md` is
independent of their paper and gives the weaker bound of parts 2 and 3, which is the form that
is formalized; it was written before the full text of [`HaanpaaOstergard2014`] was read and
follows the same lines. We did not find part 3 stated in the literature we
consulted (`background.md`; Haanpää and Östergård use the orbit–stabilizer theorem, their eq.
(8), but state no divisibility); OEIS A066037 records only that a(n) is a multiple of n!/2. As
an immediate consequence of known facts it may well be folklore.

**Proof.** See [proof.md](proof.md#proof-of-r1).

**Formal verification.** Parts 1 to 3 are in progress (part 4 is not formalized): formalized in
`Research.Projects.HypercubeGrayCodes` (`card_stabilizer_dvd`, `two_pow_mul_factorial_dvd`,
`factorial_eight_dvd_a_seven`, and `a_seven_pos` for non-vacuity); the build and the axiom
audit pass, and the researcher
reviewed the statement correspondence on 2026-12-06. The formal statements cover the divisibility
|Stab(C)| ∣ 2^(⌊log₂ n⌋ + 2) (which gives the 2-group property of part 1 and the bound of
part 2) and part 3; the embedding into the dihedral group and the order bound for the
rotations are proved inside the formal proof but not stated separately. The group is the
group of maps x ↦ t + x∘π⁻¹, not Aut(Q_n) defined abstractly (`verification.md`).

**Dependencies.** |B_n| = 2^n n! and the description of B_n (quoted).

**Remarks.**
- Lemma 3.2 and Theorem 3.8 of [`GregorMerinoMutze2022`] were read in the arXiv version
  (arXiv:2205.08126v2) on 2026-12-05; the statements above are quoted from it.
- For n = 5, 6, 7 the bound of part 2 is attained (R2), so for these n part 3 cannot be
  improved by the size of the stabilizers alone.
- Compared with the known divisibility by n!/2, part 3 gains a factor 2^(n − 1 − ⌊log₂ n⌋);
  for n = 7 a factor 16.

<a id="r2"></a>
## Computation R2: orbits of Hamiltonian cycles with stabilizer of order 8 or 16

**Statement.** For 4 ≤ n ≤ 7, the numbers of orbits of B_n on the Hamiltonian cycles of Q_n
whose stabilizer has order 16 and 8 are:

| n | orbits with \|Stab\| = 16 | orbits with \|Stab\| = 8 |
|---|---|---|
| 4 | 0 | 2 |
| 5 | 2 | 16 |
| 6 | 20 | 568 |
| 7 | 1326 | 4166525 |

By Theorem R1, no stabilizer has order greater than 16 for these n.

**Assumptions.** Correctness of the programs and of the compiler and machine that ran them.

**Attribution.** Original to this project (computed here) for n = 4, 5, 7 (not tabulated in the literature consulted). The values for n = 6 are in Table 4 of [`HaanpaaOstergard2014`], found there by another method; ours agree.

**Method.** See [`experiments/2026-12-05-symmetric-cycles/`](experiments/2026-12-05-symmetric-cycles/).
Every Hamiltonian cycle with |Stab(C)| ≥ 8 is invariant under a cyclic group of rotations of
order 8, or under a dihedral group of order 8 whose rotations have order 4 (proof of R3). For
each conjugacy class of such groups the invariant cycles are enumerated in a quotient graph,
the full stabilizer of each is computed, and the orbits are counted by the mass formula
(`experiments/…/README.md`).

**Evidence of correctness.**
- n = 4: an independent brute force over all 1344 Hamiltonian cycles and all 384
  automorphisms gives the same numbers, and 9 orbits in total (OEIS A159344 gives 9).
- n = 5: an independent brute force over all 906545760 Hamiltonian cycles (each with its
  stabilizer computed by testing the 64 dihedral relabellings) gives 2 orbits with
  |Stab| = 16, 16 with |Stab| = 8, and 237675 orbits in total (OEIS A159344 gives 237675)
  (`brute5_output.txt`, completed 2026-12-05).
- n = 3, 5: the residue that R3's argument predicts from these numbers, a(n)/(odd part of
  |B_n| · 2^(v₂|B_n| − 4)) ≡ 2 (mod 4), agrees with the known values of a(n). For n = 4, 6 the
  predicted residue 0 also agrees.
- n ≤ 6: two implementations (Python, and C with a reduction by conjugation) agree job by job.
- n = 7: the cycle counts of the order-8 rotation searches agree with the Python
  implementation; every mass-formula quotient is an integer, job by job.
- External review (2026-12-06, revision 7; reviewer not identified, `research-log.md`): the
  reviewer reports a separate implementation (signed permutations, quotient dynamic
  programming, reflection counting) giving, for n = 5, 6, 7, the orbits with stabilizer C8:
  1, 74, 326191; D4: 15, 494, 3840334; D8: 2, 20, 1326, equal to ours. The program was not
  made available here, and these reports were not checked.
- Independent pair count (2026-12-06, after that review): `dcheck.py` and `dcount.c`
  ([`experiments/2026-12-06-dihedral-check/`](experiments/2026-12-06-dihedral-check/)) count
  pairs (rotation, reflection) of group elements by dynamic programming over the quotients
  by dihedral groups, without enumerating cycles or computing stabilizers, and give the same
  numbers for n = 5, 6, 7 (C8, D4, D8: 1, 15, 2; 74, 494, 20; 326191, 3840334, 1326).

**Formal verification.** Not formalized; this is a computational result.

**Dependencies.** Theorem R1 (to exclude stabilizers of order greater than 16).

<a id="r3"></a>
## Corollary R3: a(7) is divisible by 4 · 8!

**Statement.** a(7) is divisible by 4 · 8! = 161280 = 2^9 · 315. Equivalently, the
number a(7)/2520 of OEIS A091302 is divisible by 64.

**Assumptions.** The computation R2 for n = 7.

**Attribution.** Original to this project. We did not find any residue of a(7) in the
literature we consulted (`background.md`).

**Proof.** See [proof.md](proof.md#proof-of-r3).

**Formal verification.** Not formalized.

**Dependencies.** Theorem R1, Computation R2 (n = 7).

**Remarks.** The next residue, a(7) modulo 8 · 8!, depends on the parity of the number of
orbits with |Stab| = 4; see R4 and R5.

<a id="r4"></a>
## Computation R4: orbits of Hamiltonian cycles with stabilizer of order 4

**Statement.** For 4 ≤ n ≤ 7, the number of orbits of B_n on the Hamiltonian cycles of Q_n
whose stabilizer has order 4 is:

| n | orbits with \|Stab\| = 4 |
|---|---|
| 4 | 3 |
| 5 | 90 |
| 6 | 220165 |
| 7 | 5524199587634 |

**Assumptions.** Correctness of the programs and of the compilers and machines that ran them;
Computation R2 (it enters the formula below).

**Attribution.** Original to this project (computed here) for n = 4, 5, 7 (not tabulated in the literature consulted). The values for n = 6 are in Table 4 of [`HaanpaaOstergard2014`], found there by another method; ours agree.

**Method.** See [`experiments/2026-12-05-order-four/`](experiments/2026-12-05-order-four/).
A stabilizer of order 4 is cyclic, generated by the rotation by N/4, or a Klein group
consisting of the half-turn and two reflections. For each conjugacy class of such groups,
the number of cycles that they fix is counted (not enumerated) by inclusion–exclusion over the
vertex subsets of a quotient multigraph with N/4 vertices (32 for n = 7): Hamiltonian cycles
with holonomy of order 4 for the cyclic groups, Hamiltonian paths between prescribed vertex
sets for the Klein groups. The cycles with larger stabilizers are removed by Möbius
inversion over the stabilizer types, using R2.

**Evidence of correctness.**
- n = 4, 5: equal to the independent brute-force values (3 and 90; `brute4.py`, `brute5.c`).
- n = 4, 5, 6: the residues of a(n)/(|B_n|/16) modulo 8 predicted with R2 agree with the known
  values of a(n) (0, 2, 0).
- n = 7: the formula yields an integer (it is a sum of 46 fractions with denominators up to
  92160, minus R2 terms with denominators 2 and 4); this holds only if the counts are
  consistent.
- Exactness: `count4.c` computes the counts modulo 2^64 (the cyclic ones modulo 2^62, after a
  division by 4). R5 needs only these residues: they determine the number of orbits with
  |Stab| = 4 modulo 2^51 (`proof.md#exactness`). For the exact values, the counts were also
  computed modulo the prime 2^61 − 1; by the Chinese remainder theorem this fixes them modulo
  more than 2^122, above the trivial bound 32 · n^31 < 2^93 on any count, so the counts in
  `count4_n7.txt` are exact (for n = 4 to 7).
- Second algorithm: `fdp.cpp` (frontier dynamic programming, non-negative additions with an
  overflow check) gives the same exact counts on every job for n = 4, 5, 6 and on 17 of the
  46 jobs for n = 7; the other n = 7 jobs exceeded the memory or time available to it.
- Burnside check (R6): for n = 4, 5, 6 the fixed-point counts of all elements of B_n,
  including the order-4 counts of the cyclic kind used here and the order-8 counts of R2,
  reproduce the known total numbers of orbits exactly (9, 237675, 777739016577752714).
- Zero counts (proved): a cyclic group whose generator has a translation part of odd weight
  fixes no Hamiltonian cycle (`proof.md#zero-counts`). For n = 7 these are exactly the 11 of
  the 22 cyclic jobs with count 0; five of them are among the jobs `fdp.cpp` did not finish.
  So 17 of the 46 n = 7 counts are confirmed exactly by a second algorithm and 5 more by this
  argument.
- Third algorithm (2026-12-06): `count5.c` builds the quotients itself from the group
  elements of each job and counts by dynamic programming over vertex subsets. On all 46 n = 7
  jobs its residues modulo 2^16 (2^14 for the cyclic kind) and modulo the prime 65521 equal
  those of the counts. Since R5 needs the counts only modulo 2^10, R5 is established by two
  programs that share no code or algorithm; they share the list of jobs (class
  representatives and weights from `prep4.py`), which the Burnside check tests for n ≤ 6.
- Parity (proved, `proof.md#exactness`): R5 uses only the parity of the n = 7 value, which the
  46 counts determine already modulo 2^10.
- Bookkeeping: jobs carry identifiers (hashes of their input); the per-job inputs, outputs and
  logs of the modulo-p run and of `count5.c` for n = 7 are in
  `experiments/2026-12-05-order-four/raw/`, each modulo-p output checked against its input;
  the per-job files of the modulo-2^64 run were not kept.
- External review (2026-12-06, reviewer not identified; `research-log.md`): the reviewer
  reports an independent re-enumeration of the orbits with stabilizer of order 16 (n = 5, 6,
  7: 2, 20, 1326) and of order 8 for n = 7 (326191 cyclic, 3840334 dihedral), of the 22 cyclic and 24 Klein classes with their normalizer and
  centralizer sizes, and of the aggregation; the reviewer's script is not in this repository
  and these reports were not checked here.
- n = 7, cross-platform: the 46 counts were computed on an Apple M5 Pro (arm64, Apple clang,
  one thread per job, 2 h 42 min on 6 and later 18 cores); 7 of them (5 of the cyclic and 2 of the Klein
  kind) were recomputed on an x86-64 machine (gcc, AVX-512, OpenMP) with identical results.

**Formal verification.** Not formalized; this is a computational result.

**Dependencies.** Theorem R1 (stabilizers are dihedral 2-groups of order at most 16),
Computation R2.

<a id="r5"></a>
## Corollary R5: a(7) is divisible by 8 · 8!

**Statement.** a(7) is divisible by 8 · 8! = 322560 = 2^10 · 315. Equivalently, the number
a(7)/2520 of OEIS A091302 is divisible by 128.

**Assumptions.** Computations R2 and R4 for n = 7, of which only three parities are used
(since the review of 2026-12-06, revision 6): of the number of orbits with stabilizer of
type D4 (3840334), of the number with stabilizer of order 16 (1326), and of the weighted sum T
of the 46 counts of R4, which the counts modulo 2^10 determine (certificate 154,
`experiments/2026-12-05-order-four/certificate_n7.txt`). The parity of T is confirmed by two
independent programs (`count4.c`, `count5.c`); the two orbit numbers are confirmed by two
independent programs (the C implementation of R2, and the pair count of
`experiments/2026-12-06-dihedral-check/`).

**Attribution.** Original to this project. We did not find any residue of a(7) in the
literature we consulted (`background.md`). The reduction to three parities was suggested by
the reviewer of 2026-12-06 (revision 6).

**Proof.** See [proof.md](proof.md#proof-of-r5).

**Formal verification.** Not formalized.

**Dependencies.** Theorem R1, Computations R2 and R4 (n = 7; parities only).

**Remarks.** Modulo 16, a(7)/8! ≡ 8 #O2 + 1326 + 2 · 4166525 + 4 · 5524199587634 ≡ 8 #O2,
since the last three terms add up to 22096806684912 ≡ 0 (mod 16). So 16 · 8! = 645120 divides
a(7) if and only if the number #O2 of orbits with stabilizer of order 2 is even. The fixed points of a single involution form a quotient
with 64 vertices, beyond the inclusion–exclusion used for R4.

<a id="r6"></a>
## Computation R6: orbits of Hamiltonian cycles of Q_6 by stabilizer order

**Statement.** The 777739016577752714 orbits of B_6 on the Hamiltonian cycles of Q_6 have
stabilizers of order 1, 2, 4, 8, 16 in the following numbers:

| \|Stab\| | 1 | 2 | 4 | 8 | 16 |
|---|---|---|---|---|---|
| orbits | 777739009575607980 | 7001923981 | 220165 | 568 | 20 |

**Assumptions.** Correctness of the programs and of the machines that ran them; the value of
a(6) (OEIS A066037, from Haanpää and Östergård [`HaanpaaOstergard2014`]); Computations R2
and R4 for n = 6.

**Attribution.** Known: Table 4 and eq. (8) of Haanpää and Östergård [`HaanpaaOstergard2014`]
give exactly these five numbers (and also how many of the orbits with |Stab| = 2, 4, 8, 16
contain reflections: 4369328232, 195606, 494, 20). They classified the cycles with nontrivial
automorphisms through perfect matchings with prescribed automorphisms. This computation,
found before their full text was read (2026-12-06), reproduces the numbers by a different
method (Burnside's lemma and counts in quotients) and is recorded as an independent check of
the methods of R2 and R4, not as a new result.

**Method.** Burnside's lemma (`proof.md#burnside`): |B_6| times the number of orbits is a(6)
plus the numbers of cycles fixed by the fixed-point-free involutions (as half-turn or as
reflection, Lemmas Q1 and Q2), by the elements of order 4 (R4's counts of the cyclic kind)
and by the elements of order 8 (R2). Given the numbers of orbits with stabilizer of order 4,
8 and 16, the sum over g ≠ 1 determines the number with order 2, and the total then the number
with order 1. See [`experiments/2026-12-05-order-four/`](experiments/2026-12-05-order-four/)
(`burnside_n6.txt`).

**Evidence of correctness.**
- The computed total equals the published 777739016577752714. The total is computed
  without R4's Klein counts, so this checks a(6), the involution counts, the order-4 counts of
  the cyclic kind, R2's order-8 counts and the group computations together.
- The same computation for n = 4 and 5 gives the full distributions found by brute force
  (1, 3, 3, 2, 0 and 234543, 3024, 90, 16, 2 for orders 1, 2, 4, 8, 16).
- The 15 involution counts for n = 6 are exact: 13 by `fdp.cpp`, the two others by `count4.c`
  modulo 2^64 and modulo 2^61 − 1 combined with the trivial bound (as for R4).

**Formal verification.** Not formalized; this is a computational result.

**Dependencies.** Theorem R1, Lemmas Q0 to Q2 (`proof.md#quotients`), Computations R2 and R4
(n = 6).

**Remarks.** The same method for n = 7 would give the number of orbits with stabilizer of
order 2, and hence a(7) modulo 16 · 8!, but it needs the cycles fixed by single involutions of
B_7, which live in quotients with 64 vertices; whether that is feasible was not tested.
