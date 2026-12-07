# Results

Precise statements of the results of this project. Each result has an HTML anchor
(`<a id="r1"></a>`) that matches its `statement_ref` in `metadata.yaml` and follows the structure of
[`templates/theorem.md`](../../templates/theorem.md).

The status of each result is recorded in `metadata.yaml`; it is not repeated here. Notation
is fixed in [`problem.md`](problem.md): a(n) is the number of Hamiltonian cycles of Q_n,
B_n = Aut(Q_n), N = 2^n, and |Stab(C)| = 2^s(C). Theorem R1 (all four parts and general
non-vacuity) is formally verified: the researcher reviewed its statement correspondence on
2026-12-07 (parts 1 to 3 had first been reviewed on 2026-12-06). Parts of R3, R5, R7, R9, R11,
R12, R14, R15 and R17 have Lean formalizations, conditional on computed counts or partial,
whose statement correspondence the researcher also reviewed on 2026-12-07 (`verification.md`);
the computational results are not formalized. The written proofs of R1–R6 were checked by the
researcher on 2026-12-06 and those of R7–R17 on 2026-12-07; that check found the proof of R14
complete and gaps in R7, R9, R11, R12, R15 and R17, which were corrected the same day (see the
"Corrections" paragraphs below); the researcher re-checked the corrected proofs that day.

<a id="r1"></a>
## Theorem R1: stabilizers of Hamiltonian cycles and a divisibility of a(n)

**Statement.** Let n ≥ 2 and let C be a Hamiltonian cycle of Q_n.

1. Stab(C) is isomorphic to a subgroup of the dihedral group of order 2N; in particular
   |Stab(C)| is a power of 2.
2. The rotations of C that lie in Stab(C) form a cyclic subgroup of index at most 2, of
   order at most 2^(⌊log₂ n⌋ + 1). Hence |Stab(C)| ≤ 2^(⌊log₂ n⌋ + 2).
3. a(n) is divisible by 2^n n! / 2^(⌊log₂ n⌋ + 2). For n = 7 this number is 8! = 40320.
4. (Sharper form.) If n ≥ 3, the rotations in Stab(C) form a group of
   order at most 2^⌈log₂ n⌉, so |Stab(C)| ≤ 2^(⌈log₂ n⌉ + 1) and a(n) is divisible by
   2^(n − ⌈log₂ n⌉ − 1) n!. For n = 2 this fails: Q_2 is a 4-cycle, its only Hamiltonian cycle
   has |Stab(C)| = |B_2| = 8 > 2^(⌈log₂ 2⌉ + 1) = 4, and a(2) = 1; parts 1 to 3 hold for n = 2.

Parts 3 and 4 differ only when n is a power of 2 (otherwise ⌈log₂ n⌉ + 1 = ⌊log₂ n⌋ + 2); for
n = 4 part 4 gives 48 | a(4) instead of 24, and for n = 8 it gives 16 · 8! instead of 8 · 8!.
For n = 5, 6, 7 they coincide.

**Assumptions.** None beyond n ≥ 2 for parts 1 to 3, and n ≥ 3 for part 4.

**Attribution.** Parts 1 and 2 are proved in Haanpää and Östergård [`HaanpaaOstergard2014`],
Section 3.2 (Lemma 1, Corollary 1, Lemma 5 and Corollary 3). The sharper rotation bound of part 4
is due to Gregor, Merino and Mütze [`GregorMerinoMutze2022`], Lemma 3.2 (who state that for n ≥ 3
a k-symmetric Hamiltonian cycle of Q_n has k = 2^i < 2n, equivalent to i ≤ ⌈log₂ n⌉, and show in
Theorem 3.8 that 2^⌈log₂ n⌉ is attained for every n ≥ 3); `proof.md` gives a self-contained
elementary bipartition proof of the exclusion of rotation order 2n when n = 2^m ≥ 4. The
divisibility statements of parts 3 and 4 follow immediately from those stabilizer bounds and the
orbit-counting identity (Eq. (8) of [`HaanpaaOstergard2014`]); we did not find them written out
explicitly in the literature we consulted (`background.md`), where OEIS A066037 records only
divisibility by n!/2. All four parts are formalized in Lean (`verification.md`). Their Lemma 2 is Lemma Q0 (`proof.md#quotients`). The proof of part 2 in `proof.md` was written before the full text of [`HaanpaaOstergard2014`] was read and follows the same lines. As an immediate consequence of known facts, parts 3 and 4 may well be folklore.

**Proof.** See [proof.md](proof.md#proof-of-r1).

**Formal verification.** **Formally verified** (`FORMALLY_VERIFIED` within the explicit action of
`B n`) on 2026-12-07 following statement-correspondence review by Gergely Várhelyi-Tóth at commit
`1a1b2205e7b6c2f188dece4160006bd605e07669` ([`verification.md`](verification.md)): all four parts
(1 to 4) — including the explicit dihedral embedding (`toDihedral`, `toDihedral_injective`,
`stabilizer_embeds_dihedral`), cyclic rotation subgroup of index at most `2` (`R`, `isCyclic_R`,
`index_R_le_two`, `index_R_dvd_two`), sharp stabilizer and divisibility bounds (`card_stabilizer_dvd`,
`two_pow_mul_factorial_dvd`, `factorial_eight_dvd_a_seven`, `card_R_dvd_clog`,
`card_stabilizer_dvd_sharp`, `two_pow_mul_factorial_dvd_sharp`, `forty_eight_dvd_a_four`,
`sixteen_mul_factorial_eight_dvd_a_eight`, `sixteen_mul_factorial_nine_dvd_a_nine`,
`thirty_two_mul_factorial_ten_dvd_a_ten`), and non-vacuity for all `n ≥ 1` (`a_pos`, `a_seven_pos`) —
are proved in `Research.Projects.HypercubeGrayCodes`, with `lake build Research`, `scripts/audit`,
`leanchecker`, and `scripts/verify` passing cleanly. The formalized group is `B n` (`x ↦ t + x∘π⁻¹`);
the classical identification `B n = Aut(Q_n)` remains external to Lean (`verification.md`).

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

**Attribution.** The n = 6 values (20 orbits with |Stab| = 16 and 568 with |Stab| = 8, split into
74 cyclic and 494 dihedral) are published in Haanpää and Östergård [`HaanpaaOstergard2014`],
Table 4 (p. 991); they note on p. 992 that n < 6 was processed similarly without printing the
table. Our quotient enumeration reproduces their n = 6 counts (including the 74 / 494 split)
independently. The n = 7 values (1326 and 4166525) are original to this project.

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

**Formal verification.** Conditional formalization (`formalization.state: IN_PROGRESS`; statement
correspondence reviewed by Gergely Várhelyi-Tóth on 2026-12-07 at commit
`1a1b2205e7b6c2f188dece4160006bd605e07669`): unconditional orbit-sum `a_seven_eq_orbit_sum`, plus
conditional deductions `four_mul_factorial_eight_dvd_a_seven` (from exact R2 counts `1326` and
`4166525`) and `four_mul_factorial_eight_dvd_a_seven_of_mod` (from minimal modular congruences
`O_16(7) % 4 = 2` and `O_8(7) % 2 = 1`) in `Research.Projects.HypercubeGrayCodes`. Remains
conditional / `IN_PROGRESS` because Computation R2 is not formalized (`verification.md`).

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

**Attribution.** The n = 6 value (220165 orbits with |Stab| = 4, split into 24559 cyclic and
195606 reflected) is published in Haanpää and Östergård [`HaanpaaOstergard2014`], Table 4
(p. 991); our quotient counting reproduces both 220165 and the 24559 / 195606 split
independently. The n = 7 value (5524199587634) is original to this project.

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

**Formal verification.** Conditional formalization (`formalization.state: IN_PROGRESS`; statement
correspondence reviewed by Gergely Várhelyi-Tóth on 2026-12-07 at commit
`1a1b2205e7b6c2f188dece4160006bd605e07669`): unconditional orbit-sum `a_seven_eq_orbit_sum`, plus
conditional deductions `eight_mul_factorial_eight_dvd_a_seven` (from exact R2/R4 counts) and
`eight_mul_factorial_eight_dvd_a_seven_of_mod` (from minimal modular congruences `O_16(7) % 8 = 6`,
`O_8(7) % 4 = 1`, and `O_4(7) % 2 = 0`) in `Research.Projects.HypercubeGrayCodes`. Remains
conditional / `IN_PROGRESS` because Computations R2 and R4 are not formalized (`verification.md`).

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

**Remarks.** For the structural analysis of the n = 7 involution quotients (64 vertices) and the
resulting modulo-16 bifurcation of v₂(a(7)), see Theorem R9 and Computation R10 below.

<a id="r7"></a>
## Theorem R7: general quotient correspondences, wreath-product normalizers, and Möbius recurrences

**Statement.** Let n ≥ 3, N = 2^n, and B_n = Aut(Q_n) ≅ Z_2 ≀ S_n.

1. *Free vertex action.* Every subgroup H ≤ Stab(C) of the stabilizer of a Hamiltonian cycle C of
   Q_n acts freely on V(Q_n).
2. *Cyclic rotation subgroups (Lemma Q1′).* Let H = ⟨h⟩ ≤ B_n be cyclic of order m = 2^r (r ≥ 1)
   acting freely on V(Q_n), with M = N/m ≥ 3. Sending C to the H-orbits of its edges is a
   bijection from Hamiltonian cycles C of Q_n on which h acts as a rotation onto Hamiltonian cycles
   of the quotient multigraph Q_n/H of odd Z_(2^r)-holonomy, counted by F(C_(2^r); H) = (W_1 − W_χ)/4.
   Whenever the translation part of h has odd Hamming weight, F(C_(2^r); H) = 0.
3. *Dihedral subgroups (Lemma Q3′).* Let r ≥ 2, ord(h) = 2^r, s² = 1, shs = h^(−1), such that
   D = ⟨h, s⟩ ≅ D_(2^r) acts freely on V(Q_n) (equivalently, z = h^(2^(r−1)) and sh^j have no fixed
   vertex) and M = N/2^(r+1) ≥ 2. Hamiltonian cycles C of Q_n with D ≤ Stab(C) on which h acts as a
   rotation by ±2M positions (2M = N/2^r) correspond bijectively to (edge-)walks of length M − 1 in the central half-turn
   quotient Q̃ = Q_n/⟨z⟩ visiting each D-orbit once from {[x]_z : x ~ s(x)} to {[y]_z : y ~ (hs)(y)};
   this count vanishes unless both s and hs have signed cycle type with exactly one `(1−)` cycle and
   no `(L−)` cycle for L ≥ 2.
4. *Wreath-product centralizers and normalizers.* If h ∈ B_n has signed cycle partition
   Π_(L,s) (L, s)^(μ_(L,s)) (with Σ L μ_(L,s) = n and s ∈ {0, 1}), then
   |C_(B_n)(h)| = Π_(L,s) (2L)^(μ_(L,s)) (μ_(L,s))!. If ord(h) = 2^r (r ≥ 1), every odd power of h is
   conjugate to h in B_n and |N_(B_n)(⟨h⟩)| = 2^(r−1) |C_(B_n)(h)|.
5. *Recursive Möbius identities.* For r ≥ 2, let F(C_(2^r); H) be the number of Hamiltonian cycles
   C with H ≤ Stab(C) on which h acts as a rotation, and let W(h, s) be the number of Hamiltonian
   cycles C with ⟨h, s⟩ ≤ Stab(C) on which h acts as a rotation by ±2M positions if s² = 1 and
   ⟨h, s⟩ ≅ D_(2^r) acts freely, and W(h, s) = 0 otherwise (by parts 2 and 3 these equal the
   quotient counts (W_1 − W_χ)/4 and W_Q̃(h, s) when r ≤ n − 2). Define
   Σ_(C_(2^r))(n) = Σ_([H] ≅ C_(2^r)) 2^r F(C_(2^r); H) / |N_(B_n)(H)|
   and Σ_(D_(2^r))(n) = Σ_([h] : ord(h)=2^r, ⟨h⟩ free) (1 / |C_(B_n)(h)|) Σ_(s ∈ β_(−1) C_(B_n)(h)) W(h, s),
   where β_(−1) ∈ B_n is any element with β_(−1) h β_(−1)^(−1) = h^(−1) (it exists by part 4), so
   that the coset β_(−1) C_(B_n)(h) is the set of elements inverting h. Then for all r ≥ 2,
   O_(2^(r+1))^(D_(2^r))(n) = Σ_(D_(2^r))(n) − Σ_(D_(2^(r+1)))(n) and
   O_(2^r)^(C_(2^r))(n) = Σ_(C_(2^r))(n) − (1/2) Σ_(C_(2^(r+1)))(n) − (1/2) O_(2^(r+1))^(D_(2^r))(n).

**Assumptions.** None beyond n ≥ 3.

**Attribution.** Generalizes Lemmas Q0–Q3 (`proof.md#quotients`) from m ∈ {2, 4} to arbitrary 2-power
orders 2^r and supplies analytical wreath-product formulas replacing group-enumeration preprocessing.
Signed cycle types and centralizers in hyperoctahedral groups Z_2 ≀ S_n are classical; the dihedral
half-quotient bijection Lemma Q3′ and the coupled Möbius recurrences for hypercube Hamiltonian cycle
orbits were developed for this project.

**Proof.** See [proof.md](proof.md#proof-of-r7).

**Formal verification.** Partial formalization (`formalization.state: IN_PROGRESS`; formalized portions
reviewed by Gergely Várhelyi-Tóth on 2026-12-07 at commit
`1a1b2205e7b6c2f188dece4160006bd605e07669`): part 1 (`stabilizer_acts_freely` and Lemma Q0
`no_fixed_vertex_of_involution_mem_stabilizer`), the odd-translation zero-count law and quotient
non-loop property of part 2 (`parityV_eq_zero_of_mem_R` and `rotation_ne_succ`), and the normalizer
order law `|N_G(⟨h⟩)| = 2^(r−1) |C_G(h)|` of part 4 both abstractly (`card_normalizer_zpowers_eq`)
and unconditionally in `B n` (`isConj_pow_of_odd_B`, `card_normalizer_zpowers_B_eq`) are formalized in
`Research.Projects.HypercubeGrayCodes` (`verification.md`); the quotient-multigraph bijections,
wreath-product centralizer counts, and Möbius recurrences are not yet formalized.

**Dependencies.** Theorem R1; Lemmas Q0 and Q1 (`proof.md#quotients`).

**Corrections.** 2026-12-07, after the researcher's proof review: part 3 now requires h to rotate C
by ±2M positions (without it the statement is false for r ≥ 3; the review's example: on Q_5 with
h = (4−)(1−), four further cycles with the same D ≤ Stab(C) have h rotating by ±12, and are
counted by W_Q̃(h³, s));
part 5 now sums only over involutions s with ⟨h, s⟩ free and defines its terms directly as cycle
counts, so that it also holds for r ≥ n − 1, where the quotient correspondences need M ≥ 2 or 3.

<a id="r8"></a>
## Computation R8: top two stabilizer tiers of Hamiltonian cycles of Q_8 and Q_9

**Statement.** For Q_8 (maximum stabilizer order 16 by Theorem R1, part 4) and Q_9 (maximum
stabilizer order 32 by Theorem R1, part 4), the numbers of B_n-orbits of Hamiltonian cycles in the
top dihedral tier and the sub-maximal cyclic rotation tier are:

| n | max \|Stab\| | top dihedral orbits O_(max)^(D) | sub-maximal cyclic orbits O_(max/2)^(C) |
|---|---|---|---|
| 8 | 16 (all D_8) | O_16(8) = 22,122,320 | O_8^(C_8)(8) = 88,261,561,764,984 |
| 9 | 32 (all D_16) | O_32(9) = 36,777,920 | O_16^(C_16)(9) = 4,114,368,379,228,704 |

Here Σ_(C_8)(8) = 88,261,572,826,144 and Σ_(C_16)(9) = 4,114,368,397,617,664. On Q_9, both non-zero
counts arise solely from the signed cycle class `(1−)(8−)` (|N_(B_9)(H)| = 256,
F(C_16; H) = 65,829,894,361,882,624, and W_Q̃ = 73,555,840 on each of its two dual reflection orbits).

**Assumptions.** Correctness of the programs in
[`experiments/2026-12-06-general-quotients/`](experiments/2026-12-06-general-quotients/) and of the
compilers and machine that ran them; Theorem R1 (part 4) and Theorem R7.

**Attribution.** Original to this project (computed here). No symmetry-orbit counts of Hamiltonian
cycles for Q_8 or Q_9 were found in [`HaanpaaOstergard2014`], [`GregorMerinoMutze2022`], or OEIS
A066037 / A159344.

**Method.** See [`experiments/2026-12-06-general-quotients/README.md`](experiments/2026-12-06-general-quotients/README.md).
Analytical job generation via `prep_gen.py` produces 16-vertex dihedral half-quotient jobs and
32-vertex cyclic holonomy quotient jobs. Dihedral jobs are counted by 18-thread SIMD
inclusion–exclusion (`dih_ie.c`) and independently by 128-bit Held–Karp dynamic programming
(`dih_hk.c`); cyclic jobs are counted by 18-thread bipartite-accelerated SIMD inclusion–exclusion
(`count_cyc_mt.c`) modulo 2^64 and modulo 2^61 − 1 and combined via the Chinese remainder theorem.

**Evidence of correctness.**
- `prep_gen.py selftest` verifies all analytical conjugacy-class sizes, centralizers, and
  normalizers against brute-force enumeration of B_n for n = 4, 5, 6, and `sym_enum.c` +
  `combine_gen.py` reproduce all n = 4, 5, 6, 7 values of R2.
- All 21 D_8(Q_8) jobs and both D_16(Q_9) jobs agree across three evaluations: `dih_ie` (mod 2^64),
  `dih_iep` (mod 2^61 − 1), and `dih_hk` (exact 128-bit Held–Karp DP); walk counts lie below
  16 · 9^15 < 2^57, so no modulus wraps.
- All 7 even-translation C_8(Q_8) jobs and the 2 C_16(Q_9) jobs agree between `count_cyc_mt`
  (mod 2^64) and `count_cyc_mtp` (mod 2^61 − 1), with CRT modulus > 2^122 strictly exceeding the
  walk upper bounds 2^98 (Q_8) and 2^103 (Q_9); the odd-translation class `1+8−` on Q_9 evaluates
  to 0, matching Theorem R7(2).
- Every per-class orbit contribution in `combine_high.py` divides cleanly by |C_(B_n)(h)| (up to
  half-integers before pairing dual reflection orbits, summing to integers) and by |N_(B_n)(H)|.

**Formal verification.** Not formalized; computational result.

**Dependencies.** Theorem R1 (part 4), Theorem R7.

<a id="r9"></a>
## Theorem R9: valuation bifurcation of a(7), Q_7 involution reductions, and modular Cut-and-Count compression

**Statement.**

1. *Modulo-16 bifurcation of a(7)/8!.* Assuming Computations R2 and R4 for n = 7,
   O_16(7) + 2 O_8(7) + 4 O_4(7) = 22,096,806,684,912 = 16 · 1,381,050,417,807 ≡ 0 (mod 16), so
   a(7)/8! ≡ 8 O_2(7) (mod 16). Consequently:
   - O_2(7) is odd if and only if v_2(a(7)) = 10 (with a(7)/8! ≡ 8 (mod 16));
   - O_2(7) is even if and only if v_2(a(7)) ≥ 11 (that is, |B_7| = 16 · 8! = 645,120 divides a(7)).
2. *Active involution classes and closed-form reductions.* Among the 16 fixed-point-free involution
   conjugacy classes (1+)^f (1−)^k (2+)^c of B_7 (f + k + 2c = 7, k ≥ 1), at most 10 quotient jobs
   on M = 64 vertices can be non-zero: 6 half-turn (`C`) jobs with k ∈ {2, 4, 6} and 4 reflection
   (`P`) jobs with k = 1; the 6 classes with k ∈ {3, 5, 7} have F_half = F_refl = 0. Moreover:
   - for g of type (1+)^(n−2)(1−)^2 (n ≥ 3), F_half(g) = Σ_(D ∈ H(Q_(n−1))) 2^(m(D)−1), where m(D) ≥ 2
     is the (even) number of edges of the cycle D along coordinate n − 1;
   - for g of type (1+)^(n−1)(1−) (n ≥ 3), F_refl(g) = A284673(n−1) = (1/2) A091299(n−1) =
     2^(n−2) (n − 1)(n − 2) · h_(0→1→3)(Q_(n−1)) (for n = 7, F_refl((1+)^6(1−)) = 960 · h_(0→1→3)(Q_6),
     while the directed `P`-job count is W_P = 2 F_refl = 1920 · h_(0→1→3)(Q_6) = A091299(6)).
3. *2-bit-per-slot Cut-and-Count parity reduction.* For any quotient multigraph G = (V, E) on
   M ≥ 3 vertices with holonomy signs λ : E → {0, 1} and fixed root r_0 ∈ V, the number of 2-factors F of G of odd
   holonomy coated with a component-consistent vertex cut (V_0, V_1) satisfying r_0 ∈ V_0 is
   congruent modulo 2 to the number of odd-holonomy Hamiltonian cycles of G, and can be evaluated
   by frontier dynamic programming with 4 states (2 bits) per active frontier vertex and no
   partner-matching labels; within a bundle of parallel edges, pairs of edges of equal holonomy λ
   cancel before elimination (pairs of different holonomy do not).
4. *2-adic rank bound for matching gluing.* Across any separator carrying s open paths (2s
   endpoints), the single-cycle perfect-matching gluing matrix H_s (size (2s − 1)!! × (2s − 1)!!)
   and its bipartite restriction B_s on K_(s,s) (size s! × s!) factor modulo 2 across the 2^(2s−1)
   cuts U ⊆ S′ \ {r_0}, giving rank_(F_2)(H_s) ≤ 2^(2s−1) unconditionally, and satisfy the sharper
   bound rank_(F_2)(H_s) ≤ 2^(s−1) and rank_(F_2)(B_s) ≤ 2^(s−1) (verified directly for 1 ≤ s ≤ 5 in
   Computation R10(1); in general, H_s is the matchings connectivity matrix of Cygan–Kratsch–Nederlof,
   whose rank over F_2 is 2^(s−1), *J. ACM* **65** (2018), no. 3, Corollary 3.5 of arXiv:1211.1506).

**Assumptions.** Part 1 assumes Computations R2 and R4 for n = 7; parts 2 and 3, and the 2^(2s−1)
bilinear factorization of part 4, have no unproved or computational assumptions; the general 2^(s−1)
sharpening in part 4 quotes Cygan–Kratsch–Nederlof (*J. ACM* **65** (2018), no. 3, 12:1–12:46;
Corollary 3.5 checked in arXiv:1211.1506; verified directly for 1 ≤ s ≤ 5 in Computation R10(1)).
Corrected 2026-12-07: the earlier text attributed the bound to Bodlaender–Cygan–Kratsch–Nederlof
(2015) via a rank bound on the cut-indicator matrix, which is false (`proof.md#proof-of-r9`).

**Attribution.** Original to this project; part 3 adapts the Cut-and-Count parity principle of
Cygan et al. (*ACM Trans. Algorithms* **18** (2022), Art. 17; FOCS 2011) to Z_2-holonomy quotient
multigraphs, and part 4 combines Cut-and-Count bilinear gluing with the rank theorem for the matchings
connectivity matrix of Cygan–Kratsch–Nederlof (2018).

**Proof.** See [proof.md](proof.md#proof-of-r9).

**Formal verification.** Partial and conditional formalization (`formalization.state: IN_PROGRESS`;
supplied declarations reviewed by Gergely Várhelyi-Tóth on 2026-12-07 at commit
`1a1b2205e7b6c2f188dece4160006bd605e07669`):
- *Unconditional:* `a_seven_eq_orbit_sum`, `refl_fixed_edges_card_eq_two`, `affine_involution_free_iff`,
  `involution_mem_stabilizer_negFixed_even_or_one`, `not_mem_stabilizer_of_odd_negFixed_ge_three`,
  `antipodal_not_mem_stabilizer_of_odd`, `consistent_cuts_card_mod_two`, and `gluing_cut_bilinear_mod_two`.
- *Conditional on exact R2/R4 counts or minimal modular congruences:* `a_seven_div_factorial_eight_mod_sixteen`,
  `a_seven_div_factorial_eight_mod_sixteen_of_mod`, `card_B_seven_dvd_a_seven_iff`, and
  `card_B_seven_dvd_a_seven_iff_of_mod`.
The DP state bijection of part 3, coordinate-projection formulas of part 2, and `2^(s−1)` row-space
compression bound of part 4 are not yet formalized (`verification.md`).

**Dependencies.** Theorem R1; Lemmas Q0–Q2 and `zero-counts` (`proof.md`); Computations R2 and R4
(for part 1 only).

**Corrections.** 2026-12-07, after the researcher's proof review: part 3 said that parallel edge
bundles of even multiplicity cancel; this is false without equal holonomy (a 4-cycle with one edge
doubled into edges of holonomy 0 and 1 has one odd-holonomy Hamiltonian cycle, none after
cancelling), and the cancellation was not proved. Part 3 now states cancellation for pairs of equal
holonomy, with the hypothesis M ≥ 3 it needs; the proof is in `proof.md#proof-of-r9`.

<a id="r10"></a>
## Computation R10: modular gluing spectrum, Q_7 involution profile, Level-2 census, and SIS estimate of a(7)

**Statement.**

1. *2-adic Smith Normal Form spectrum of H_s and B_s (1 ≤ s ≤ 5).* Exact integer SNF computation
   (`snf_gluing.py`) gives rank_(F_2)(H_s) = rank_(F_2)(B_s) = 2^(s−1) for 1 ≤ s ≤ 5, full rational
   rank (2s − 1)!! for H_s with max v_2(SNF(H_s)) = (s − 1) + v_2((s − 1)!) (values 0, 1, 3, 4, 7),
   and rational rank C(2s − 2, s − 1) (values 1, 2, 6, 20, 70 < s!) for B_s with max v_2(SNF(B_s))
   equal to 0, 0, 1, 1, 3.
2. *2-bit Cut-and-Count parity benchmarks (`cc_mod2.cpp`).* Verified to match exact 128-bit frontier
   DP (`qfdp.cpp`) modulo 2 across 60 random holonomy multigraphs (odd and even counts) and all
   tested Q_5, Q_6, and Q_7 cyclic and involution quotients, achieving up to 58.4× peak-state
   reduction on Q_7 order-8 quotients where doubled edge bundles cancel modulo 2.
3. *Q_7 involution layer profile (`q7_involution_profile.py`).* Seven of the 10 active 64-vertex
   involution quotients of Q_7 (all 6 `C` jobs and `P 1+1+1+1+1+1+1−` ≅ Q_6) are bipartite with pure
   independent-set BFS layers (`(2, 10, 20, 20, 10, 2)` of width 20 on 6 jobs and `(2, 12, 24, 20, 6)`
   of width 24 on `C 1+1−1−1−1−1−1−`), while the 3 reflection quotients with 2-cycles (`P 1+1+1+1+1−2+`,
   `P 1+1+1−2+2+`, `P 1−2+2+2+`) are non-bipartite with width-20 BFS layers `(2, 10, 20, 20, 10, 2)`
   containing 16, 24, and 28 intra-layer edges. Determining O_2(7) mod 2 via Burnside's lemma requires
   the 10 fixed-point counts modulo 2^8 (1 job), 2^9 (3 jobs), 2^10 (2 jobs), and 2^11 (4 jobs).
4. *Exact S_7-canonical Hamming-level census on Q_7 (`level_census.cpp`).* Under the coordinate-
   permutation stabilizer S_7 (|S_7| = 5040), Q_7 has 1 canonical structure on Level 1 (multiplicity
   21) and **83,267** canonical structures on Level 2 (|V_2| = 21, compressed from 26,062,800 raw
   structures, total multiplicity 549,262,770), distributed across s = 1, …, 6 open paths as
   69, 1895, 13033, 31750, 28737, 7783 (verified distinct under exhaustive S_7 canonicalization).
5. *Heuristic Monte Carlo Sequential Importance Sampling estimates (part 5; statistical estimates establishing no parity or modular residue):*
   - On Q_7 (`sis_q7.c`, 5,000,000 trials, seed 20261206, α = 1.2, 180,180 hits, ESS = 4123.3,
     calibrated within 0.9σ of exact a(3), …, a(6) and +0.08σ on Q_6):
     a(7) ≈ (1.652 ± 0.026) × 10^53 (relative SE 1.56%), log₁₀ a(7) ≈ 53.218 ± 0.007,
     log₂ a(7) ≈ 176.79 ± 0.02, giving O_1(7) ≈ A159344(7) ≈ (2.561 ± 0.040) × 10^47.
   - Across all 10 active 64-vertex Q_7 involution quotients (`sis_q7_inv.c`, 1,000,000 trials/job,
     seed 20261206, α = 1.2, calibrated across all 6 Q_5 and 9 Q_6 involution jobs within 1.2σ and
     −0.46σ on the total Q_6 involution Burnside sum):
     A091299(6) ≈ (2.409 ± 0.022) × 10^25 directed Hamiltonian paths of Q_6 (relative SE 0.91%,
     ESS = 11,867.1; undirected A284673(6) ≈ (1.204 ± 0.011) × 10^25), total involution Burnside sum
     Σ_(ord(g)=2) Fix(g) ≈ (1.416 ± 0.006) × 10^30, and O_2(7) ≈ (4.390 ± 0.019) × 10^24
     (relative SE 0.44%).

**Assumptions.** Correctness of the programs in
[`experiments/2026-12-06-modular-gluing/`](experiments/2026-12-06-modular-gluing/) and
[`experiments/2026-12-06-q7-feasibility/`](experiments/2026-12-06-q7-feasibility/) and of the
compilers and machine that ran them. Parts 1–4 are exact computational checks; part 5 consists
strictly of heuristic Monte Carlo statistical estimates subject to sampling variance and establishes
no parity, modular residue, or exact divisibility bound.

**Attribution.** Original to this project (computed here).

**Method.** See [`experiments/2026-12-06-modular-gluing/README.md`](experiments/2026-12-06-modular-gluing/README.md),
[`experiments/2026-12-06-q7-feasibility/README.md`](experiments/2026-12-06-q7-feasibility/README.md),
and [`attempts/2026-12-06-q7-hamming-layer-explosion.md`](attempts/2026-12-06-q7-hamming-layer-explosion.md).

**Evidence of correctness.**
- `snf_gluing.py` computes Smith Normal Forms in exact arbitrary-precision Python integers.
- `cc_mod2.cpp` matches `qfdp.cpp` modulo 2 on 60/60 random odd/even holonomy multigraphs and on all
  tested hypercube quotients.
- `level_census.cpp` reproduces glued a(4) = 1344 and Haanpää and Östergård's published Q_6 Level-1
  (1) and Level-2 (3,446) canonical counts (p. 985), and verifies exhaustive S_n-orbit distinctness
  for all n ∈ {4, 5, 6, 7}.
- `sis_q7.c` was checked for exact tree expectation E[W] = 1344.0 on Q_4 and hits exact a(3) = 6,
  a(4) = 1344 (+0.89σ), a(5) = 906,545,760 (−0.48σ), and a(6) ≈ 3.58382 × 10^22 (+0.08σ) using
  disjoint 2^128-jumped `xoshiro256**` thread streams; `sis_q7_inv.c` hits all 6 active Q_5 jobs and
  all 9 active Q_6 jobs in `inv_n5.txt` and `inv_n6.txt` within 1.2σ (500,000 trials/job, −0.46σ on
  the total Q_6 Burnside involution sum), and its Q_6 path estimate A091299(6) ≈ 2.409 × 10^25 agrees
  with the bipartite endpoint-adjacency heuristic 128 a(6) / (6/32) ≈ 2.447 × 10^25.

**Formal verification.** Not formalized; computational and statistical result.

**Dependencies.** Theorem R9; Haanpää and Östergård [`HaanpaaOstergard2014`], Section 2 (for the
level-structure representation in part 4).

<a id="r11"></a>
## Corollary R11: improved divisibility of a(8) and a(9) beyond the stabilizer bound

**Statement.** Assuming Computation R8:

1. **32 · 8! = 1,290,240 = 2^12 · 315 divides a(8)** (equivalently, 2^6 = 64 divides a(8) / (8!/2)),
   improving Theorem R1(4)'s sharp stabilizer-order bound 16 · 8! | a(8) by a factor of 2 (and
   Theorem R1(3)'s bound 8 · 8! | a(8) by a factor of 4). Moreover,
   a(8) / (16 · 8!) ≡ 2 O_8(8) ≡ 2 O_8^(D_4)(8) (mod 4).
2. **32 · 9! = 11,612,160 = 2^12 · 2835 divides a(9)** (equivalently, 2^6 = 64 divides a(9) / (9!/2)),
   improving Theorem R1(3)–(4)'s sharp stabilizer-order bound 16 · 9! | a(9) by a factor of 2.
   Moreover, a(9) / (16 · 9!) ≡ 2 O_16(9) ≡ 2 O_16^(D_8)(9) (mod 4).

**Assumptions.** Computation R8 (specifically O_16(8) = 22,122,320 and O_32(9) = 36,777,920, each
independently verified across modulo-2^64 IE, modulo-(2^61 − 1) IE, and exact 128-bit Held–Karp DP,
plus O_8^(C_8)(8) = 88,261,561,764,984 and O_16^(C_16)(9) = 4,114,368,379,228,704 for the dihedral
refinement).

**Attribution.** Original to this project; no divisibility beyond n!/2 for a(8) or a(9) was found in
OEIS A066037 / A091302 or the literature consulted.

**Proof.** See [proof.md](proof.md#proof-of-r11).

**Formal verification.** Conditional formalization (`formalization.state: IN_PROGRESS`; statement
correspondence reviewed by Gergely Várhelyi-Tóth on 2026-12-07 at commit
`1a1b2205e7b6c2f188dece4160006bd605e07669`), separating unconditional orbit-sum/parity theorems from
R8-conditional deductions in `Research.Projects.HypercubeGrayCodes`:
- *Unconditional:* `a_eight_eq_orbit_sum`, `thirty_two_mul_factorial_eight_dvd_a_eight_iff`,
  `a_nine_eq_orbit_sum`, and `thirty_two_mul_factorial_nine_dvd_a_nine_iff`.
- *Conditional (on R8 counts or `4 ∣ O_top`):* `thirty_two_mul_factorial_eight_dvd_a_eight`,
  `a_eight_div_sixteen_mul_factorial_eight_mod_four`,
  `a_eight_div_sixteen_mul_factorial_eight_mod_four_of_mod`, `thirty_two_mul_factorial_nine_dvd_a_nine`,
  `a_nine_div_sixteen_mul_factorial_nine_mod_four`, and
  `a_nine_div_sixteen_mul_factorial_nine_mod_four_of_mod`
(`verification.md`; remains conditional / `IN_PROGRESS` pending R8).

**Dependencies.** Theorem R1 (part 4), Computation R8.

**Corrections.** 2026-12-07, after the researcher's proof review: the proof gave
O_16^(C_16)(9) = 512 · 8,035,875,740,681, which is false (the exact factorization is
32 · 128,574,011,850,897); the statement is unchanged, since only the parity of O_16^(C_16)(9) is used.

<a id="r12"></a>
## Theorem R12: Hamiltonian path identities, coordinate-reflection bijection, and dihedral reflection dichotomy

**Statement.**

1. *Hamiltonian path-cycle and prefix-divisibility identities.* Let `A091299(n)`, `A284673(n)`, and
   `A006070(n)` denote the numbers of directed Hamiltonian paths, undirected Hamiltonian paths, and
   non-cycle directed Hamiltonian paths of `Q_n`, respectively, and let `h_{0 -> *}(Q_n)` denote the
   number of directed Hamiltonian paths starting at `0 = (0, …, 0)`.
   - For all `n ≥ 1`, every directed Hamiltonian path starting at `0` ends at a vertex of odd Hamming
     weight, `A091299(n) = 2^n h_{0 -> *}(Q_n)`, and `A091299(n) = 2 · A284673(n)`.
   - For all `n ≥ 2`, `A091299(n) = A006070(n) + 2^(n+1) a(n)`, and `n(n − 1) ∣ h_{0 -> *}(Q_n)`,
     whence `2^n n(n − 1) ∣ A091299(n)` and `2^(n−1) n(n − 1) ∣ A284673(n)`.
2. *Universal `(1+)^n(1−)` coordinate-reflection bijection.* For every `n ≥ 2`, projecting a cycle of
   `Q_(n+1)` to its `x_0 = 0` facet defines a bijection from the undirected Hamiltonian cycles of
   `Q_(n+1)` fixed by the coordinate reflection `reflZero n : (x_0, x_1, …, x_n) ↦ (1 + x_0, x_1, …, x_n)`
   (conjugacy class `(1+)^n(1−)` in `B_(n+1)`) onto the undirected Hamiltonian paths of `Q_n`, with
   explicit two-sided inverse given by reflected Gray-code doubling (`doubleHamSeq`):
   `|Fix_(H(Q_(n+1)))((1+)^n(1−))| = A284673(n) = (1/2) A091299(n)`.
3. *Dihedral reflection dichotomy and dual walk equality.* Let `n ≥ 3`, `r ≥ 2`, and let `h = affine(t_h, π_h)`
   and `s = affine(t_s, π_s)` in `B_n` generate a free dihedral subgroup `D = ⟨h, s⟩ ≅ D_(2^r)` (`ord(h) = 2^r`,
   `s² = 1`, `shs = h^(−1)`), such that `s` and `hs` have unique `(1−)` coordinates `negFixedCoords(s) = {i_0}`
   and `negFixedCoords(hs) = {i_1}`.
   - *(Coordinate dichotomy.)* Either `i_0 ≠ i_1` and `i_0, i_1` lie in **disjoint `⟨π_h⟩`-orbits** on
     `Fin n`, or `i_0 = i_1` is a `(1+)` fixed coordinate of `h` (`π_h(i_0) = i_0` and `t_h(i_0) = 0`).
     Moreover, whenever `h` possesses at least one negative cycle `(2^b −)` (`b ≥ 1`) preserved setwise
     by `π_s`, the case `i_0 = i_1` is impossible.
   - *(Dual walk identity.)* On the central half-turn quotient `Q̃ = Q_n / ⟨h^(2^(r−1))⟩`, write
     `W_Q̃(h, s)` for the number of walks from `Ã_s` to `Ã_(hs)` of Theorem R7(3). The `D`-orbit-preserving
     automorphism `[x]_z ↦ [s(x)]_z`, combined with walk reversal, maps the walks counted by `W_Q̃(h, s)`
     bijectively onto those counted by `W_Q̃(h, sh)`, and the automorphism `[x]_z ↦ [h(x)]_z` maps the
     latter onto those counted by `W_Q̃(h, hs)` (since `h(sh)h⁻¹ = hs`). Hence `W_Q̃(h, hs) = W_Q̃(h, s)`.
     Moreover `C_(C_(B_n)(h))(hs) = C_(C_(B_n)(h))(s)`, so `|[hs]_(C_(B_n)(h))| = |[s]_(C_(B_n)(h))|`
     in all dimensions.
4. *Universal non-self-duality in non-power-of-2 dimensions.* Suppose `2^(r−1) < n < 2^r` (`r ≥ 2`), and
   let `⟨h, s⟩ ≅ D_(2^r)` be a maximal-order active dihedral subgroup in `B_n` (`ord(h) = 2^r`,
   `negFixedCoords(s) = {i_0}`, `negFixedCoords(hs) = {i_1}`). Then `ord(π_h) = 2^(r−1)` with a unique
   `⟨π_h⟩`-orbit `O_max` of cardinality `2^(r−1)` (which is negative and `π_s`-invariant), exactly one of
   `i_0, i_1` belongs to `O_max` (`|orb(·)| = 2^(r−1)`) while the other lies outside `O_max`
   (`|orb(·)| ≤ n − 2^(r−1) < 2^(r−1)`), and consequently **no `g ∈ N_(B_n)(⟨h⟩)` conjugates `s` to `hs`**.
   Every active reflection family of `N_(B_n)(⟨h⟩)` therefore splits into distinct dual pairs `{[s], [hs]}`
   with equal walk counts `W_Q̃(h, s) = W_Q̃(h, hs)`. By contrast, at powers of 2 (`n = 2^r`, such as `(2−)^2`
   on `Q_4` and `(4−)^2` on `Q_8`), self-dual classes `[s] = [hs]` in `N_(B_n)(⟨h⟩)` do occur.

**Assumptions.** None.

**Attribution.** Part 1 formalizes elementary/folklore hypercube Hamiltonian-path relations (see OEIS
[`OEIS-A091299`], [`OEIS-A284673`], [`OEIS-A006070`]); part 2 upgrades the `(1+)^(n−1)(1−)` projection
identity of Theorem R9(2) to a constructive facet bijection formalized in Lean 4; parts 3 and 4 are
original to this project.

**Proof.** See [proof.md](proof.md#proof-of-r12).

**Formal verification.** Partial formalization (`formalization.state: IN_PROGRESS`; formalized parts
reviewed by Gergely Várhelyi-Tóth on 2026-12-07 at commit
`1a1b2205e7b6c2f188dece4160006bd605e07669`; parts 1 and 2 complete, parts 3 and 4 core
group-theoretic dichotomy and unconditional non-self-duality complete; only part 3's half-quotient
dual walk bijection `W_Q̃(h, hs) = W_Q̃(h, s)` remains unformalized in Lean): `parityV_end_of_dirHamPath`,
`parityV_end_eq_one_of_start_zero`, `dirPaths_eq_two_pow_mul_from_zero`, `pathEdgesOf_eq_iff`,
`dirPaths_eq_two_mul_undirPaths`, `card_isHamSeq_eq_two_pow_succ_mul_a`,
`dirPaths_eq_nonCycleDirPaths_add`, `mul_pred_dvd_dirPathsFromZero`,
`two_pow_mul_pred_dvd_dirPaths`, `card_fixed_reflZero_eq_undirPaths`,
`two_mul_card_fixed_reflZero_eq_dirPaths`, `same_negFixedCoord_imp_posFixed_of_mul`,
`disjoint_orbit_of_ne_fixed_dihedral`, `orbit_card_eq_of_conj_dihedral`,
`non_self_dual_maximal_dihedral`, `orderOf_perm_eq_half_of_maximal_affine`,
`card_orbit_zpowers_eq_half_of_odd_sum`, `negFixed_in_max_orbit_of_dihedral_even`, and
`non_self_dual_maximal_dihedral_unconditional` (eliminating the `horb_max` premise, while retaining
as stated the non-power-of-2 dimension hypothesis `2^(r-1) < n < 2^r` and active maximal dihedral
hypotheses) in `Research.Projects.HypercubeGrayCodes` (`verification.md`).

**Dependencies.** Theorem R1, Theorem R7, Theorem R9(2).

**Corrections.** 2026-12-07, after the researcher's proof review: part 3 said that
`[x]_z ↦ [(hs)(x)]_z` with walk reversal maps `(Ã_s, Ã_(hs))` to `(Ã_(hs), Ã_s)`; this is false for
`r ≥ 2` (`hs` fixes `Ã_(hs)` setwise and sends `Ã_s` to `Ã_(h²s)`). The statement now describes the
two-step map used in the proof, which was correct. The equality of the `C_(B_n)(h)`-class sizes is now
proved directly; the earlier argument gave only `|[hs]| = |[sh]|`.

<a id="r13"></a>
## Computation R13: exact maximal-symmetry orbit count on Q_10 and S_n-canonical path-structure census on Q_2..Q_7

**Statement.**

1. *Maximal-symmetry orbits on the 10-cube Q_10 (1,024 vertices).* By Theorem R1(4), the maximum
   stabilizer order of a Hamiltonian cycle of Q_10 in B_10 (|B_10| = 2^10 · 10! = 3,715,891,200) is
   2^(⌈log₂ 10⌉ + 1) = 32, realized solely by dihedral subgroups D_16. Among the 4 free rotation
   classes of order 16 in B_10, only the two even-translation classes `(1+)(1−)(8−)` and `(2−)(8−)`
   admit active free dihedral extensions; by Theorem R12(4) (2^3 < 10 < 2^4), each has a single
   non-self-dual pair of reflection orbits {[s], [hs]} on the 32-orbit bipartite central half-quotient
   Q̃ = Q_10 / ⟨h^8⟩ (512 vertices), giving:
   - `(1+)(1−)(8−)` (|C_(B_10)(h)| = 64, |[s]_(C(h))| = 8): W_Q̃(h, s) = W_Q̃(h, hs) =
     86,651,939,515,547,264, paired contribution 2 · (8/64) W_Q̃ = 21,662,984,878,886,816;
   - `(2−)(8−)` (|C_(B_10)(h)| = 64, |[s]_(C(h))| = 16): W_Q̃(h, s) = W_Q̃(h, hs) =
     329,628,578,380,537,280, paired contribution 2 · (16/64) W_Q̃ = 164,814,289,190,268,640;
   - total maximal-symmetry orbits:
     **O_32(10) = O_32^(D_16)(10) = 186,477,274,069,155,456 = 128 · 1,456,853,703,665,277**.
2. *Middle-cut Hamiltonian path verification (2 ≤ n ≤ 5) and canonical Level-2 path census on Q_6 and Q_7.*
   Implementing `S_n`-canonical Hamming-layer dynamic programming (`q6_paths.cpp`) across `T_0` (cycle
   fragments), `T_1` (path fragments starting at `0` with unpaired terminal `-3`), and `T_(V_1,end)`
   (fragments with one interior endpoint in `V_1`):
   - for 2 ≤ n ≤ 5, middle-cut gluing reproduces exact `a(2..5) = 1, 6, 1344, 906545760`,
     `A091299(2..5) = 8, 144, 91392, 187499658240`, `A284673(2..5) = 4, 72, 45696, 93749829120`,
     `A006070(2..5) = 0, 48, 48384, 129480729600`, and `h_(0→1→3)(Q_3..Q_5) = 3, 476, 292968216`;
   - on Q_6 (|S_6| = 720, |V_2| = 15), Level 2 has `3,446` canonical states in `T_0` (mult `3,502,620`),
     `4,102` in `T_1` (mult `2,965,140`, `1.190×` `T_0`), and `6,145` in `T_(V_1,end)` (mult `8,576,550`,
     `1.783×` `T_0`);
   - on Q_7 (|S_7| = 5,040, |V_2| = 21), Level 2 has `83,267` canonical states in `T_0` (mult
     `549,262,770`), `94,970` in `T_1` (mult `475,098,540`, `1.141×` `T_0`), and `154,994` in
     `T_(V_1,end)` (mult `1,295,182,476`, `1.861×` `T_0`).

**Assumptions.** Correctness of the programs in
[`experiments/2026-12-06-general-quotients/`](experiments/2026-12-06-general-quotients/) and
[`experiments/2026-12-06-q6-paths/`](experiments/2026-12-06-q6-paths/) and of the compilers and
machine that ran them; Theorems R1 (part 4), R7, and R12.

**Attribution.** Original to this project (computed here). No symmetry-orbit counts of Hamiltonian
cycles for Q_10 or `S_n`-canonical Level-2 path-structure censuses on Q_6 and Q_7 were found in
[`HaanpaaOstergard2014`], [`GregorMerinoMutze2022`], or OEIS A066037 / A159344 / A091299 / A284673 / A006070.

**Method.** See [`experiments/2026-12-06-general-quotients/README.md`](experiments/2026-12-06-general-quotients/README.md),
[`experiments/2026-12-06-q6-paths/README.md`](experiments/2026-12-06-q6-paths/README.md), and
[`attempts/2026-12-06-q6-paths-level3-barrier.md`](attempts/2026-12-06-q6-paths-level3-barrier.md).

**Evidence of correctness.**
- For Q_10, every walk count is strictly bounded by 64 · 9^31 < 2^105 < 2^127, so 128-bit arithmetic
  in `dih_fast_mt.c` (`-DUSE_I128`) has zero overflow. Both active classes were independently evaluated
  on their dual reflection partner jobs (`Jobs 1` and `3`) by a separate 16-lane 32-bit SIMD solver
  (`dih_v16_crt.c`), matching `86,651,939,515,547,264 mod 2^32 = 3,656,138,368` and
  `329,628,578,380,537,280 mod 2^32 = 305,159,616` identically and confirming both implementations
  together with Theorem R12(3)'s dual walk equality; both `dih_fast_mt` and `dih_v16_crt` were first
  verified across all 21 D_8(Q_8) jobs and both D_16(Q_9) jobs.
- Both Q_10 walk counts divide cleanly by 8 (`8/64 = 1/8` and `16/64 = 1/4`), yielding integer single-orbit
  contributions even before pairing `{[s], [hs]}`.
- `q6_paths.cpp` matches Held–Karp per-layer path counts on Q_2..Q_4, OEIS A066037 / A091299 / A284673 /
  A006070 on Q_2..Q_5, Haanpää and Östergård's Q_6 Level-2 `T_0` count (`3,446`), and `level_census.cpp`'s
  Q_7 Level-2 `T_0` count (`83,267`).

**Formal verification.** Not formalized; computational result.

**Dependencies.** Theorem R1 (part 4), Theorem R7, Theorem R12.

<a id="r14"></a>
## Corollary R14: improved divisibility of a(10) beyond the stabilizer bound

**Statement.** Assuming Computation R13:

- **64 · 10! = 232,243,200 = 2^14 · 14,175 divides a(10)** (equivalently, 2^7 = 128 divides
  A091302(10) = a(10) / (10!/2)), improving Theorem R1(4)'s sharp stabilizer-order bound
  32 · 10! = 116,121,600 | a(10) by a factor of 2 (and the classical bound 10!/2 = 1,814,400 | a(10)
  by a factor of 128). Moreover,
  a(10) / (32 · 10!) ≡ 2 O_16(10) (mod 4).

**Assumptions.** Computation R13 (`O_32(10) = 186,477,274,069,155,456`, dual-verified across exact
128-bit `dih_fast_mt` on Jobs 0, 2 and 16-lane SIMD `dih_v16_crt` modulo 2^32 on Dual Jobs 1, 3).

**Attribution.** Original to this project; no divisibility beyond n!/2 for a(10) was found in
OEIS A066037 / A091302 or the literature consulted.

**Proof.** See [proof.md](proof.md#proof-of-r14).

**Formal verification.** Conditional formalization (`formalization.state: IN_PROGRESS`; statement
correspondence reviewed by Gergely Várhelyi-Tóth on 2026-12-07 at commit
`1a1b2205e7b6c2f188dece4160006bd605e07669`), separating unconditional vs. conditional results in
`Research.Projects.HypercubeGrayCodes`:
- *Unconditional:* `thirty_two_mul_factorial_ten_dvd_a_ten` (`R1(4)`), `a_ten_eq_orbit_sum`, and
  `sixty_four_mul_factorial_ten_dvd_a_ten_iff` (`64 · 10! ∣ a 10 ↔ Even O_32(10)`).
- *Conditional (on exact `R13` count or `4 ∣ O_32(10)`):* `sixty_four_mul_factorial_ten_dvd_a_ten`,
  `a_ten_div_thirty_two_mul_factorial_ten_mod_four`, and
  `a_ten_div_thirty_two_mul_factorial_ten_mod_four_of_mod`
(`verification.md`; remains conditional / `IN_PROGRESS` pending R13).

**Dependencies.** Theorem R1 (part 4), Computation R13.

<a id="r15"></a>
## Theorem R15: symmetry-orbit decomposition and universal divisibility for hypercube Hamiltonian paths

**Statement.** Let `n ≥ 1`, let `𝒫(Q_n)` denote the set of undirected Hamiltonian paths of `Q_n`
(cardinality `A284673(n)`), and let `P_s(n)` denote the number of `B_n`-orbits on `𝒫(Q_n)` whose
stabilizer has order `s`.

1. *Stabilizer dichotomy and active reflections.* For every `P ∈ 𝒫(Q_n)`, `|Stab_(B_n)(P)| ∣ 2`.
   Any non-identity `g ∈ Stab_(B_n)(P)` reverses `P`, acts as an involution freely on `V(Q_n)`,
   fixes a unique midpoint edge `{x, g(x)}` of `P`, and has signed cycle type
   `(1^+)^f (1^-)^1 (2^+)^c` with `f + 1 + 2c = n` (`#(negFixedCoords(g)) = 1`,
   `|C_(B_n)(g)| = 2^n f! c!`), whose quotient `Q_n / ⟨g⟩` on `M = 2^(n−1)` vertices is a
   **simple** graph.
2. *Exact orbit-stabilizer decomposition.* For all `n ≥ 1`,
   `A284673(n) = 2^(n−1) n! (P_2(n) + 2 P_1(n))`,
   `A091299(n) = 2^n n! (P_2(n) + 2 P_1(n))`,
   `A003043(n) = n! (P_2(n) + 2 P_1(n))`, and
   `A342631(n) = A003043(n) / n! = P_2(n) + 2 P_1(n)`.
3. *Universal divisibilities and parity criterion.* Unconditionally: `2^(n−1) n! ∣ A284673(n)`,
   `2^n n! ∣ A091299(n)`, and `n! ∣ A003043(n)` for all `n ≥ 1`; and `2^n n! ∣ A006070(n)` for all
   `n ≥ 3`. Moreover, for all `n ≥ 1`,
   `2^n n! ∣ A284673(n) ⟺ 2^(n+1) n! ∣ A091299(n) ⟺ 2 ∣ A342631(n) ⟺ P_2(n) is even`.
4. *Recursive Burnside formula and path-level `reflZero` bijection.* For every `n ≥ 1`,
   `|Fix_(𝒫(Q_(n+1)))(reflZero n)| = A091299(n)` (constructive bijection via reflected Gray-code
   path doubling `doubleDirPath`), and for every `n ≥ 2`
   `P_2(n) = A342631(n − 1) + Σ_(c = 1)^⌊(n−1)/2⌋ 2 · Fix_(𝒫(Q_n))((1^+)^(n−1−2c)(1^-)(2^+)^c) / (2^n (n − 1 − 2c)! c!)`,
   where `Fix_(𝒫(Q_n))(g)` equals the number of directed Hamiltonian paths of the simple quotient
   `Q_n/⟨g⟩` that start at an orbit `{x, g(x)}` with `x ~ g(x)`. (For `n = 1`, `P_2(1) = 1`.)

**Assumptions.** None (for `n ≥ 1`; `n ≥ 3` for `A006070(n)`; `n ≥ 2` for the Burnside formula of
part 4).

**Attribution.** The identity `A003043(n) = n! · A342631(n)` is recorded in [`OEIS-A342631`] and
`A091299(n) = 2^n · A003043(n) = 2 · A284673(n)` in [`OEIS-A091299`], [`OEIS-A284673`],
[`OEIS-A003043`]; the path-stabilizer classification `|Stab_(B_n)(P)| ∣ 2`, exact orbit-stabilizer
decomposition in terms of `P_1(n)` and `P_2(n)`, universal `2^(n−1) n!` / `2^n n!` divisibilities,
parity criterion, simple-quotient Burnside recursion, and path-level `reflZero` bijection are
original to this project (not found in the OEIS entries or Gray-code literature consulted).

**Proof.** See [proof.md](proof.md#proof-of-r15).

**Formal verification.** Partial formalization (`formalization.state: IN_PROGRESS`; formalized portions
reviewed by Gergely Várhelyi-Tóth on 2026-12-07 at commit
`1a1b2205e7b6c2f188dece4160006bd605e07669`): complete unconditional formalization of parts 1–3 and the
path-level `reflZero` bijection of part 4 (excluding the simple-quotient Burnside sum evaluation on
`Q_n/⟨g⟩`): `UndirHamPath`, `pathOrbitsWithStabCard`, `card_stabilizer_undirHamPath_dvd_two`,
`path_stabilizer_involution_negFixed_eq_one`, `undirPaths_eq_orbit_sum`, `dirPaths_eq_orbit_sum`,
`two_pow_pred_mul_factorial_dvd_undirPaths`, `two_pow_mul_factorial_dvd_dirPaths`,
`factorial_dvd_dirPathsFromZero`, `two_pow_mul_factorial_dvd_nonCycleDirPaths`,
`two_pow_mul_factorial_dvd_undirPaths_iff`, `two_pow_succ_mul_factorial_dvd_dirPaths_iff`,
`doubleDirPath`, `doubleDirPath_isDirHamPath`, and `card_fixed_path_reflZero_eq_dirPaths` in
`Research.Projects.HypercubeGrayCodes` (`verification.md`).

**Dependencies.** Theorem R1 (part 4, used via `two_pow_mul_factorial_dvd_sharp` for `A006070(n)`),
Theorem R7(4) (for `|C_(B_n)(g)|`), Theorem R9(2), Theorem R12(1)–(2).

**Corrections.** 2026-12-07, after the researcher's proof review: the Burnside formula of part 4 was
stated for `n ≥ 1`, but at `n = 1` it uses `A342631(0)`, which is not defined; it is now stated for
`n ≥ 2`. The proof now defines the walk count `W_P(g)`, proves both directions of `Fix_P(g) = W_P(g)`,
derives the factor 2 and `|C_(B_n)(g_c)| = 2^n f! c!`, and evaluates the term `c = 0`.

<a id="r16"></a>
## Computation R16: exact symmetric Hamiltonian path orbit counts P_2(1..6) and Q_1..Q_5 total path orbits

**Statement.** Evaluating the active reflection quotients of Theorem R15(4) on `Q_1, …, Q_6` gives
the exact numbers `P_2(n)` of reversible (`|Stab| = 2`) `B_n`-orbits of undirected Hamiltonian paths
and, combined with `A284673(1..5)`, the exact rigid (`P_1(n)`) and total (`P(n) = P_1(n) + P_2(n)`)
orbit counts for `1 ≤ n ≤ 5`:

| n | P_2(n) (reversible) | P_1(n) (rigid) | P(n) = P_1(n) + P_2(n) | A284673(n) |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 1 | 1 |
| 2 | 1 | 0 | 1 | 4 |
| 3 | 3 | 0 | 3 | 72 |
| 4 | 24 | 107 | 131 | 45,696 |
| 5 | 11,854 | 24,408,091 | 24,419,945 | 93,749,829,120 |
| 6 | 28,739,648,360 | unknown | unknown | divisible by 46,080 |

On `Q_6` (`M = 32` quotient vertices), the three active reflection classes `(1^+)^5(1^-)`,
`(1^+)^3(1^-)(2^+)`, and `(1^+)(1^-)(2^+)^2` evaluate to:
- `(1^+)^5(1^-)` (`|C_(B_6)(g)| = 7,680`): `Fix_𝒫(g) = 187,499,658,240 = A091299(5)`, contributing
  `48,828,036 = A342631(5)` orbits;
- `(1^+)^3(1^-)(2^+)` (`|C_(B_6)(g)| = 384`): `Fix_𝒫(g) = 795,005,945,856`, contributing
  `4,140,655,968` orbits;
- `(1^+)(1^-)(2^+)^2` (`|C_(B_6)(g)| = 128`): `Fix_𝒫(g) = 1,571,210,518,784`, contributing
  `24,550,164,356` orbits;
- sum: **`P_2(6) = 28,739,648,360 = 8 · 3,592,456,045`** (even!).

**Assumptions.** Correctness of the programs in
[`experiments/2026-12-07-symmetric-paths/`](experiments/2026-12-07-symmetric-paths/) and of the
compilers and machine that ran them; Theorem R15 and OEIS [`OEIS-A284673`] (`n ≤ 5` values for
`P_1(1..5)` and `P(1..5)`).

**Attribution.** Original to this project (computed here); `P_2(6)` depends only on exact
32-vertex reflection-quotient enumeration and bypasses direct exact enumeration of `A091299(6)`. No
values of `P_2(n)` or `P(n)` (`1 ≤ n ≤ 6`) were found in the OEIS entries or literature consulted.

**Method.** See [`experiments/2026-12-07-symmetric-paths/README.md`](experiments/2026-12-07-symmetric-paths/README.md).
Two independent inclusion–exclusion solvers (`path_ie_mt.c` 8-lane 64-bit meet-in-the-middle SIMD,
modulo `2^64` and `2^61 − 1`, CRT `> 2^125`; and `path_ie_v16.c` 16-lane 32-bit constant-low-mask
SIMD, modulo `2^32`, `268,435,399`, and `268,435,367`, CRT `> 2^87.9`) evaluate every active class
for `1 ≤ n ≤ 6`, strictly exceeding the `Q_6` walk bound `32 · 6^31 < 2^86`.

**Evidence of correctness.**
- `prep_paths.py selftest` verifies quotient graph simplicity, vertex degrees, bridge counts, and
  exact agreement with subset Held–Karp dynamic programming on `Q_1..Q_5`.
- `combine_paths.py` verifies exact CRT agreement between `path_ie_mt.c` and `path_ie_v16.c` on
  every class of `Q_1..Q_6`, exact agreement with `A091299(n − 1)` on every `c = 0` class
  `(1^+)^(n−1)(1^-)`, and integer divisibility `2 Fix_𝒫(g) / |C_(B_n)(g)|`.
- All three exact `Q_6` counts (`187,499,658,240`, `795,005,945,856`, `1,571,210,518,784`) match
  byte-for-byte with the corresponding `Q_7` Klein-group `P`-rows
  (`1+1+1+1+1+1-1-/1+1+1+1+1+1+1-/1+1+1+1+1+1+1-`, `1+1+1+1-1-2+/1+1+1+1+1+1+1-/1+1+1+1+1-2+`, and
  `1+1-1-2+2+/1+1+1+1+1+1+1-/1+1+1-2+2+`) in
  [`experiments/2026-12-05-order-four/result4_n7.txt`](experiments/2026-12-05-order-four/result4_n7.txt),
  computed independently by `count4.c` and `count5.c` (giving a three-algorithm verification).

**Formal verification.** Not formalized; computational result.

**Dependencies.** Theorem R12(2), Theorem R15.

<a id="r17"></a>
## Corollary R17: improved divisibility of A284673(6), A091299(6), A006070(6), and A342631(6) beyond the universal bound

**Statement.** Assuming Computation R16 (`P_2(6) = 28,739,648,360` is even), without computing
`A091299(6)` itself:

1. **`2^6 · 6! = 46,080 = 2^10 · 45` divides `A284673(6)`**, improving Theorem R15's universal bound
   `2^5 · 6! = 23,040` by a factor of `2` and our previous prefix-stabilizer bound
   `960 ∣ A284673(6)` (`R9(2)`) by a factor of `48`.
2. **`2^7 · 6! = 92,160 = 2^11 · 45` divides `A091299(6)` and `A006070(6)`**.
3. **`2` divides `A342631(6)`** (equivalently, `2 · 6! = 1,440` divides `A003043(6)`).
4. **`2^10 = 1,024` divides `|Fix_(H(Q_7))((1^+)^6(1^-))|`**, and **`2^11` divides it if and only
   if `P_1(6)` is even** (reducing the modulo-`2^11` requirement of Job 1 of `O_2(7)` to the single
   bit `P_1(6) mod 2`).

**Assumptions.** Computation R16 (`P_2(6) = 28,739,648,360`, three-way verified by `path_ie_mt.c`,
`path_ie_v16.c`, and `result4_n7.txt`).

**Attribution.** Original to this project; no divisibility of `A284673(6)`, `A091299(6)`,
`A006070(6)`, or `A342631(6)` at this strength was found in the OEIS entries or literature consulted.

**Proof.** See [proof.md](proof.md#proof-of-r17).

**Formal verification.** Conditional formalization (`formalization.state: IN_PROGRESS`; statement
correspondence reviewed by Gergely Várhelyi-Tóth on 2026-12-07 at commit
`1a1b2205e7b6c2f188dece4160006bd605e07669`) in `Research.Projects.HypercubeGrayCodes` (assuming either
exact `P_2(6) = 28739648360` from R16 or minimal parity / mod-4 hypotheses):
`sixty_four_mul_factorial_six_dvd_undirPaths_six`, `one_twenty_eight_mul_factorial_six_dvd_dirPaths_six`,
`one_twenty_eight_mul_factorial_six_dvd_nonCycleDirPaths_six`,
`two_dvd_dirPathsFromZero_six_div_factorial_six`, `ten_twenty_four_dvd_card_fixed_reflZero_six`,
`ten_twenty_four_dvd_card_fixed_reflZero_six_of_even`,
`two_pow_eleven_dvd_card_fixed_reflZero_six_iff`, and
`two_pow_eleven_dvd_card_fixed_reflZero_six_iff_of_mod` (`verification.md`; remains conditional /
`IN_PROGRESS` pending R16).

**Dependencies.** Theorem R1(4), Theorem R12(1)–(2), Theorem R15(2)–(3), Computation R16.

**Corrections.** 2026-12-07, after the researcher's proof review: the proof of `2^7 · 6! ∣ A006070(6)`
cited Theorem R15(3)–(4), which gives only `2^6 · 6!`; it now uses `A091299(6) = A006070(6) + 2^7 a(6)`
(Theorem R12(1)) and `6! ∣ a(6)`. The statement is unchanged.
