# Results

Precise statements of the results of this project. Each result has an HTML anchor
(`<a id="r1"></a>`) that matches its `statement_ref` in `metadata.yaml` and follows the structure of
[`templates/theorem.md`](../../templates/theorem.md).

The status of each result is recorded in `metadata.yaml`; it is not repeated here. Notation
is fixed in [`problem.md`](problem.md): a(n) is the number of Hamiltonian cycles of Q_n,
B_n = Aut(Q_n), N = 2^n, and |Stab(C)| = 2^s(C). None of the results is formalized in Lean.

<a id="r1"></a>
## Theorem R1: stabilizers of Hamiltonian cycles and a divisibility of a(n)

**Statement.** Let n ≥ 2 and let C be a Hamiltonian cycle of Q_n.

1. Stab(C) is isomorphic to a subgroup of the dihedral group of order 2N; in particular
   |Stab(C)| is a power of 2.
2. The rotations of C that lie in Stab(C) form a cyclic subgroup of index at most 2, of
   order at most 2^(⌊log₂ n⌋ + 1). Hence |Stab(C)| ≤ 2^(⌊log₂ n⌋ + 2).
3. a(n) is divisible by 2^n n! / 2^(⌊log₂ n⌋ + 2). For n = 7 this number is 8! = 40320.

**Assumptions.** None beyond n ≥ 2.

**Attribution.** Part 1 and the orbit counting behind part 3 are elementary. The bound on the
rotations in part 2 is, in a sharper form, Lemma 3.2 of Gregor, Merino and Mütze
[`GregorMerinoMutze2022`] (quoted below); the proof in `proof.md` is independent of it and
gives the weaker bound stated here. We did not find part 3 stated in the literature we
consulted (`background.md`); OEIS A066037 records only that a(n) is a multiple of n!/2. As
an immediate consequence of known facts it may well be folklore.

**Proof.** See [proof.md](proof.md#proof-of-r1).

**Formal verification.** Not formalized.

**Dependencies.** |B_n| = 2^n n! and the description of B_n (quoted).

**Remarks.**
- Gregor, Merino and Mütze define a Hamiltonian cycle to be k-symmetric when the rotation by
  N/k positions is induced by an automorphism, and prove (their Lemma 3.2, quoted from the
  arXiv version, not re-derived here) that for n ≥ 3 this forces k = 2^i < 2n; their
  Theorem 3.8 states that the largest such k is 2^⌈log₂ n⌉ for n ≥ 3. With this, part 2
  improves to |Stab(C)| ≤ 2^(⌈log₂ n⌉ + 1), which differs from the bound above only when n
  is a power of 2, and part 3 to divisibility by 2^n n! / 2^(⌈log₂ n⌉ + 1) (for n = 4:
  48 instead of 24).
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

**Attribution.** Original to this project (computed here).

**Method.** See [`experiments/2026-12-05-symmetric-cycles/`](experiments/2026-12-05-symmetric-cycles/).
Every Hamiltonian cycle with |Stab(C)| ≥ 8 is invariant under a cyclic group of rotations of
order 8, or under a dihedral group of order 8 whose rotations have order 4 (proof of R3). For
each conjugacy class of such groups the invariant cycles are enumerated in a quotient graph,
the full stabilizer of each is computed, and the orbits are counted by the mass formula
(`experiments/…/README.md`).

**Evidence of correctness.**
- n = 4: an independent brute force over all 1344 Hamiltonian cycles and all 384
  automorphisms gives the same numbers, and 9 orbits in total (OEIS A159344 gives 9).
- n = 5: an independent brute force over all 906545760 Hamiltonian cycles; see the
  experiment's README for its outcome.
- n = 3, 5: the residue that R3's argument predicts from these numbers, a(n)/(odd part of
  |B_n| · 2^(v₂|B_n| − 4)) ≡ 2 (mod 4), agrees with the known values of a(n). For n = 4, 6 the
  predicted residue 0 also agrees.
- n ≤ 6: two implementations (Python, and C with a reduction by conjugation) agree job by job.
- n = 7: the cycle counts of the order-8 rotation searches agree with the Python
  implementation; every mass-formula quotient is an integer, job by job.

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
orbits with |Stab| = 4. These cycles are invariant under the half-turn of the cycle, whose
quotient has 64 vertices; their enumeration was not attempted.
