# Verification record

Formal verification record for this project, following
[`VERIFICATION.md`](../../VERIFICATION.md). For each result whose formalization is
`VERIFIED`, add a report using
[`templates/verification-report.md`](../../templates/verification-report.md).

## Lean modules

| Purpose | Module | File |
|---|---|---|
| Verified results | `Research.Projects.SymmetricHamiltonianPathsMod4` | `Research/Projects/SymmetricHamiltonianPathsMod4.lean` |
| Exploratory work (may contain `sorry`) | `Exploratory.SymmetricHamiltonianPathsMod4` | `Exploratory/SymmetricHamiltonianPathsMod4.lean` |

## Reports

Reports are in chronological order. R6 and R7 are not formally verified in the sense of
`VERIFICATION.md`: the last entry is a draft for the researcher's review.

### Verification report: R1 to R5 — 2027-01-01

**Results.** R1 to R5 as stated in [`results.md`](results.md).

**Formal statements** (namespace `Research.Projects.SymmetricHamiltonianPathsMod4`). R1:

```lean
theorem four_dvd_card_hamiltonian_of_rank {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (τ : G ≃g G) (hτ : ∀ x, τ (τ x) = x)
    (hm : 4 ≤ (univ.filter fun x => τ x ≠ x).card) {u v : V} (hu : τ u = u) (hv : τ v = v)
    (M : Matrix V V (ZMod 2)) (hM : ∀ x y, x ≠ y → (M x y = 1 ↔ G.Adj x y))
    (hr : 2 * M.rank + 1 < Fintype.card V) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian}
```

R2, R3 and R4 together:

```lean
theorem four_dvd_card_hamiltonian_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (huv : u ≠ v) (hu : τ u = u) (hv : τ v = v)
    (hm : 6 ≤ (univ.filter fun x => τ x ≠ x).card)
    (hm8 : (univ.filter fun x => τ x ≠ x).card ≠ 8)
    (hK : Fintype.card V % 4 = 1 ∨ Fintype.card V % 4 = 2 ∨ Fintype.card V % 8 = 7) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian}
```

`four_dvd_of_card_mod_four_eq_one` (R2) has `hK : Fintype.card V % 4 = 1`, needs only
`4 ≤ (univ.filter fun x => τ x ≠ x).card`, and has neither `hm8` nor `huv`.
`four_dvd_of_card_mod_four_eq_two` (R3) and `four_dvd_of_card_mod_eight_eq_seven` (R4) are the
other two cases, with the hypotheses above. R5 has the hypotheses above except `hK`, and the
conclusion, in `ZMod 4`,

```lean
    -(-1) ^ Fintype.card V * (Nat.card {q : G.Walk u v // q.IsHamiltonian} : ZMod 4) =
      ((univ.filter fun I : Finset V =>
        v ∉ I ∧ (blk (twist (lap2 G) u v v v) I).det ≠ 0).card : ZMod 4)
```

**Declarations** (fingerprints printed by `scripts/audit`). The definitions fingerprints are in
`metadata.yaml`.

| Declaration | Result and role | Statement fingerprint |
|---|---|---|
| `four_dvd_card_hamiltonian_of_rank` | R1, main | `sha256:a6b18ef18c3bbb86294af2916bd761ed99fe158d11b73da779b2f18a9865a221` |
| `four_dvd_of_card_mod_four_eq_one` | R2, main | `sha256:bbc0ea4f3f8c266a926eccc2f88bcc0618af10c1649d25e7217ed118d6c13047` |
| `four_dvd_of_card_mod_four_eq_two` | R3, main | `sha256:e4b3f0b9641d51944a24fcdd77428bbe09964e19d1f981192171d89aaa7d60ed` |
| `four_dvd_of_card_mod_eight_eq_seven` | R4, main | `sha256:07203be5071d25609714a4124733420926c1d7457e6d0abe847c8c85efef44be` |
| `four_dvd_card_hamiltonian_paths` | R2 to R4 together, auxiliary | `sha256:df4afafc0e55a4390c5680b1602e2307eff8d01fcd2253f1fb552f987ffe26f9` |
| `card_hamiltonian_eq_card_minors` | R5, main | `sha256:8d7fc3ed3546347088c56a2dfd1e7d317753ad747966ce017fccde0df322083f` |
| `exGraph_lapMatrix_sq` | R3, auxiliary | `sha256:66d0307efb7aa198397255390ecb2bc52f8cd59b88e1d890f698f5bdab5b95df` |
| `exAut_spec` | R3, auxiliary | `sha256:a59f5f20df67e40cba7a313045ec35dcd7347004963f70e55a36b3b5de472e80` |
| `exGraph_rank` | R3, auxiliary | `sha256:589ded1940d3303bcdd1c9a173115dfe56ac7aa4fccea4cf79d5bebcff10c6b4` |
| `exGraph_card` | R3, auxiliary | `sha256:7628fc351d8e52c9e548aed3b9e2d8d3af6837c505b489899df4366914b4612a` |

**Environment.** Lean 4.36.0; Mathlib v4.36.0 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842; Lean
sources of commit 9e03f58.

**Automated checks.** `scripts/verify`, run on 2027-01-01 with these sources and the metadata of this
report: "errors: 0, warnings: 0, skipped: none", "all checks passed" (build, source scan, axiom
audit, kernel replay, metadata, citation).

**Axioms.** `propext`, `Classical.choice`, `Quot.sound` for every declaration above.

**Statement correspondence.**

- *Definitions, R1 to R4.* The statements use only definitions of Mathlib. `G ≃g G` is the type of
  automorphisms of G. `G.lapMatrix ℤ` is the integer matrix D − A. A walk `q : G.Walk u v` is
  Hamiltonian if every vertex occurs exactly once in its list of vertices. `M.rank` is the rank
  over F_2.
- *Counting.* Walks are directed from u to v, so for u ≠ v each undirected Hamiltonian path with
  ends u and v is counted once. `Nat.card` of an infinite type is 0, which is divisible by 4;
  `SquareZeroLaplacianParity.finite_hamiltonian_paths` excludes this case.
- *Order of τ.* `hτ` says τ² = 1. The identity satisfies `hτ` and is excluded by `hm`.
- *Hypothesis u ≠ v.* It is absent in R1 and R2. For u = v a Hamiltonian walk exists only if K = 1,
  which `hm` excludes, so the statements are true and add nothing.
- *Number of moved vertices.* It is even, so "6 or at least 10" is `6 ≤ …` together with `… ≠ 8`.
- *R5.* `lap2 G` is the Laplacian over F_2. `twist (lap2 G) u v v v` is this matrix with row v
  replaced by the unit vector at u (the exchange of the columns v and v does nothing). `blk N I`
  is N with the entries between I and its complement replaced by 0, so its determinant is the
  product of the minors of N on I and on the complement. If u ∈ I the second minor has a zero row
  v, so these sets do not count. If u ∉ I, expansion along row v gives the minor of L with rows
  V ∖ (I ∪ {v}) and columns V ∖ (I ∪ {u}), up to sign. This is the set X of `results.md`. `blk`,
  `twist` and `lap2` are definitions of this repository and
  do not occur in the statements of R1 to R4.
- *Non-vacuity.* `exGraph` is a graph on ten vertices that satisfies the hypotheses of R3
  (`exGraph_lapMatrix_sq`, `exAut_spec`: six moved vertices). Its Laplacian has rank at least 5
  over F_2 (`exGraph_rank`), so R1 with M = L does not apply. It has a Hamiltonian path between
  the two fixed vertices (`exGraph_card`), so the divisibility is not true for a trivial reason.
  No such example was prepared in Lean for R2 and R4.
- *Lean conventions.* No subtraction of natural numbers, division or partial function occurs in the
  statements; `%` is the remainder of natural numbers. The divisibility in `hL` is in ℤ.
- *Differences from the informal statements.* None found.

**Reviewer.** Gergely Várhelyi-Tóth, 2027-01-01. The correspondence above was prepared by an AI
system ([AI-2](ai-contributions.md#ai-2)) and was part of pull request 27 as a draft. The researcher
was told on 2027-01-01 that pull request 27 "still needs your review of its statements", and
answered: "Okay review done, still great work, finish it". No notes per item were given.

**Limitations.** The review concerns the formal statements. A line-by-line check of the written
proofs by a person is not recorded, and the three steps marked "Difference from the record" in
`proof.md` are not checked by Lean in the form written in the record. The open cases of
Conjecture F\* ([`conjectures.md`](conjectures.md)) are not covered. This is not an independent
review.

### Draft for the statement review: R6 and R7 — 2027-01-02

The Lean proofs are complete. **The review of the statement correspondence (`VERIFICATION.md`,
section 3) is the researcher's and is not recorded**, so R6 and R7 are not `FORMALLY_VERIFIED`. The
text below was prepared by an AI system ([AI-4](ai-contributions.md#ai-4)) for that review.

**Formal statements** (namespace `Research.Projects.SymmetricHamiltonianPathsMod4`). R6:

```lean
theorem four_dvd_of_card_mod_four_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (huv : u ≠ v) (hu : τ u = u) (hv : τ v = v)
    (hm : 6 ≤ (univ.filter fun x => τ x ≠ x).card)
    (hm8 : (univ.filter fun x => τ x ≠ x).card ≠ 8)
    (hK : Fintype.card V % 4 = 0) (hK12 : 12 ≤ Fintype.card V) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian}
```

R7:

```lean
theorem four_dvd_of_card_mod_four_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y) (τ : G ≃g G)
    (hτ : ∀ x, τ (τ x) = x) {u v : V} (hu : τ u = u) (hv : τ v = v)
    (hm : 4 ≤ (univ.filter fun x => τ x ≠ x).card) (hK : Fintype.card V % 4 = 3)
    (hK11 : 11 ≤ Fintype.card V) :
    4 ∣ Nat.card {q : G.Walk u v // q.IsHamiltonian}
```

`four_dvd_card_hamiltonian_paths_of_ne_eight` has the hypotheses of R6 with `hK` and `hK12` replaced by
`Fintype.card V ≠ 8`.

**Declarations** (fingerprints printed by `scripts/audit`; they are not recorded in `metadata.yaml`
before the review).

| Declaration | Result and role | Statement fingerprint |
|---|---|---|
| `four_dvd_of_card_mod_four_eq_zero` | R6, main | `sha256:750dc419547813c1dc48892452f4074144f1ad5895fc7ef99980469771567899` |
| `four_dvd_card_hamiltonian_paths_of_ne_eight` | R2, R3, R6, R7 together, auxiliary | `sha256:2bef48f495ef66b85d598e6236a8d3cc548133ba16e7b98aec9bdd06fd074a67` |
| `exGraph12_lapMatrix_sq` | R6, auxiliary | `sha256:6fdd39506d9cc4a1fe2d83400a4508466c70e52ee3ecda6bc8cc55a7fbba01d9` |
| `exAut12_spec` | R6, auxiliary | `sha256:4c7de6673a04756277ba3c02ec5ae731b0896dcecd11017bed23c9d1c235d9b5` |
| `exGraph12_rank` | R6, auxiliary | `sha256:4c9ee2dd444caded7f40fb5248829c2fdf7c629bc3e3746b65d241de7e7b4894` |
| `exGraph12_card` | R6, auxiliary | `sha256:ad6085a1beaac42cd293cd884357dfe972d4fd1922b235c52a7313abf840c07b` |
| `four_dvd_of_card_mod_four_eq_three` | R7, main | `sha256:04d42319dc018443f6cff6cf56bfd4d7cbe46612405f439b578b5112dc09d1bd` |
| `exGraph11_lapMatrix_sq` | R7, auxiliary | `sha256:6326c439cda7fed13fd3569fcb75b7335fde3a91f46443817bf51a60c17419a8` |
| `exAut11_spec` | R7, auxiliary | `sha256:e0e39afdd3582dcaafa46b1a5d8c2f1c59084bc15d1358eec2494c74350ce1e5` |
| `exGraph11_rank` | R7, auxiliary | `sha256:7c3031180df7bb2ab112e764f7c35504a6ee4727809d3b91c051702a9c1884b1` |
| `exGraph11_card` | R7, auxiliary | `sha256:23cfc8e40d2fefbb2ffd1460296015d265a8d0374ac3c4df400fdc0968737a51` |

**Environment.** Lean 4.36.0; Mathlib v4.36.0 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

**Automated checks.** `scripts/verify`, run on 2027-01-02 with these Lean sources and the metadata of
this change: "errors: 0, warnings: 0, skipped: none", "all checks passed" (build, source scan, axiom
audit, kernel replay, metadata, citation).

**Axioms.** `propext`, `Classical.choice`, `Quot.sound` for every declaration above.

**Correspondence (draft).**

- *Definitions, counting, order of τ, number of moved vertices, Lean conventions.* As in the report on
  R1 to R5. The three theorems use only definitions of Mathlib.
- *K.* `Fintype.card V` is K. `hK12` and `hK11` are the hypotheses K ≥ 12 and K ≥ 11 of `results.md`.
- *Hypothesis u ≠ v.* It is absent in R7. For u = v a Hamiltonian walk exists only if K = 1, which
  `hK11` excludes.
- *K ≠ 8 in the combined theorem.* Two fixed and at least six moved vertices need K ≥ 8, so the theorem
  covers every K for which its other hypotheses can hold, except 8.
- *Non-vacuity.* `exGraph12` satisfies the hypotheses of R6 (`exGraph12_lapMatrix_sq`, `exAut12_spec`: six
  moved vertices), and `exGraph11` those of R7 (`exGraph11_lapMatrix_sq`, `exAut11_spec`: four moved
  vertices). Their Laplacians have rank at least 6 and at least 5 over F_2 (`exGraph12_rank`,
  `exGraph11_rank`), so R1 with M = L does not apply. Both have a Hamiltonian path between the two fixed
  vertices (`exGraph12_card`, `exGraph11_card`), so the divisibility is not true for a trivial reason.
- *Differences from the informal statements.* None found.

**Limitations.** Exactly eight moved vertices with K = 2ρ, and K = 8, are not covered. The Lean proofs
follow `proof.md`, not the proofs in the attempt record of 2027-01-01.
