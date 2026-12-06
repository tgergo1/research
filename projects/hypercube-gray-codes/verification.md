# Verification record

Formal verification record for this project, following
[`VERIFICATION.md`](../../VERIFICATION.md). For each result whose formalization is
`VERIFIED`, add a report using
[`templates/verification-report.md`](../../templates/verification-report.md).

## Lean modules

| Purpose | Module | File |
|---|---|---|
| Verified results | `Research.Projects.HypercubeGrayCodes` | `Research/Projects/HypercubeGrayCodes.lean` |
| Exploratory work (may contain `sorry`) | `Exploratory.HypercubeGrayCodes` | `Exploratory/HypercubeGrayCodes.lean` |

## Reports

No result of this project is `VERIFIED`. The formalizations below are complete as Lean 4.36.0
proofs (compiling without warnings under `warningAsError = true`, passing `scripts/audit`,
`leanchecker`, and the full `scripts/verify`), but their statement correspondence awaits the
researcher's review, so their `formalization.state` is `IN_PROGRESS`.

### 1. Formalization of Theorem R1 (parts 1–4, complete; not yet reviewed) — 2026-12-05 / 2026-12-06

**Result.** Theorem R1 ([`results.md#r1`](results.md#r1)):
- Parts 1–3 (`n ≥ 2`): `|Stab(C)|` divides `2^(⌊log₂ n⌋ + 2)`, hence `2^n n! / 2^(⌊log₂ n⌋ + 2)`
  divides `a(n)`, and `8! ∣ a(7)`.
- Part 4 (`n ≥ 3`, sharper form): the rotation subgroup has order dividing `2^⌈log₂ n⌉`,
  `|Stab(C)|` divides `2^(⌈log₂ n⌉ + 1)`, and `2^n n! / 2^(⌈log₂ n⌉ + 1)` divides `a(n)` (for
  example `48 ∣ a(4)` and `16 · 8! ∣ a(8)`).
- Non-vacuity (`n ≥ 1`): `0 < a(n)` for every `n ≥ 1` (inductive reflected Gray-code doubling),
  plus `0 < a(7)` checked directly by kernel evaluation (`gray7`).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HypercubeGrayCodes.card_stabilizer_dvd` | main | `sha256:aaa83d1bd303889e685c61f7c17e52ddbabf86be188ff0450169a6ede3327f29` | `sha256:75c36c312af721f6259451d370c12865140c2fcefc21a399a304d2aff99a7dfe` |
| `Research.Projects.HypercubeGrayCodes.two_pow_mul_factorial_dvd` | main | `sha256:703ed86ca44524daad980bed91bc626d8c9f913293b60b416811464a4aad33a4` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.factorial_eight_dvd_a_seven` | main | `sha256:7fd5dffedf03ac971f60a9d6f018ea560ca3102b726eef386d564f69d8fc22e4` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.card_R_dvd_clog` | main | `sha256:2838b4c00c1a7679ba06c6efc379d1f4c7dcb5cff252adc06db310af1077a0a6` | `sha256:3637673bbe678eefd7910e2dd1ad9be9249ae3c32c3c89e51fa0bde74fe908c0` |
| `Research.Projects.HypercubeGrayCodes.card_stabilizer_dvd_sharp` | main | `sha256:7a3871603a25d421df91233874fecf30f0284e9940787a92005296bdb29e25b8` | `sha256:75c36c312af721f6259451d370c12865140c2fcefc21a399a304d2aff99a7dfe` |
| `Research.Projects.HypercubeGrayCodes.two_pow_mul_factorial_dvd_sharp` | main | `sha256:be8fd8537dd414a7d694a55156dbc8ce0276b6c0e021cb50325f80e1568ba8f1` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.forty_eight_dvd_a_four` | auxiliary | `sha256:bfaff638f2791ceeabc3d3ca8211011b038e15824f2da7ac5777144a7092b093` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.sixteen_mul_factorial_eight_dvd_a_eight` | auxiliary | `sha256:af27fd7201b69308fe4310b0a4c5c4be961a81044cf9b9fb307da2c8a917d082` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.sixteen_mul_factorial_nine_dvd_a_nine` | auxiliary | `sha256:1ff4c7053f345451d715316815f745a588d08db2c5ddcf14dd71bcefbbe6253e` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.thirty_two_mul_factorial_ten_dvd_a_ten` | auxiliary | `sha256:d812a157b599e3639a6ef8a18e198b5b6555a6545fc5af76eeb437065600f03d` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.a_seven_pos` | auxiliary | `sha256:de2a35aa85c38b76adb11126ac13fbe96113befe594c09b91fee0fec1732190d` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.a_pos` | auxiliary | `sha256:6fca3782db6e753309717dc604ce0932a5f7e9f06a664cf7406bc087606ebd80` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |

### 2. Conditional Formalizations of Corollaries R3, R5, R11, and R14 (not yet reviewed) — 2026-12-06

**Results.** Corollary R3 ([`results.md#r3`](results.md#r3), `4 · 8! ∣ a(7)` assuming R2 for
`n = 7`), Corollary R5 ([`results.md#r5`](results.md#r5), `8 · 8! ∣ a(7)` assuming R2 and R4 for
`n = 7`), Corollary R11 ([`results.md#r11`](results.md#r11), `32 · 8! ∣ a(8)` and
`32 · 9! ∣ a(9)` assuming R8 for `n = 8, 9`), and Corollary R14 ([`results.md#r14`](results.md#r14),
`64 · 10! ∣ a(10)` assuming R13 for `n = 10`).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HypercubeGrayCodes.orbitsWithStabCard` | definition | `sha256:0107da455338a69060810018b8ec4331a3ab5f40305cdbeb76ed5f9ddb15c3e0` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Research.Projects.HypercubeGrayCodes.a_seven_eq_orbit_sum` | auxiliary | `sha256:fda047f8ad61c2e8a6dcd8b808b7ce77e36d71d14490b282dc6d17cecb188ec7` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.four_mul_factorial_eight_dvd_a_seven` | main | `sha256:c026f94e382c4fbbf88f398266d89c3e7b2dac42b9e4124e7aa7f807729f822b` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.eight_mul_factorial_eight_dvd_a_seven` | main | `sha256:f92495a8e06a3c5fcf501e65037c712e7a88e31c31c530901677caacd1ef1767` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.a_eight_eq_orbit_sum` | auxiliary | `sha256:c228e9013bb78e46eea83c7eac7c7b4717cf8cc5c43fd1d3f3660ea59b407d93` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.thirty_two_mul_factorial_eight_dvd_a_eight` | main | `sha256:3f98cff48ca09a76fd3b98e9aee300c4c1720a1dd4773973dfd2586b269399a6` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.a_eight_div_sixteen_mul_factorial_eight_mod_four` | auxiliary | `sha256:dcaf7f40955c9a05ae02bfd1f3a66e30c7b1bddb17ac529fa6c6ef2f916d32b4` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.a_nine_eq_orbit_sum` | auxiliary | `sha256:14234ed56a2bf8e88a8b55380b23646ca75fa16e3e39b101c73338e8374242ad` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.thirty_two_mul_factorial_nine_dvd_a_nine` | main | `sha256:5e459af6ea9188f7e8597d13b56e91e079aede85202630109612cdfb48baad5b` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.a_nine_div_sixteen_mul_factorial_nine_mod_four` | auxiliary | `sha256:60a45b8ed9a56b32c5e478cdaa9aa2ba8afc88ae4671132f5342da06d8c9fc80` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.a_ten_eq_orbit_sum` | auxiliary | `sha256:7f949305318f6c859f0d899838876d736338a1fa6a1ddaea504725dc519dd866` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.sixty_four_mul_factorial_ten_dvd_a_ten_iff` | auxiliary | `sha256:fd43c6ff0d1a15316ff817aa69cf614e2200fb23225341ce08d4e908b4c6cf36` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.sixty_four_mul_factorial_ten_dvd_a_ten` | main | `sha256:c8b04f1f4dfd179b952875305c16ca6d5e0b62c89d5682df92ada4f6aede88b5` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.a_ten_div_thirty_two_mul_factorial_ten_mod_four` | auxiliary | `sha256:86996514e0fdaa54ea0ca2c85fc30680469d19e511c8a8507a77b5c7632c332f` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |

### 3. Partial Formalizations of Theorems R7 and R9 (not yet reviewed) — 2026-12-06

**Results.**
- Theorem R7 ([`results.md#r7`](results.md#r7)): part 1 (free vertex action of every non-identity
  element of `Stab_(B_n)(C)` for `n ≥ 3`, together with Lemma Q0 for involutions), part 2's
  even-translation zero-count law (`parityV t = 0` for every rotation in `R c hc` when `n ≥ 3`) and
  quotient non-loop property (`rotation_ne_succ`: consecutive cycle vertices never lie in the same
  rotation orbit), and part 4's wreath normalizer order law (`|N_G(⟨h⟩)| = 2^(r−1) |C_G(h)|` for
  elements of order `2^r` conjugate to their odd powers). The quotient-graph bijections, explicit
  wreath centralizer product, and Möbius recurrences are not yet formalized.
- Theorem R9 ([`results.md#r9`](results.md#r9)): part 1 (exact modulo-16 bifurcation of `a(7)/8!`
  and equivalence `|B_7| ∣ a(7) ↔ Even O_2(7)`, conditional on explicit premises from R2 and R4),
  part 2's constructive free-involution characterization (`affine_involution_free_iff`), active
  half-turn (`Even k`) / reflection (`k = 1`) classification
  (`involution_mem_stabilizer_negFixed_even_or_one`), and elimination of all odd `k ≥ 3` involution
  classes (`not_mem_stabilizer_of_odd_negFixed_ge_three`, including the antipodal map for odd
  `n ≥ 3` in `antipodal_not_mem_stabilizer_of_odd`), part 3's combinatorial core (Cut-and-Count
  component-cut parity cancellation modulo `2`), and part 4's bilinear `ZMod 2` Cut-and-Count
  factorization of single-cycle separator/matching gluing (`gluing_cut_bilinear_mod_two`).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HypercubeGrayCodes.no_fixed_vertex_of_involution_mem_stabilizer` | auxiliary | `sha256:35dc352343687ed9c09aba4d7ef810296643b42489804d5174a5da15fcfdefb7` | `sha256:75c36c312af721f6259451d370c12865140c2fcefc21a399a304d2aff99a7dfe` |
| `Research.Projects.HypercubeGrayCodes.stabilizer_acts_freely` | main | `sha256:d97cf97b1f1ce7de4d6fbcf2dbaa4c92077b496c81c22772f70a9918758b8375` | `sha256:75c36c312af721f6259451d370c12865140c2fcefc21a399a304d2aff99a7dfe` |
| `Research.Projects.HypercubeGrayCodes.parityV_eq_zero_of_mem_R` | main | `sha256:a1ed4070623aef5b5aace097285253c1cfa79be099dc2dd9e4c0998c8475ffb9` | `sha256:86eb3fa30067a59850a4cb37383d1e1204f9ebe05744fccbfaeb92b070f0c23b` |
| `Research.Projects.HypercubeGrayCodes.rotation_ne_succ` | main | `sha256:661963da561d6da31134544bd0a928b552ec529d715a5982c6a9c58f2a849d85` | `sha256:3637673bbe678eefd7910e2dd1ad9be9249ae3c32c3c89e51fa0bde74fe908c0` |
| `Research.Projects.HypercubeGrayCodes.refl_fixed_edges_card_eq_two` | auxiliary | `sha256:7a838d7f72e22079ed04c5f4cbc372a82f626cb9f8e34710cf43b966678bad5f` | `sha256:3637673bbe678eefd7910e2dd1ad9be9249ae3c32c3c89e51fa0bde74fe908c0` |
| `Research.Projects.HypercubeGrayCodes.card_normalizer_zpowers_eq` | main | `sha256:e198bb404aefeea2d4da8b339e6459fb705dd6c68b07484cfeb871e22666a9dc` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Research.Projects.HypercubeGrayCodes.a_seven_div_factorial_eight_mod_sixteen` | main | `sha256:5ead34c01284c7cafd194194aa013a094a12735e2e8362c1dc2e9b2a80e036af` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.card_B_seven_dvd_a_seven_iff` | main | `sha256:291cd3d5294914e6f4d53b7c80d5e3b986f47fe13929c7949ea86e24001a3de6` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.negFixedCoords` | definition | `sha256:ab040c79edbf97de649f2a9af2e297099f5e1e7d2f6b4d38f89aab344dbe62a2` | `sha256:b74960644c7be6e050e9562e3353c70d644fa6bf471072281bcfa591912fc63c` |
| `Research.Projects.HypercubeGrayCodes.affine_mul_self_eq_one_iff` | auxiliary | `sha256:1710c29be3d46c0628e513daffae6c1d912cb0f20e084cb552cf9f73c328ae67` | `sha256:1fc5eb9634b13a3084f258e280bfd56f86c96f908f0e13f1d52b10c00762cd68` |
| `Research.Projects.HypercubeGrayCodes.affine_involution_free_iff` | main | `sha256:8d0bf62376dd14fd28ae727510aa9fa87e2b507ad5de515beabd11b415a157d7` | `sha256:ade80a7f8545433cdf3d9814ff5cda8ccf61e36c30d283607cd67d0cc8477b54` |
| `Research.Projects.HypercubeGrayCodes.parityV_eq_card_negFixedCoords` | auxiliary | `sha256:e8f7043c74fbaa28fe411f5c0406df4722929d8cb31c3a7b884f8a06ec9d5cb5` | `sha256:0a997aeb36ccbcaaa1f3f4ee7a78f6ac451b2fc97fcf35babef928aedb4a9861` |
| `Research.Projects.HypercubeGrayCodes.even_negFixedCoords_of_mem_R` | auxiliary | `sha256:1f2ab2aebe7e09d3b3df2fa29f6d9d499e656108b47cd36881f1b27c07c35127` | `sha256:ba5990fbcdc3dc0a39d747d91c8683485cec98f8b051b61ee00a2fae0145f24a` |
| `Research.Projects.HypercubeGrayCodes.card_negFixedCoords_eq_one_of_not_mem_R` | auxiliary | `sha256:8dc1bd0c2062118d959ec0f29259fc12fb4af43e99b7d6af6c023d3ced55926f` | `sha256:ba5990fbcdc3dc0a39d747d91c8683485cec98f8b051b61ee00a2fae0145f24a` |
| `Research.Projects.HypercubeGrayCodes.involution_mem_stabilizer_negFixed_even_or_one` | main | `sha256:87e8b8c4d524355dd2c5986c53cea3962510a1627af0baeca26a5f7f0d338737` | `sha256:b89507975d09ace628cedc5b7fb3ff16050a330992f197c85f659c62e7ba7911` |
| `Research.Projects.HypercubeGrayCodes.not_mem_stabilizer_of_odd_negFixed_ge_three` | main | `sha256:f9e9c37c74e91c63d3af02cb243775112c68fd418e0c6960b27d3688cad13f86` | `sha256:b89507975d09ace628cedc5b7fb3ff16050a330992f197c85f659c62e7ba7911` |
| `Research.Projects.HypercubeGrayCodes.antipodal_not_mem_stabilizer_of_odd` | auxiliary | `sha256:cc65bdfff56491e348dabfe2e0e539a6f5a01befbc693f775fea220d5ae13e45` | `sha256:75c36c312af721f6259451d370c12865140c2fcefc21a399a304d2aff99a7dfe` |
| `Research.Projects.HypercubeGrayCodes.consistent_cuts_card_mod_two` | main | `sha256:28729aa61b295be6e12bf3b0e984881174c5e8a50804698bee8f527c003234ee` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Research.Projects.HypercubeGrayCodes.respectsCut` | definition | `sha256:a28d7a9d30c463a405a8f2c3f1c3091f94ff90c5b2179de202f0590c7c325d1a` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Research.Projects.HypercubeGrayCodes.gluing_cut_bilinear_mod_two` | main | `sha256:9f91071a3d41ea09f7d7f2a67e29bfe8612b3b08c2b636326111718ebeff7764` | `sha256:37013283ca254f430f0d3918829db71e5563b769ec8e7e771b22082a9b9c46ac` |

### 4. Formalization of Theorem R12 (parts 1–4, not yet reviewed) — 2026-12-06

**Result.** Theorem R12 ([`results.md#r12`](results.md#r12)):
- Parts 1–2: exact directed/undirected/non-cycle Hamiltonian path identities (`OEIS A091299`,
  `A284673`, `A006070`), prefix divisibility `n(n − 1) ∣ h_{0 → *}(Q_n)` and `2^n n(n − 1) ∣ A091299(n)`
  for `n ≥ 2`, and constructive zero-facet bijection between `reflZero`-fixed Hamiltonian cycles of
  `Q_(n+1)` and undirected Hamiltonian paths of `Q_n` (`n ≥ 2`).
- Parts 3–4: group-theoretic dihedral reflection dichotomy (`same_negFixedCoord_imp_posFixed_of_mul`,
  `disjoint_orbit_of_ne_fixed_dihedral`), normalizer orbit-cardinality invariance
  (`orbit_card_eq_of_conj_dihedral`), and universal non-self-duality of maximal dihedral reflection
  pairs in non-power-of-`2` dimensions `2^(r−1) < n < 2^r` (`non_self_dual_maximal_dihedral`).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HypercubeGrayCodes.IsDirHamPath` | definition | `sha256:0dcbe91d933c675c8fa9869ab53c66e6d0d2a68ee614388091c4975ffe001443` | `sha256:b74960644c7be6e050e9562e3353c70d644fa6bf471072281bcfa591912fc63c` |
| `Research.Projects.HypercubeGrayCodes.dirPaths` | definition | `sha256:edc3ae858b494fb22f1ecc619f8e5aab966d25ab8d126cf950ea97cf5ce8c1a2` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Research.Projects.HypercubeGrayCodes.dirPathsFromZero` | definition | `sha256:edc3ae858b494fb22f1ecc619f8e5aab966d25ab8d126cf950ea97cf5ce8c1a2` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Research.Projects.HypercubeGrayCodes.nonCycleDirPaths` | definition | `sha256:edc3ae858b494fb22f1ecc619f8e5aab966d25ab8d126cf950ea97cf5ce8c1a2` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Research.Projects.HypercubeGrayCodes.undirPaths` | definition | `sha256:edc3ae858b494fb22f1ecc619f8e5aab966d25ab8d126cf950ea97cf5ce8c1a2` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Research.Projects.HypercubeGrayCodes.parityV_end_eq_one_of_start_zero` | auxiliary | `sha256:1cd9d2792f408df161afdc990c90d48b7d676b1f6da0eecea9bbabfe537b0f04` | `sha256:1e3be1c5323ea5f32d97635945a106a8f1d51ac897215ebe7042ad7e38426c1e` |
| `Research.Projects.HypercubeGrayCodes.dirPaths_eq_two_pow_mul_from_zero` | main | `sha256:c874d6423705a2fb3bd13a9b86fa6346bbbcec49e6696d704726b5a8fef5120b` | `sha256:0109cad53c4d04e20e1f0fa6c48e71d7579d2f2e9e1815ee86faa41a1df37996` |
| `Research.Projects.HypercubeGrayCodes.dirPaths_eq_two_mul_undirPaths` | main | `sha256:2aa29daf366f99d1b75c090a4634391d5f4ecfe69f946e7adb5ad4234da785ea` | `sha256:7c17c9138a9f7ebde48137a5970754c01f6045daabcc66c165a1d2bbc0681686` |
| `Research.Projects.HypercubeGrayCodes.dirPaths_eq_nonCycleDirPaths_add` | main | `sha256:a19fd0092ebe7b6132e61f3b66bb6e219c9a368bb9154db2df8a42eefe00adbb` | `sha256:9d962efd44d084047c03700d99142de1b4a869f2f6acd148b3235afd0d3310fb` |
| `Research.Projects.HypercubeGrayCodes.mul_pred_dvd_dirPathsFromZero` | auxiliary | `sha256:9a3539f3ea680924e403b3c683ae0ad9f88d287ed90a81024caa73de9419e470` | `sha256:5751baa4349ff5a3ad725970e1468612a544e737360bb0b68076a0a904260342` |
| `Research.Projects.HypercubeGrayCodes.two_pow_mul_pred_dvd_dirPaths` | main | `sha256:94549ddef0ede75d4faf0ef90803aa0267c0d0aaedc8ab88e9188d296a3a1164` | `sha256:518d3088ea57b5a26dd49d2473e2f5362ba9f9b6768386dc9cd93d1939ae426b` |
| `Research.Projects.HypercubeGrayCodes.reflZero` | definition | `sha256:0f59930a3011287f3fb03ba6bb6611f318d0349c161307a2129beb1353d98d77` | `sha256:b74960644c7be6e050e9562e3353c70d644fa6bf471072281bcfa591912fc63c` |
| `Research.Projects.HypercubeGrayCodes.card_fixed_reflZero_eq_undirPaths` | main | `sha256:9497451a87ced1ef1e3f214c9549cb8dec0820a46502ba07483c73070c2ddec3` | `sha256:01f6eb52eee66d257159af303c2f55977dc22553302c628e0a07a30afd94150c` |
| `Research.Projects.HypercubeGrayCodes.two_mul_card_fixed_reflZero_eq_dirPaths` | auxiliary | `sha256:b656757b251360dd44bc3d92459f44014d203ba6bddbf2d1d805ac89639934c6` | `sha256:7182db2aad0c805fb1dc2b47d49aa9d24651760dd1ec9e234c2241add959f700` |
| `Research.Projects.HypercubeGrayCodes.same_negFixedCoord_imp_posFixed_of_mul` | auxiliary | `sha256:29a56880d8623909f8ac6f7663a3408d0766d59de0dda2f2bef9e3a507717593` | `sha256:0f324f432bcda87aa703798b2479729d0f076a37f520db5c250497fe0f1c35cd` |
| `Research.Projects.HypercubeGrayCodes.disjoint_orbit_of_ne_fixed_dihedral` | main | `sha256:51ff0034dac866361b95b6cbecc911b62754f1b3288a9eec17e367bb9835412f` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Research.Projects.HypercubeGrayCodes.orbit_card_eq_of_conj_dihedral` | auxiliary | `sha256:ce11e0bed0a2dde51413b000f185a3dd691efe44f007d6e78c70bcf7398025b5` | `sha256:82bc6bec2477c3838fbc9dded9fd05fccb8134f29c47c054e8a181377a4e3044` |
| `Research.Projects.HypercubeGrayCodes.non_self_dual_maximal_dihedral` | main | `sha256:6b2ba7b01f039e24cc54f16b98e6202cb3e03247d8fe63a8a0106df67729c752` | `sha256:82bc6bec2477c3838fbc9dded9fd05fccb8134f29c47c054e8a181377a4e3044` |

The fingerprints above were printed by `scripts/audit --no-build --module Research.Projects.HypercubeGrayCodes`
on 2026-12-06; they are to be recorded in `metadata.yaml` together with the researcher's review,
not before.

**Environment.** Lean 4.36.0 (`611c117bfaf7`), Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), macOS arm64 (Apple M5 Pro).

**Checks run locally (2026-12-06).**

- `lake build Research`: success across all `Research` modules (`warningAsError = true`).
- `scripts/audit --no-build --module Research.Projects.HypercubeGrayCodes`: `Findings: none`; every
  declaration depends only on `propext`, `Classical.choice`, `Quot.sound` (or a subset).
- `lake env leanchecker Research.Projects.HypercubeGrayCodes`: exit status 0.
- `scripts/verify`: full verification gate passed locally with 0 errors.

**Statement correspondence (draft prepared by AI systems for the researcher's review).**

- *Vertices and graph.* `V n = Fin n → ZMod 2`; `cube n` joins `x` and `y` when
  `hammingDist x y = 1`. This is `Q_n`.
- *Hamiltonian cycles.* `IsHamSeq n c` for `c : ZMod (2^n) ≃ V n` says `c i` and `c (i + 1)` are
  adjacent for every `i` modulo `2^n`. `edgesOf c` is its set of unordered edges (`Sym2`),
  `hamCycles n` is the `Finset` of all such edge sets, and `a n = (hamCycles n).card` (OEIS
  A066037 for `n ≥ 2`).
- *The group.* `B n` is the subgroup of `Equiv.Perm (V n)` consisting of maps
  `affine t π : x ↦ t + x ∘ π⁻¹`, with `card_B : Nat.card (B n) = 2^n * n!`. That `B n` is the
  entire abstract automorphism group `Aut(Q_n)` is classical and not formalized; the divisibility
  theorems require only this action of order `2^n n!`, whereas reading the stabilizer theorems as
  bounds on `Stab_(Aut(Q_n))(C)` uses `Aut(Q_n) = B_n`.
- *Theorem R1, parts 1–3:* `card_stabilizer_dvd`, `two_pow_mul_factorial_dvd`, and
  `factorial_eight_dvd_a_seven` use `Nat.log 2 n = ⌊log₂ n⌋` and state the divisibility without
  truncated `ℕ`-subtraction or division.
- *Theorem R1, part 4:* `Nat.clog 2 n` in Mathlib satisfies `Nat.clog 2 n ≤ m ↔ n ≤ 2^m`, so for
  `n ≥ 1` it equals `⌈log₂ n⌉`. `card_R_dvd_clog` proves `|R(c, hc)| ∣ 2^(Nat.clog 2 n)` for
  `3 ≤ n`; `card_stabilizer_dvd_sharp` proves `|Stab(C)| ∣ 2^(Nat.clog 2 n + 1)`; and
  `two_pow_mul_factorial_dvd_sharp` proves `2^n * n! ∣ a n * 2^(Nat.clog 2 n + 1)` (again avoiding
  `ℕ`-subtraction in the exponent; since `Nat.clog 2 n + 1 ≤ n` for `n ≥ 3` by
  `clog_two_add_one_le`, `2^(Nat.clog 2 n + 1)` divides `2^n`, so this is equivalent to
  `2^(n − ⌈log₂ n⌉ − 1) n! ∣ a(n)`). `forty_eight_dvd_a_four`,
  `sixteen_mul_factorial_eight_dvd_a_eight`, `sixteen_mul_factorial_nine_dvd_a_nine`, and
  `thirty_two_mul_factorial_ten_dvd_a_ten` instantiate `n = 4`, `n = 8`, `n = 9`, and `n = 10`.
- *Non-vacuity:* `a_pos` proves `0 < a n` for every `1 ≤ n` by inductive reflected Gray-code
  doubling (`doubleHamSeq`), removing the previous `n = 7`-only restriction; `a_seven_pos` is
  retained unchanged.
- *Corollaries R3, R5, R11, R14 and Theorem R9(1):* `orbitsWithStabCard n s` counts elements `ω` of
  `MulAction.orbitRel.Quotient (B n) (HamCycle n)` with `Nat.card (stabilizer (B n) ω.out) = s`
  (note: stabilizers along one orbit are conjugate and have identical cardinality, so this does not
  depend on the choice of `ω.out`). `a_seven_eq_orbit_sum`, `a_eight_eq_orbit_sum`,
  `a_nine_eq_orbit_sum`, and `a_ten_eq_orbit_sum` prove unconditionally from `R1` and the
  orbit-stabilizer theorem that
  `a 7 = 8! * (O_16 + 2 O_8 + 4 O_4 + 8 O_2 + 16 O_1)`,
  `a 8 = (16 * 8!) * (O_16 + 2 O_8 + 4 O_4 + 8 O_2 + 16 O_1)`,
  `a 9 = (16 * 9!) * (O_32 + 2 O_16 + 4 O_8 + 8 O_4 + 16 O_2 + 32 O_1)`, and
  `a 10 = (32 * 10!) * (O_32 + 2 O_16 + 4 O_8 + 8 O_4 + 16 O_2 + 32 O_1)`. The computational counts of
  `R2` (`O_16(7) = 1326`, `O_8(7) = 4166525`), `R4` (`O_4(7) = 5524199587634`), `R8`
  (`O_16(8) = 22122320`, `O_32(9) = 36777920`), and `R13` (`O_32(10) = 186477274069155456`) appear as
  explicit hypotheses (not axioms!) in `four_mul_factorial_eight_dvd_a_seven` (`R3`),
  `eight_mul_factorial_eight_dvd_a_seven` (`R5`), `a_seven_div_factorial_eight_mod_sixteen` and
  `card_B_seven_dvd_a_seven_iff` (`R9` part 1), `thirty_two_mul_factorial_eight_dvd_a_eight` and
  `a_eight_div_sixteen_mul_factorial_eight_mod_four` (`R11` part 1),
  `thirty_two_mul_factorial_nine_dvd_a_nine` and `a_nine_div_sixteen_mul_factorial_nine_mod_four`
  (`R11` part 2), and `sixty_four_mul_factorial_ten_dvd_a_ten` and
  `a_ten_div_thirty_two_mul_factorial_ten_mod_four` (`R14`, alongside the unconditional parity
  equivalence `sixty_four_mul_factorial_ten_dvd_a_ten_iff`); in every exact quotient the
  denominator is first proved to divide the numerator.
- *Theorem R7(1), (2), (4) and R9(2), (3), (4):*
  - `stabilizer_acts_freely` proves `g.1.1 x ≠ x` for all `3 ≤ n`, `C : HamCycle n`,
    `g ∈ stabilizer (B n) C` with `g ≠ 1`, and `x : V n` (implying free vertex action of every
    subgroup `H ≤ Stab(C)`).
  - `parityV_eq_zero_of_mem_R` proves `parityV t = ∑ i, t i = 0` in `ZMod 2` whenever `r ∈ R c hc`
    has `r.1.1 = affine t π` and `3 ≤ n`, and `rotation_ne_succ` deduces `r (c i) ≠ c (i + 1)` (no
    cycle edge connects two vertices in the same rotation orbit).
  - `refl_fixed_edges_card_eq_two` proves that for `3 ≤ n`, every reflection `g ∉ R c hc` in
    `stabilizer (B n) (cyc c hc)` fixes exactly `2` unordered edges of `edgesOf c`.
  - `card_normalizer_zpowers_eq` proves in any `[Group G] [Finite G]` that if `orderOf h = 2 ^ r`
    (`1 ≤ r`, so `r - 1` is exact subtraction) and `h` is conjugate in `G` to `h ^ a` for every odd
    `a < 2 ^ r`, then `Nat.card (Subgroup.normalizer (Subgroup.zpowers h : Set G)) = 2 ^ (r - 1) *
    Nat.card (Subgroup.centralizer {h})`.
  - `negFixedCoords t π` is the `Finset` of coordinates `i : Fin n` with `π i = i ∧ t i = 1` (the
    `(1−)` signed cycles of an involution `affine t π`). `affine_involution_free_iff` proves that an
    involution `affine t π` acts freely on `V n` iff `(negFixedCoords t π).Nonempty`.
    `involution_mem_stabilizer_negFixed_even_or_one` proves that for `3 ≤ n`, any non-identity
    involution in `stabilizer (B n) C` has `1 ≤ #(negFixedCoords t π)` and either `Even k` (half-turn
    `∈ R`) or `k = 1` (reflection `∉ R`); `not_mem_stabilizer_of_odd_negFixed_ge_three` eliminates
    all odd-`k ≥ 3` involutions (specialized to the antipodal map for odd `n ≥ 3` in
    `antipodal_not_mem_stabilizer_of_odd`).
  - `consistent_cuts_card_mod_two` proves that for any finite component set `K` and root component
    `r₀ ∈ K`, `#(K.powerset.filter (r₀ ∉ ·))` cast to `ZMod 2` is `if #K = 1 then 1 else 0`, and
    `gluing_cut_bilinear_mod_two` proves that for any finite boundary `[Fintype α]`, root `r₀ : α`,
    and boundary permutations `m₁ m₂ : Equiv.Perm α`, the `ZMod 2` inner product over cuts
    `U ⊆ α \ {r₀}` of `1_[respectsCut m₁ U]` and `1_[respectsCut m₂ U]` equals `1` if `⟨m₁, m₂⟩` acts
    transitively on `α` (single alternating cycle) and `0` otherwise.
- *Theorem R12(1)–(4):*
  - `IsDirHamPath n p` (`p : Fin (2 ^ n) ≃ V n`) states `(cube n).Adj (p k) (p (k + 1))` for all
    `k + 1 < 2 ^ n` (so for `n ≥ 1`, `dirPaths n` is `OEIS A091299(n)`, `dirPathsFromZero n` is
    `h_{0 → *}(Q_n)`, `nonCycleDirPaths n` is `OEIS A006070(n)` using `lastFinTwoPow n = ⟨2 ^ n - 1, _⟩`,
    and `undirPaths n` counts undirected path edge sets `(dirHamPaths n).image pathEdgesOf`, which is
    `OEIS A284673(n)` for `n ≥ 1`; note that for `n ≥ 2` `2^n - 1 ≥ 3`, so `ℕ`-subtraction in
    `Fin (2 ^ n - 1)` and `n - 1` in `mul_pred_dvd_dirPathsFromZero` is exact).
  - `reflZero n = affine (Pi.single 0 1) 1` flips coordinate `0` of `V (n + 1)` (a representative of
    conjugacy class `(1+)^n(1−)` in `B (n + 1)`), and `card_fixed_reflZero_eq_undirPaths` proves via
    `zeroFacetEdges` and `doubleHamSeq` that `#((hamCycles (n + 1)).filter (image (Sym2.map (reflZero n)) = id)) = undirPaths n`
    for all `2 ≤ n`.
  - `same_negFixedCoord_imp_posFixed_of_mul` and `disjoint_orbit_of_ne_fixed_dihedral` formalize the
    coordinate dichotomy of R12(3), `orbit_card_eq_of_conj_dihedral` proves that any normalizer
    element `g ∈ normalizer_{B n}(⟨h⟩)` conjugating `s` to `hs` equates the `⟨π_h⟩`-orbit sizes of
    their unique `(1−)` coordinates `i₀, i₁`, and `non_self_dual_maximal_dihedral` proves that for
    `1 ≤ r` and `2 ^ (r - 1) < n < 2 ^ r` (`r - 1` exact), if either `i₀` or `i₁` lies in an orbit of
    size `2 ^ (r - 1)` (proved in `proof.md#proof-of-r12` to hold for every maximal active dihedral
    subgroup `⟨h, s⟩ ≅ D_(2^r)`), then no `g ∈ normalizer_{B n}(⟨h⟩)` conjugates `s` to `hs`.

**Reviewer.** Not yet reviewed.

**Limitations.** Computations R2, R4, R6, R8, R10, R13 are not formally verified in Lean; R3, R5, R9(1),
R11, and R14 formalize the deduction *from* explicit computational premises. R7's quotient-graph bijections,
explicit wreath centralizer product, and Möbius recurrences, R9's half-turn coordinate-projection sum
and BCKN `2^(s−1)` matching-cut row-space compression, and R12(3)'s half-quotient dual walk bijection
and telescoping existence of the size-`2^(r−1)` `(1−)` coordinate (an explicit premise `horb_max` in
`non_self_dual_maximal_dihedral`) are not yet formalized.
