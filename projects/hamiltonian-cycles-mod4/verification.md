# Verification record

Formal verification record for this project, following
[`VERIFICATION.md`](../../VERIFICATION.md). For each result whose formalization is
`VERIFIED`, add a report using
[`templates/verification-report.md`](../../templates/verification-report.md).

**State on 2026-12-03, after the statement review and the check of the written proofs of that
day.** The results R1 to R6, R11 and R15 are recorded as `VERIFIED` (status
`FORMALLY_VERIFIED`): `scripts/verify` passes and the researcher's review of the statement
correspondence is recorded for each of their declarations in `metadata.yaml`, now with
definitions fingerprints. The review was made on the written correspondence at the end of this
file, which was prepared by the AI system that wrote the Lean code and which the researcher
read and accepted; see "Statement review of 2026-12-03" for what exactly was reviewed and in
which form. The results R7, R8, R9, R10, R12, R13, R14 and R16 are not formally verified; the
reasons are given in the same section. After the researcher reported that they had checked
the written proofs in `proof.md`, R7, R9, R10, R12, R13, R14 and R16 have the status
`FORMALIZATION_IN_PROGRESS`, as R8 already had (see "Check of the written proofs, 2026-12-03").

This file contains (1) the list of modules, (2) the declarations and their statement
fingerprints, (3) the output of the automated gate, (4) the record of the statement review,
the definitions fingerprints and the check of the written proofs, (5) one verification report for each verified result, and (6) the statement correspondence
on which the review rests.

## Lean modules

| Purpose | Module | File |
|---|---|---|
| Verified library, root of the project | `Research.Projects.HamiltonianCyclesMod4` | `Research/Projects/HamiltonianCyclesMod4.lean` |
| R4 and R1 with cycles as bijections `Fin n ≃ V` (self-contained) | `….PathParity` | `Research/Projects/HamiltonianCyclesMod4/PathParity.lean` |
| Hamiltonian paths, cycles and two-path covers as lists on a vertex subset; the lollipop lemma | `….ListHam` | `…/ListHam.lean` |
| R4, R15 and R1 (part 1) on a vertex subset | `….CubicBip` | `…/CubicBip.lean` |
| R10 (reduction), R3, R15, R16 | `….Reduction` | `…/Reduction.lean` |
| Edge colourings as triples of matching functions, Kempe swaps, `sign_triple` (for R8, R11) | `….Kempe` | `…/Kempe.lean` |
| From colourings to Hamiltonian paths and two-path covers; `lemma9` (R11) | `….Bridge` | `…/Bridge.lean` |
| R2 (`mod4_aux`, `ham_mod4`), containing the arguments of R12 and R13 | `….Mod4` | `…/Mod4.lean` |
| R5, R7, R11 (`lemma9_pi`), part of R14 | `….Consequences` | `…/Consequences.lean` |
| R11, second statement (`lemma9_R1`, `lemma9_R2`); R14 part 5 | `….Lemma9b` | `…/Lemma9b.lean` |
| R6 and R14 part 2 | `….Cuts` | `…/Cuts.lean` |
| R9 part 1 | `….Prop6` | `…/Prop6.lean` |
| R9 part 2 and R14 part 4 | `….Prop6b` | `…/Prop6b.lean` |
| Exploratory work (may contain `sorry`) | `Exploratory.HamiltonianCyclesMod4` | `Exploratory/HamiltonianCyclesMod4.lean` (empty) |

The modules import one another in the order ListHam, CubicBip, Reduction, Kempe, Bridge, Mod4,
Consequences, Lemma9b, Cuts, Prop6, Prop6b; PathParity is independent of the others. All of
them import Mathlib as a whole (`public import Mathlib`); the imports were not minimized.

## Numbering

The Lean development was first written against the numbering of the research note
`papers/three-path-parity.md` of the repository `tgergo1/hamiltonian-cycle-in-polynomial-time`;
some declaration names still carry it (`lemma9`, `prop6_even`).

| This project | Research note | | This project | Research note |
|---|---|---|---|---|
| R1 | Theorem 2 | | R9 | Proposition 6 |
| R2 | Theorem 7 | | R10 | Lemma 8 |
| R3 | Theorem 14 | | R11 | Lemma 9 |
| R4 | Lemma 1 | | R12 | Lemma 10 |
| R5 | Corollary 3 | | R13 | Lemma 11 |
| R6 | Corollary 4 | | R14 | Corollary 12 |
| R7 | Corollary 5 | | R15 | Lemma 13 |
| R8 | sign rule (section 6, unnumbered) | | R16 | Corollary 15 |

## Declarations and statement fingerprints

Names are relative to `Research.Projects.HamiltonianCyclesMod4`. The fingerprints were
computed by `scripts/audit` on 2026-12-03 with the environment given in the next section; they
are the values recorded in `metadata.yaml`. Every declaration listed depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound` (same run).

| Result | Declaration | Role | Statement fingerprint |
|---|---|---|---|
| R1 | `PathParity.three_path_parity` | main | `sha256:7d45fa4f9c26e176dc515fa481af0dc181660f05196fae2aacaa108095b156b2` |
| R1 | `edges_parity` | main | `sha256:1a3331e10e5ae9b2e0a3bce9bf73803df77f17477096a67f883faf7b883dbc89` |
| R1 | `PathParity.del_parity` | auxiliary | `sha256:82564f7bb52e167fe5efdc6cfbd424900fd44f6ea9fc22918531d22846fd9371` |
| R1 | `del_parity` | auxiliary | `sha256:2850ecf2b106f37924736f2d0532e991b25b8a589bba75e2a82a2bf24a367cf3` |
| R1 | `PathParity.prefix_lemma` | auxiliary | `sha256:8f6a32ece41e941bc11ed90bf04732c50c3e767692e77da3af7f732885744723` |
| R1 | `prefix_lemma` | auxiliary | `sha256:a02df865a3de0071f61e0772af0b4c7a7b85299e1aa13f4cb2d4e088a9a06bfa` |
| R2 | `ham_mod4` | main | `sha256:29de28b79afdfa9d508ed026e3e4de27320bdbfdf0f7f05b78028a925d18c196` |
| R2 | `ham_mod4_dvd` | auxiliary | `sha256:d2c0eafe16b9db5c3d166d41fe65032eadc1566e4bcd8b85b50fd21fca6a0c22` |
| R2 | `ham_mod4_two` | auxiliary | `sha256:7cf4eac5490ca42d1f109c23d27fd402aef5fd8acd7b7f0d57d9d6060646ef91` |
| R2 | `mod4_aux` | auxiliary | `sha256:eca6596a96caf1bf2cd41478b8987281ed326940952d06592bc8585e31b3ab6e` |
| R3 | `pairs_parity` | main | `sha256:27d7b3653267c6366a550ee024714a3fe3461e40c7481fa38f53f15dd7604821` |
| R3 | `pairs_parity_aux` | auxiliary | `sha256:ed0f914da91b3d990ea3c89ac8d45eebf6a4963c03213bb5d0850d08b179324e` |
| R4 | `PathParity.prefix_lemma` | main | `sha256:8f6a32ece41e941bc11ed90bf04732c50c3e767692e77da3af7f732885744723` |
| R4 | `prefix_lemma` | main | `sha256:a02df865a3de0071f61e0772af0b4c7a7b85299e1aa13f4cb2d4e088a9a06bfa` |
| R5 | `odd_three_path` | main | `sha256:31cc5bab2a60533954c89d71334bd50a532c680f05ed07a59936e9880c6b8d86` |
| R5 | `odd_del` | main | `sha256:056648eb1e431271d6382733b0bc04af68bf20defdda8aeb5b0c989e58319114` |
| R5 | `odd_six` | main | `sha256:c7b5c22fbe2023d0d58f3ab4ae1fabcc6df542a4499b4d5fea9a8c337818cc88` |
| R5 | `odd_edge` | main | `sha256:1473b3273539304f6868582ef12d859581272691bec9698fe3ffd71f86d1df76` |
| R5 | `odd_two_path` | main | `sha256:625f1e5cd68464371cee6347f318ed804dfc5e95a7a881d1147f44315001cfa6` |
| R6 | `cut2_even` | main | `sha256:8ca23253c1fe073bfda1b387efed2498882e3e7ed683cb9fa475fe19d1a7519e` |
| R6 | `cut3_even` | main | `sha256:cb88404f2ac790cf7cfc5488944d03b432981d80d20901f658f7970f6a58332f` |
| R6 | `cut_two` | auxiliary | `sha256:ed30e697bc6369952f39cd54feda637bdaa357d4bc49b266b953024b95a01c7a` |
| R6 | `cut_three` | auxiliary | `sha256:07d279ff4dbf740fc53e329d46fe32921332b9f29183cde6d253aff74870f662` |
| R7 | `even_twelve` | main | `sha256:1f6a14c9490f47ff272ae2bee4ca2dff8036f9925d70e537460b01651772a3cf` |
| R7 | `even_two_path` | main | `sha256:1743babc50b2b6fc69fda35b574eae11a4110480ec152909e74ef31d7b7153ac` |
| R8 | `sign_triple` | auxiliary | `sha256:112c03fad8f87fc403e48329cd9b066c5f7e6845d12f8aa26b82dab1487bdf73` |
| R9 | `prop6_even` | main | `sha256:bc9711594e64bc81847ec734538d241b2d2a8e782d75350f897e1f74fe6562d4` |
| R9 | `prop6_odd` | main | `sha256:c28af6132885a39eed0971835edb7283d74a6d261d9c46f38d79adc07517bcd2` |
| R9 | `prop6_Q` | main | `sha256:e7519fe36d8853d4e8694f3ee57dcea9536cfb6056275b703b447c5be9ec05fe` |
| R10 | `reduction` | main | `sha256:1185cb2351186e1ba7e372556605e43668e5adc414eb7013dd20e2f2a708a4a6` |
| R10 | `Mred_simple` | auxiliary | `sha256:bfe02f12e150d0864e1fa905f06bc9f4d0d5692f367267dd9b506f70457cf065` |
| R11 | `lemma9_pi` | main | `sha256:d28fe119b5c19cbbd606b0513ff73eb85d14b68870191118a1f85b8cbe6e5bb2` |
| R11 | `lemma9_R1` | main | `sha256:486fb948886f60822fd7c2e40ac7a04c271361200bd08ddd238dab23bc1c8cb5` |
| R11 | `lemma9_R2` | main | `sha256:649a56131e8b6261841e1ee1aa6753678785b4199e3facd74e5b767d94ac5e35` |
| R11 | `lemma9` | auxiliary | `sha256:19c95b9feddd5a2953348d4528b1b7a660d44fa789890130dabe3d95c38c5d07` |
| R11 | `lemma9b` | auxiliary | `sha256:87c4219bf5bf8726321a411fe20b4b4a9eb0193dfee5db155ac68929c6a10410` |
| R12 | `Mred_deg` | auxiliary | `sha256:3e5bcaf7cfa514bb129253cc2df39256de342144828c0b368de4e7c1ff63325d` |
| R12 | `hc_eq_zero_of_not_conn` | auxiliary | `sha256:3c726f9d6f34cc78444bbc98f84808baa1c8c32da4033caa5e77cb11390c01cb` |
| R13 | `exists_far_edge` | auxiliary | `sha256:b24a121cd51bedec3a076d1e35c3cda1554299c73b820a5601d2d786371eed51` |
| R14 | `odd_of_mod4_two` | main | `sha256:24b7519df95ccdf2785acce5237b76b32daec7c283320c543908630f6eda5c21` |
| R14 | `cut2_four_dvd` | main | `sha256:105d3bc4d5ff6a7ebd283d614e98448adac3772cc1d8b9a91a62be53909b591f` |
| R14 | `cut3_four_dvd` | main | `sha256:262f3f116ddc10af3689616b2aaf0d206fc2165c4c91755db30837a38c9b94ac` |
| R14 | `odd_eight` | main | `sha256:4f90587dd7a8cdfd8dc6348735f4ec4feb52933abb03c8f55f4de2e93d92b9db` |
| R14 | `Q_parity` | main | `sha256:9f9a8458f9ad1d920540b92319b04f75904ed18a495344b7e17168b984eb2aba` |
| R14 | `Q_even` | main | `sha256:61e907edf1cbad138288825245a8bd60be2ae749de967e83bedc8f3af296ad32` |
| R14 | `odd_avoid` | main | `sha256:8722d00d1d4469d6a4a1abdc74e14f40187191ed4917f47c81d5578690e86ebd` |
| R15 | `ends_parity` | main | `sha256:95c6e8d8b52dbbe33367bcc476fb49330e84146f1cdca77fc4fc32cfae151f39` |
| R15 | `ends_lemma` | auxiliary | `sha256:536edb4e252b32d24bbca59157ba31d20959eec222b8764a9cc7e989a3d62cb2` |
| R16 | `pairs_exists` | main | `sha256:d7eac30e6e3a3a1cf7817f3a263fd2c62d4fc014ad5a2f2984afc62681b000bf` |

The table has 49 rows for 47 declarations: `PathParity.prefix_lemma` and `prefix_lemma` are
listed for R4 and, as auxiliary declarations, for R1.

## Automated checks

The gate is `scripts/verify` (see `VERIFICATION.md`, section 2): toolchain check, build of the
library `Research`, source scan, axiom audit of every declaration of the library, kernel
replay with `leanchecker`, and validation of the project metadata, including the comparison
of each recorded statement fingerprint with the compiled statement. The axioms of a single
declaration are printed by `scripts/audit --decl <name>`.

**Run of 2026-12-03.** Revision `32da33e` with a clean working tree (the revision before the
commit that added this paragraph; the two revisions differ in this file only). Lean 4.36.0,
Mathlib v4.36.0 at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Command:
`scripts/verify`, exit status 0. Output from the first check on:

```text
== 1. toolchain
  [INFO   ] toolchain: lean-toolchain matches Mathlib: leanprover/lean4:v4.36.0
  [INFO   ] toolchain: Mathlib v4.36.0 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842

== 2. build: lake build Research
Build completed successfully (18282 jobs).
  ok

== 3. source scan of Research/
  0 error(s), 0 warning(s)

== 4. axiom audit of the Research library
  audited 916 declarations (504 non-internal) in 16 modules; 0 error(s)

== 5. kernel replay (leanchecker)
  ok (13 module(s) with declarations replayed)

== 6. project metadata
  1 project(s) checked

== 7. CITATION.cff and .zenodo.json

== summary
  revision: 32da33e
  errors: 0, warnings: 0, skipped: none, time: 81s
  all checks passed
```

In the same build, `scripts/audit --no-build --json` reported, for each of the 47 declarations
of the table above, the axioms `propext`, `Classical.choice` and `Quot.sound` and no other.
The count of 916 declarations includes the auxiliary lemmas of the project and the
declarations of `Research.Common`.

**Run of 2026-12-03 with the recorded statement review.** Revision `b30b412` with a clean
working tree (the revision that records the review; the revision that added this paragraph
differs from it in this file only). Same versions of Lean and Mathlib. Command:
`scripts/verify`, exit status 0. For the eight results marked `VERIFIED`, the metadata check
of this run compares each reviewed fingerprint with the compiled statement and checks the
axioms of each listed declaration. Output from the first check on:

```text
== 1. toolchain
  [INFO   ] toolchain: lean-toolchain matches Mathlib: leanprover/lean4:v4.36.0
  [INFO   ] toolchain: Mathlib v4.36.0 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842

== 2. build: lake build Research
Build completed successfully (18282 jobs).
  ok

== 3. source scan of Research/
  0 error(s), 0 warning(s)

== 4. axiom audit of the Research library
  audited 916 declarations (504 non-internal) in 16 modules; 0 error(s)

== 5. kernel replay (leanchecker)
  ok (13 module(s) with declarations replayed)

== 6. project metadata
  1 project(s) checked

== 7. CITATION.cff and .zenodo.json

== summary
  revision: b30b412
  errors: 0, warnings: 0, skipped: none, time: 631s
  all checks passed
```

## Statement review of 2026-12-03

**Reviewer.** Gergely Várhelyi-Tóth (the researcher), 2026-12-03.

**What was reviewed.** The section "Statement correspondence" at the end of this file, as it
stood at revision `b612b96`: the hypotheses of the main theorems, the table of the
definitions of the project with their intended meaning, the twelve points for the reviewer
(the division in `hc`, π(G) not being a Lean object, counts through paths, the two encodings,
the generality of R10, R12 and R13, R8, proof routes, cuts, non-vacuity, Lean conventions,
circularity) and the list of what is not covered.

**Form of the review.** The correspondence was written by the AI system that wrote the Lean
code ([`ai-contributions.md`](ai-contributions.md#ai-5)). The researcher read it and accepted
it. On 2026-12-03 the researcher wrote "I agree" in the working session, in answer to the
request to read the comparison and, in case of agreement, to have the review recorded; and to
the question "Record your review of the Lean statements and mark the results formally
verified?" the researcher answered "Yes, I read it and agree". The entries `statement_review`
in `metadata.yaml` and the reports below were then written out by an AI system on the
researcher's instruction ([`ai-contributions.md`](ai-contributions.md#ai-6)); their wording
is taken from the accepted correspondence and from `results.md`. There are no separate notes
of the reviewer. Whether the definitions were also read in the Lean source, as the
correspondence recommends, is not recorded.

**Non-vacuity.** The correspondence offers no witness theorem and names K_{3,3} as a graph
that satisfies the hypotheses of the main theorems; the review accepted this without asking
for a witness.

**Outcome.** A result is raised to `VERIFIED` when every claim of its statement in
`results.md` is the statement of a listed declaration under the reading conventions of the
correspondence (π(G) read as HC(G − u − v) for an edge uv; counts through a path read as
numbers of Hamiltonian paths of the rest; statements on a vertex subset B read for B = the
whole vertex set). Two steps that are not Lean statements are accepted within this rule and
named in the reports: in R1, the common parity of the numbers h(Π) is identified with π(G) by
combining two listed congruences; in R2, HC(G − u − v) may be replaced by its parity because
m² + m + 2 is even. When in doubt the weaker status was kept.

| Result | Outcome | Reason |
|---|---|---|
| R1, R2, R3, R4, R5, R6, R11, R15 | raised to `VERIFIED` | Every claim is stated by a listed declaration; see the reports. |
| R7 | not raised | Two of its four claims (at least two Hamiltonian cycles through every three-edge path; at least 8 through every edge) are consequences that are not Lean declarations. |
| R9 | not raised | `Fne` and `Feq` express "the same sign" by alternating permutations; their identification with F_≠ and F_= of `results.md` is the sign rule R8, which is not formalized. |
| R10 | not raised | The Lean statement is the special case S = ∅ on induced subgraphs. |
| R14 | not raised | Part 1 as an equivalence, the first claim of part 2 and the first claim of part 5 are not Lean declarations (they follow from declarations of R2, R5 and R11). |
| R16 | not raised | Its second claim has no declaration of its own (it is `pairs_parity` of R3 read with π(G) = 0). |
| R8, R12, R13 | unchanged | No Lean declaration has the statement. |

The declarations of the results that are not raised were covered by the same review; no
`statement_review` is recorded for them, because the result is not raised. Short Lean
corollaries for the missing claims of R7, R14 and R16 would allow these three to be raised
after a review of the new statements.

## Definitions fingerprints

Added on 2026-12-03, after `scripts/verify` began to fingerprint the definitions of this
repository that a reviewed statement uses (`VERIFICATION.md`, section 3). Each declaration with
a `statement_review` in `metadata.yaml` now also records its `definitions_fingerprint`, the
value printed by `scripts/audit --decl` in the CI runs 47128179814 and 47128164264 of pull
request #10 (commit `267efbc`; both runs printed the same values, and the statement
fingerprints they printed equal the recorded ones).

The fingerprints pin the definitions as they were reviewed: the Lean files of this project
(`Research/Projects/HamiltonianCyclesMod4.lean` and `Research/Projects/HamiltonianCyclesMod4/`)
have not changed since commit `c9bbaef`, which precedes revision `b612b96` at which the
statement review was made (`git diff b612b96 -- Research/Projects/HamiltonianCyclesMod4*` is
empty). Recording them adds no review; it makes `scripts/verify` fail if one of these
definitions changes later. In the same messages that are quoted in "Check of the written proofs,
2026-12-03", the researcher wrote that they had "also inspected the entire project"; they did
not say separately that they read the table of definitions of this file against the Lean
source, so the remark in the statement review that this is not recorded still stands.

## Check of the written proofs, 2026-12-03

**Reviewer.** Gergely Várhelyi-Tóth (the researcher), 2026-12-03.

**What was to be checked.** At 14:07:00 UTC an AI system (a thread of this project) sent the
researcher a guide that asked them to read each proof in `proof.md` next to `results.md`, to
check every step, to start with R9, R12 and R13 (whose written proof is their only complete
evidence), then R7, R10, R14 and R16, and to write a note per result ("checked, no gaps" or the
gap found). A shorter version was posted by the project's coordinator (an AI system) in the
project chat at 14:07:06 UTC.

**What the researcher reported.** The researcher's messages in the project chat, verbatim:

- 14:07:21 UTC: "Okay I did review, no notes"
- 14:08:05 UTC, after the coordinator had replied that it would not record a bare "no notes"
  sent seconds after the guide, and had asked for a line per item: "I did read for like an
  hour now, I just didn't know you were waiting for it"
- 14:09:22 UTC, in answer to the coordinator's question whether the hour covered both reviews
  (the 17 definitions and statements for the counting project's R1 to R4, and `proof.md` in
  both projects): "Yes, all of them, I also inspected the entire project as well, not that I
  didnt want to review, but its just a really good job"

**Form of the check.** The record consists of these messages: the researcher read the written
proofs during about an hour before the guide was sent and found no gap. There are no notes per
proof. `proof.md` of this project did not change on `main` during that hour (last changed by
commit `fc998c6`, 09:24 UTC). The entries in `metadata.yaml` and `research-log.md` were written
out by an AI system from the researcher's messages as relayed by the coordinator
([`ai-contributions.md`](ai-contributions.md#ai-8)).

**Outcome.** A proof candidate in the sense of `METHODOLOGY.md`, section 3.2, exists for the
results below, and since their formalization has begun (`formalization.state: IN_PROGRESS`)
their status is `FORMALIZATION_IN_PROGRESS`.

| Result | Before | After |
|---|---|---|
| R7, R9, R10, R12, R13, R14, R16 | `EXPLORATORY` | `FORMALIZATION_IN_PROGRESS` |
| R8 | `FORMALIZATION_IN_PROGRESS` | unchanged (a known lemma) |
| R1 to R6, R11, R15 | `FORMALLY_VERIFIED` | unchanged |

None of them is formally verified by this check; the reasons why their Lean statements do not
cover the statements of `results.md` are in "Statement review of 2026-12-03".

## Verification reports

The following holds for all eight reports.

**Environment.** Lean 4.36.0 (`lean-toolchain`), Mathlib v4.36.0 at commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json`). Command: `scripts/verify`.
Repository revision and output: the run recorded under "Automated checks" for the revision
that contains the statement review.

**Axioms.** For every declaration listed in the reports, `scripts/audit` reports the axioms
`propext`, `Classical.choice` and `Quot.sound` and no other. No additional axiom is declared.

**Reviewer.** Gergely Várhelyi-Tóth, 2026-12-03, in the form described above.

**Limitations common to all reports.**

- The kernel checks proofs, not the meaning of definitions. The meaning of `hc`, `P`, `Cv`,
  `CB`, `Conn`, `Cfg`, `Path3` and of the definitions of `PathParity.lean` is part of the
  trusted base; see the table of definitions and points 1 to 4 of the correspondence. In
  particular `hc` is defined with a division by 2 on ℕ, and that it equals the number of
  Hamiltonian cycles is supported by the lemmas named in point 1, not by one general theorem.
- π(G) is not a Lean object.
- No non-vacuity witness is formalized.
- The statement fingerprints do not cover the bodies of the definitions (see "What is not
  covered"). The definitions were those of revision `b612b96`; since 2026-12-03 the
  definitions fingerprints in `metadata.yaml` detect a later change of them (see
  "Definitions fingerprints").
- The review was made on a correspondence written by the AI system that wrote the Lean code.

### Verification report: R1 — 2026-12-03

**Result.** R1, "All three-edge paths of a connected cubic bipartite graph lie on the same number of Hamiltonian cycles modulo 2". Let G be a connected cubic bipartite graph. (1) The parity of HC(G − u − v) is the same for all edges uv; call it π(G). (2) For every three-edge path Π, h(Π) ≡ π(G) (mod 2).

**Formal declarations.**

| Declaration | Role | Statement fingerprint |
|---|---|---|
| `Research.Projects.HamiltonianCyclesMod4.PathParity.three_path_parity` | main | `sha256:7d45fa4f9c26e176dc515fa481af0dc181660f05196fae2aacaa108095b156b2` |
| `Research.Projects.HamiltonianCyclesMod4.edges_parity` | main | `sha256:1a3331e10e5ae9b2e0a3bce9bf73803df77f17477096a67f883faf7b883dbc89` |
| `Research.Projects.HamiltonianCyclesMod4.PathParity.del_parity` | auxiliary | `sha256:82564f7bb52e167fe5efdc6cfbd424900fd44f6ea9fc22918531d22846fd9371` |
| `Research.Projects.HamiltonianCyclesMod4.del_parity` | auxiliary | `sha256:2850ecf2b106f37924736f2d0532e991b25b8a589bba75e2a82a2bf24a367cf3` |
| `Research.Projects.HamiltonianCyclesMod4.PathParity.prefix_lemma` | auxiliary | `sha256:8f6a32ece41e941bc11ed90bf04732c50c3e767692e77da3af7f732885744723` |
| `Research.Projects.HamiltonianCyclesMod4.prefix_lemma` | auxiliary | `sha256:a02df865a3de0071f61e0772af0b4c7a7b85299e1aa13f4cb2d4e088a9a06bfa` |

**Environment, automated checks, axioms, reviewer.** As stated at the head of this section.

**Statement correspondence.** Recorded for each declaration in `metadata.yaml`
(`statement_review.correspondence`). In summary: `edges_parity` states part 1. `PathParity.three_path_parity` states that h(Π) has the same parity for all three-edge paths. That this parity is π(G) is the combination of `prefix_lemma` (h(s0 s1 s2 s3) ≡ HC(G − s0 − s1)) with `edges_parity`, by transitivity of the congruence; this combination is not a Lean declaration. The two encodings (bijections in `PathParity.lean`, lists elsewhere) are not connected by a Lean theorem; each proves the result independently.

**Limitations.** Those common to all reports.

### Verification report: R2 — 2026-12-03

**Result.** R2, "The number of Hamiltonian cycles of a connected cubic bipartite graph modulo 4". Let G be a connected cubic bipartite graph with n = 2m vertices. Then HC(G) ≡ π(G)(m² + m + 2) (mod 4).

**Formal declarations.**

| Declaration | Role | Statement fingerprint |
|---|---|---|
| `Research.Projects.HamiltonianCyclesMod4.ham_mod4` | main | `sha256:29de28b79afdfa9d508ed026e3e4de27320bdbfdf0f7f05b78028a925d18c196` |
| `Research.Projects.HamiltonianCyclesMod4.ham_mod4_dvd` | auxiliary | `sha256:d2c0eafe16b9db5c3d166d41fe65032eadc1566e4bcd8b85b50fd21fca6a0c22` |
| `Research.Projects.HamiltonianCyclesMod4.ham_mod4_two` | auxiliary | `sha256:7cf4eac5490ca42d1f109c23d27fd402aef5fd8acd7b7f0d57d9d6060646ef91` |
| `Research.Projects.HamiltonianCyclesMod4.mod4_aux` | auxiliary | `sha256:eca6596a96caf1bf2cd41478b8987281ed326940952d06592bc8585e31b3ab6e` |

**Environment, automated checks, axioms, reviewer.** As stated at the head of this section.

**Statement correspondence.** Recorded for each declaration in `metadata.yaml`
(`statement_review.correspondence`). In summary: `ham_mod4` has the natural number HC(G − u − v), for an arbitrary edge uv, in place of π(G). Because m² + m + 2 is even, this is the statement of R2; that step is not a Lean declaration. R12 and R13, on which the written proof rests, have no Lean statement; their arguments are inside the proof of `mod4_aux`.

**Limitations.** Those common to all reports.

### Verification report: R3 — 2026-12-03

**Result.** R3, "Deleting two vertices of different colours leaves a number of Hamiltonian cycles of the same parity". Let G be a connected cubic bipartite graph. For all vertices x, y of different colours, HC(G − x − y) ≡ π(G) (mod 2).

**Formal declarations.**

| Declaration | Role | Statement fingerprint |
|---|---|---|
| `Research.Projects.HamiltonianCyclesMod4.pairs_parity` | main | `sha256:27d7b3653267c6366a550ee024714a3fe3461e40c7481fa38f53f15dd7604821` |
| `Research.Projects.HamiltonianCyclesMod4.pairs_parity_aux` | auxiliary | `sha256:ed0f914da91b3d990ea3c89ac8d45eebf6a4963c03213bb5d0850d08b179324e` |

**Environment, automated checks, axioms, reviewer.** As stated at the head of this section.

**Statement correspondence.** Recorded for each declaration in `metadata.yaml`
(`statement_review.correspondence`). In summary: `pairs_parity` has HC(G − u − v), for an arbitrary edge uv, in place of π(G), and `col x ≠ col y` for 'different colours'.

**Limitations.** Those common to all reports.

### Verification report: R4 — 2026-12-03

**Result.** R4, "Prefix lemma". Let G be a cubic bipartite graph and s0 s1 s2 s3 a three-edge path. Then h(s0 s1 s2 s3) ≡ HC(G − s0 − s1) (mod 2).

**Formal declarations.**

| Declaration | Role | Statement fingerprint |
|---|---|---|
| `Research.Projects.HamiltonianCyclesMod4.PathParity.prefix_lemma` | main | `sha256:8f6a32ece41e941bc11ed90bf04732c50c3e767692e77da3af7f732885744723` |
| `Research.Projects.HamiltonianCyclesMod4.prefix_lemma` | main | `sha256:a02df865a3de0071f61e0772af0b4c7a7b85299e1aa13f4cb2d4e088a9a06bfa` |

**Environment, automated checks, axioms, reviewer.** As stated at the head of this section.

**Statement correspondence.** Recorded for each declaration in `metadata.yaml`
(`statement_review.correspondence`). In summary: `prefix_lemma` states R4 on a vertex subset. In `PathParity.prefix_lemma` the right-hand side is the number of Hamiltonian cycles of G − s0 − s1 through s2 s3, which is HC(G − s0 − s1) for a three-edge path by inspection, not by a Lean theorem. The general form in the remarks to R4 (odd degrees in one colour class) is not formalized.

**Limitations.** Those common to all reports.

### Verification report: R5 — 2026-12-03

**Result.** R5, "Consequences of odd parity". Let G be connected, cubic and bipartite with π(G) = 1. Then (1) every three-edge path lies on a Hamiltonian cycle; (2) G − u − v has a Hamiltonian cycle for every edge uv; (3) HC(G) ≥ 6; (4) every edge lies on at least four Hamiltonian cycles and is avoided by at least two.

**Formal declarations.**

| Declaration | Role | Statement fingerprint |
|---|---|---|
| `Research.Projects.HamiltonianCyclesMod4.odd_three_path` | main | `sha256:31cc5bab2a60533954c89d71334bd50a532c680f05ed07a59936e9880c6b8d86` |
| `Research.Projects.HamiltonianCyclesMod4.odd_del` | main | `sha256:056648eb1e431271d6382733b0bc04af68bf20defdda8aeb5b0c989e58319114` |
| `Research.Projects.HamiltonianCyclesMod4.odd_six` | main | `sha256:c7b5c22fbe2023d0d58f3ab4ae1fabcc6df542a4499b4d5fea9a8c337818cc88` |
| `Research.Projects.HamiltonianCyclesMod4.odd_edge` | main | `sha256:1473b3273539304f6868582ef12d859581272691bec9698fe3ffd71f86d1df76` |
| `Research.Projects.HamiltonianCyclesMod4.odd_two_path` | main | `sha256:625f1e5cd68464371cee6347f318ed804dfc5e95a7a881d1147f44315001cfa6` |

**Environment, automated checks, axioms, reviewer.** As stated at the head of this section.

**Statement correspondence.** Recorded for each declaration in `metadata.yaml`
(`statement_review.correspondence`). In summary: π(G) = 1 is the hypothesis that HC(G − u − v) is odd for one edge uv. In part 4 the Hamiltonian cycles through an edge ab are counted as P(b, c) + P(b, d) in G − a, and those avoiding the third edge at a as P(c, d) in G − a; these identifications are by inspection. The identity (3) of `results.md` is not a Lean theorem; the bounds are proved directly.

**Limitations.** Those common to all reports.

### Verification report: R6 — 2026-12-03

**Result.** R6, "Edge cuts of two or three edges force even parity". Let G be connected, cubic and bipartite. If G has an edge cut of two edges, or an edge cut of three edges with more than one vertex on each side, then π(G) = 0.

**Formal declarations.**

| Declaration | Role | Statement fingerprint |
|---|---|---|
| `Research.Projects.HamiltonianCyclesMod4.cut2_even` | main | `sha256:8ca23253c1fe073bfda1b387efed2498882e3e7ed683cb9fa475fe19d1a7519e` |
| `Research.Projects.HamiltonianCyclesMod4.cut3_even` | main | `sha256:cb88404f2ac790cf7cfc5488944d03b432981d80d20901f658f7970f6a58332f` |
| `Research.Projects.HamiltonianCyclesMod4.cut_two` | auxiliary | `sha256:ed30e697bc6369952f39cd54feda637bdaa357d4bc49b266b953024b95a01c7a` |
| `Research.Projects.HamiltonianCyclesMod4.cut_three` | auxiliary | `sha256:07d279ff4dbf740fc53e329d46fe32921332b9f29183cde6d253aff74870f662` |

**Environment, automated checks, axioms, reviewer.** As stated at the head of this section.

**Statement correspondence.** Recorded for each declaration in `metadata.yaml`
(`statement_review.correspondence`). In summary: A cut is a vertex set S with named edges to its complement that are the only edges leaving S. The conclusion is that HC(G − u − v) is even for every edge uv. `cut2_even` does not assume that c d is an edge and so covers a little more than the statement.

**Limitations.** Those common to all reports.

### Verification report: R11 — 2026-12-03

**Result.** R11, "Matchings whose complement is two cycles". Let G be a connected cubic bipartite graph with n = 2m vertices. For every edge uv, D ≡ (m + 1) π(G) and R_1 ≡ R_2 ≡ m π(G) (mod 2), with D, R_1, R_2 taken for S = ∅.

**Formal declarations.**

| Declaration | Role | Statement fingerprint |
|---|---|---|
| `Research.Projects.HamiltonianCyclesMod4.lemma9_pi` | main | `sha256:d28fe119b5c19cbbd606b0513ff73eb85d14b68870191118a1f85b8cbe6e5bb2` |
| `Research.Projects.HamiltonianCyclesMod4.lemma9_R1` | main | `sha256:486fb948886f60822fd7c2e40ac7a04c271361200bd08ddd238dab23bc1c8cb5` |
| `Research.Projects.HamiltonianCyclesMod4.lemma9_R2` | main | `sha256:649a56131e8b6261841e1ee1aa6753678785b4199e3facd74e5b767d94ac5e35` |
| `Research.Projects.HamiltonianCyclesMod4.lemma9` | auxiliary | `sha256:19c95b9feddd5a2953348d4528b1b7a660d44fa789890130dabe3d95c38c5d07` |
| `Research.Projects.HamiltonianCyclesMod4.lemma9b` | auxiliary | `sha256:87c4219bf5bf8726321a411fe20b4b4a9eb0193dfee5db155ac68929c6a10410` |

**Environment, automated checks, axioms, reviewer.** As stated at the head of this section.

**Statement correspondence.** Recorded for each declaration in `metadata.yaml`
(`statement_review.correspondence`). In summary: The three main declarations are stated on a vertex subset B with the configuration `Cfg`; the result for G is the case B = the whole vertex set (`CB_univ`, `conn_univ`), which is not a separate declaration. D, R_1, R_2 are numbers `Cv` of ordered pairs of paths covering W = G − u − v, and π(G) is replaced by HC(W). The written proof uses the sign rule R8; the Lean proof uses `sign_triple` and Kempe swaps, and R8 itself is not formalized. This does not affect the statement.

**Limitations.** Those common to all reports.

### Verification report: R15 — 2026-12-03

**Result.** R15, "The two ends of a three-edge path". Let G be a connected cubic bipartite graph and s0 s1 s2 s3 a three-edge path. Then HC(G − s0 − s3) ≡ π(G) (mod 2).

**Formal declarations.**

| Declaration | Role | Statement fingerprint |
|---|---|---|
| `Research.Projects.HamiltonianCyclesMod4.ends_parity` | main | `sha256:95c6e8d8b52dbbe33367bcc476fb49330e84146f1cdca77fc4fc32cfae151f39` |
| `Research.Projects.HamiltonianCyclesMod4.ends_lemma` | auxiliary | `sha256:536edb4e252b32d24bbca59157ba31d20959eec222b8764a9cc7e989a3d62cb2` |

**Environment, automated checks, axioms, reviewer.** As stated at the head of this section.

**Statement correspondence.** Recorded for each declaration in `metadata.yaml`
(`statement_review.correspondence`). In summary: `ends_parity` has HC(G − s0 − s1) in place of π(G) (s0 s1 is an edge) and does not assume connectivity.

**Limitations.** Those common to all reports.

## Statement correspondence

This section was prepared by the AI system that wrote the Lean code, as a draft for the
researcher's review. The researcher read it and accepted it on 2026-12-03 (see "Statement
review of 2026-12-03"); it is the correspondence on which the recorded review rests. Below
this paragraph its text is unchanged since the review.

### What has to be read

The main theorems are stated for a Mathlib simple graph `G : SimpleGraph V` on a finite type
`V`, with the hypotheses

- `∀ v, G.degree v = 3` (cubic),
- `G.Connected` (connected, where assumed),
- `col : G.Coloring Bool`, a given proper 2-colouring (bipartite); in `PathParity.lean` the
  hypothesis is `G.Colorable 2` instead,
- `Fintype.card V = 2 * m` (this defines m).

Besides these Mathlib notions, the statements use the following definitions of the project.
They are the part of the development on which the meaning of the theorems depends, and the
reviewer should read them in the source.

| Definition | File | Intended meaning |
|---|---|---|
| `IsPath H B l` | `ListHam.lean` | The list `l` has no repeated entry, its set of entries is exactly `B`, and consecutive entries are adjacent in `H`: a Hamiltonian path of the induced graph `H[B]`. |
| `P H B a b` | `ListHam.lean` | The number of such lists from `a` to `b`: Hamiltonian paths of `H[B]` from `a` to `b`. |
| `HCr H B r`, `hc H B` | `ListHam.lean` | `HCr` is the number of Hamiltonian paths of `H[B]` that start at `r` and whose last vertex is adjacent to `r`; `hc H B = HCr H B r / 2` for a chosen `r ∈ B` (and 0 if `B` is empty). Intended meaning: HC(`H[B]`). |
| `Cv H D a b c d` | `ListHam.lean` | The number of ordered pairs of lists, the first a path from `a` to `b`, the second from `c` to `d`, that are disjoint and together cover `D`: the quantities R_1, R_2, R_= of `results.md`. |
| `nb H B a` | `ListHam.lean` | The neighbours of `a` inside `B`. |
| `CB H B col`, `Conn H B` | `CubicBip.lean` | `H[B]` is cubic and properly 2-coloured by `col`; `H[B]` is connected (the only nonempty subset of `B` closed under adjacency in `B` is `B`). For `B = univ` these follow from the Mathlib hypotheses (`CB_univ`, `conn_univ`). |
| `Cfg H B u v x1 x2 y1 y2`, `Act B A …` | `Reduction.lean` | The configuration at an edge uv (neighbours and distinctness); `A ⊆ B` contains the six vertices. |
| `Mred H W x1 x2 y1 y2` | `Reduction.lean` | `hc W + P W x1 y1 + P W x2 y2 + Cv W x1 y2 x2 y1 + Cv W x1 x2 y1 y2`: the number of Hamiltonian cycles of the multigraph W + x1y1 + x2y2, counted by the new edges used. |
| `MF H B p`, `gamP col p q` | `Kempe.lean` | A perfect matching of `H[B]` as an involution; the permutation that alternates two matchings, whose cycles are the cycles of their union. |
| `Fne`, `Feq` | `Prop6.lean` | F_≠ and F_=, with each colouring counted once in normal form at a vertex u, and "same sign" expressed by the signs of the three alternating permutations. |
| `Qc` | `Prop6b.lean` | Q(c) for the edge c = u a1. |
| `PathParity.hcount`, `PathParity.hdel`, `PathParity.IsThreePath` | `PathParity.lean` | h(s0 s1 s2 s3) and the number of Hamiltonian cycles of G − s0 − s1 through s2 s3, with cycles as bijections `Fin n ≃ V` with prescribed first entries. |

### Points that need the reviewer's attention

1. **`hc` uses division by 2 on ℕ.** Every Hamiltonian cycle on at least three vertices
   corresponds to exactly two lists counted by `HCr` (its two directions from `r`), so the
   division is exact in the intended cases. This is not stated as one general lemma. What is
   proved: `HCr_rot` (independence of `r`), `hc_vertex` and `hc_at_vertex` (at a vertex with
   three neighbours b, c, d in `B`, `hc` equals `P(b,c) + P(b,d) + P(c,d)` in `B − a`), and
   `hc_two` (the same at a vertex with two neighbours left). For `|B| = 2` with an edge,
   `HCr = 1` and `hc = 0`; for `|B| ≤ 1`, `hc = 0`. So `hc` agrees with HC on all graphs that
   occur (G and G − x − y have at least four vertices), provided these lemmas are accepted as
   the characterization of HC.
2. **π(G) is not a Lean object.** Where `results.md` says "≡ π(G)", the Lean statement says
   "≡ `hc G ((univ.erase u).erase v)`" for an arbitrary edge uv, modulo 2; and "π(G) = 1" is
   "`Odd (hc G ((univ.erase u).erase v))` for some edge uv". The two readings agree by R1
   (`edges_parity`). In `ham_mod4` the right-hand side is
   `hc G (…) * (m ^ 2 + m + 2)` modulo 4, which equals π(G)(m² + m + 2) modulo 4 because
   m² + m + 2 is even; this last step is not a Lean theorem.
3. **Counts through paths.** "Hamiltonian cycles through s0 s1 s2 s3" is
   `P G ((univ.erase s1).erase s2) s3 s0`, and "through the two-edge path c a d" is
   `P G (univ.erase a) c d`. These identifications are by inspection (a cycle through the
   path, with the inner vertices removed, is a Hamiltonian path of the rest between the ends);
   they are not stated as theorems relating `P` to a set of cycles.
4. **Two encodings.** `PathParity.lean` (bijections `Fin n ≃ V`) and the other modules (lists)
   are independent. No theorem identifies `PathParity.hdel` with `hc` or `PathParity.hcount`
   with `P`. R1 and R4 are proved in both encodings; the rest uses only the list encoding.
5. **R10 is formalized in a different generality** from `results.md`: for S = ∅, on every
   induced subgraph `H[A]` with `A` containing the six vertices, and as an identity in ℕ
   without subtraction, `hc A + 2 hc (A − u − v) + 2 Cv … = Mred … + Mred …`. The multigraphs
   G1 and G2 do not exist as Lean objects; `Mred` stands for their numbers of Hamiltonian
   cycles, and `Mred_simple` proves that it equals `hc` of the graph with the two edges added
   when neither new edge is parallel to an old one. The statement of R10 for a general edge
   set S is not formalized.
6. **R12 and R13 have no Lean statement.** Their content is inside `mod4_aux` and
   `pairs_parity_aux`. Where `proof.md` prescribes a three-edge path through an edge t t′ far
   from the configuration, the Lean proof deletes t and t′ and uses `reduction` on the
   remaining vertex set.
7. **R8.** The signs ε(M) of perfect matchings do not occur in Lean. `sign_triple` is the
   product formula for the three alternating permutations of a colouring. That "the three
   matchings have the same sign" is equivalent to "the three alternating permutations have
   the same sign" (definition `SS`, used in `Fne` and `Feq`) is the content of R8 and is an
   informal step.
8. **Routes that differ from `proof.md`.** The lollipop step is an involution without fixed
   points instead of the handshake lemma (`PathParity.lean`) or a parity count over ends
   (`lollipop`). R9 part 1 and R11 are proved with Kempe swaps (colourings with at least three
   cycles for a pair come in fours) instead of sums of powers of 2. In R6 the case of three
   disjoint cut edges uses the prefix lemma in the two contracted graphs. These differences
   concern proofs, not statements.
9. **Cuts (R6, R14).** A cut is a vertex set `S` with named edges `a b`, `c d` (or three
   edges) from `S` to its complement, the hypothesis that these are different edges
   (`a ≠ c ∨ b ≠ d`), and the hypothesis that every edge leaving `S` is one of them. For three
   edges, `1 < S.card` and `1 < Sᶜ.card`.
10. **Non-vacuity.** The hypotheses of the main theorems are satisfied by K_{3,3} and by every
    other connected cubic bipartite graph. No Lean theorem exhibits such an instance, so no
    non-vacuity witness is listed. The reviewer may regard this as obvious or ask for a
    witness theorem.
11. **Lean conventions.** No subtraction on ℕ occurs in the main statements (the reduction
    formula is written additively). Congruences are `Nat.ModEq`. The only division is the one
    in `hc` (point 1). Cardinalities of sets are `Set.ncard`, which is 0 for an infinite set;
    all sets counted are sets of lists without repetition over a finite type, or of functions
    on a finite type, hence finite. `m` is an implicit natural number fixed by
    `Fintype.card V = 2 * m`. The theorems are universe polymorphic in `V`. Decidability
    instances (`DecidableRel G.Adj`) are arguments of the statements and do not restrict them
    classically.
12. **Circularity.** No main theorem has a hypothesis that implies its conclusion, with one
    deliberate exception to check: R7 (`even_two_path`, `even_twelve`) has the hypothesis
    `hpath` that every three-edge path lies on a Hamiltonian cycle, which is the stated
    hypothesis of Corollary R7.

### What is not covered

- The identity (3) of `results.md` is not a Lean theorem; the bounds of R5 and R7 are proved
  directly from `hc_at_vertex` and the path counts.
- The general form of R4 (odd degrees in one colour class) is not formalized.
- The computations in `experiments/` are independent of the Lean development and are not
  formally verified.
- **The statement fingerprints do not cover the definitions.** A fingerprint is the SHA-256
  hash of the fully elaborated type of the theorem as printed by Lean
  (`scripts/lean/AxiomAudit.lean`, `statement_pp_all`). The printed type names the constants
  it uses, such as `hc`, `P`, `Cv` and `Mred`, but does not contain their bodies. A later
  change to the body of one of these definitions that leaves its name and type unchanged
  would therefore leave the fingerprints of the theorems unchanged, and `scripts/verify`
  would not ask for a new review, although `VERIFICATION.md`, section 3, says that it would.
  Until the infrastructure covers this, a review of statement correspondence has to record
  the revision at which the definitions of the table above were read, and any later change
  to the body of one of them has to be followed by a new review by hand. (Observed on
  2026-12-03 by reading the script, after an automated review comment on the pull request
  that added this project; not tested by changing a definition.)
  **Resolved on 2026-12-03** by the definitions fingerprints (pull request #9 and
  "Definitions fingerprints" above); the self-test of `scripts/selftest` now checks that a
  changed definition fails the gate.
