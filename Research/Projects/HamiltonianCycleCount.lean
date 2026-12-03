/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCycleCount.HamNetwork
public import Research.Projects.HamiltonianCycleCount.CountArith

/-!
# Counting Hamiltonian cycles through the grouping lemma of a formalised ETH development

Kernel-checked results of the research project `hamiltonian-cycle-count` (see
`projects/hamiltonian-cycle-count/`), numbered as in `results.md` there. None is recorded as
formally verified yet: the review of statement correspondence required by `VERIFICATION.md` is
pending (`projects/hamiltonian-cycle-count/verification.md`).

The submodules are ported from `lean/rounds` of
https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time (Lean 4.33.1) to Lean 4.36.0:

* `CycleCount`: the sign of a permutation is the parity of its inversions; the cancellation over
  cycle covers (R1, `signed_sum`); the split of the inversions between interval clusters
  (R2, `inv_split`); both together (`signed_sum_clusters`).
* `Network`: a copy of Definition 2 of the ETH paper (networks), from `anthropics/formal-math`.
* `HamNetwork`: the Hamiltonian network and its value, size and parameters (R3).
* `CountArith`: the arithmetic that turns the explicit cost into `2^(C Δ n / √(log₂ n))` (R4).

The composition with the grouping lemma and the clique recursion of the ETH development, and
the final running-time theorem (R5), are **not** in this library: they need the `eth/`
development itself, which is built with Lean 4.33.1 and another Mathlib. See
`projects/hamiltonian-cycle-count/verification.md`.
-/

public section

namespace Research.Projects.HamiltonianCycleCount

end Research.Projects.HamiltonianCycleCount

end
