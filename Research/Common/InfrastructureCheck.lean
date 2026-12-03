/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic.Ring

/-!
# Infrastructure check

**This module is an infrastructure test. It is not a mathematical contribution and
makes no claim of novelty.**

It exists only to confirm, in local and CI builds, that

* the pinned Lean toolchain and Mathlib revision resolve and build together;
* a Mathlib lemma can be referenced from the `Research` library;
* a Mathlib tactic (`ring`) runs; and
* the axiom audit in `scripts/verify` sees declarations of the verified library.

Both statements below are standard facts. The first is a restatement of Mathlib's
`Nat.prime_two`; the second is the binomial square identity in a commutative ring.
-/

public section

namespace Research.Common.InfrastructureCheck

/-- Infrastructure check only: `2` is prime, by Mathlib's `Nat.prime_two`. -/
theorem mathlib_lemma_available : Nat.Prime 2 :=
  Nat.prime_two

/-- Infrastructure check only: the `ring` tactic from Mathlib is available. -/
theorem mathlib_tactic_available (a b : ℤ) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

end Research.Common.InfrastructureCheck

end
