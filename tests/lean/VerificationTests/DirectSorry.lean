/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Init

/-! Fixture: an unresolved proof, and a tactic macro that hides one. -/

public section

namespace VerificationTests.DirectSorry

/-- An unproved lemma (fixture). -/
theorem unproved_lemma (n : Nat) : n * 0 = 0 := sorry

end VerificationTests.DirectSorry

/-- A tactic whose expansion is `sorry` (fixture). -/
macro "fixture_trust_me" : tactic => `(tactic| sorry)

end
