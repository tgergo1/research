/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Init

/-! Fixture: `native_decide` trusts the compiler and introduces an auxiliary axiom. -/

public section

namespace VerificationTests.NativeDecide

/-- Proved with `native_decide` (fixture). -/
theorem by_native_decide : 2 ^ 10 = 1024 := by native_decide

end VerificationTests.NativeDecide

end
