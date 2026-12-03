/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Common.InfrastructureCheck

/-!
# Shared verified material

`Research.Common` collects definitions and lemmas that are shared by several research
projects and that satisfy the verification requirements of `VERIFICATION.md`.

At present it contains only `Research.Common.InfrastructureCheck`, which is an
infrastructure test and not a mathematical contribution. Material should be moved
here only when at least two projects depend on it; otherwise it belongs in the
project's own namespace `Research.Projects.<ProjectName>`.
-/
