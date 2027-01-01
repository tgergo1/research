/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research
public import Exploratory.HamiltonianCyclesMod4
public import Exploratory.HamiltonianCycleCount
public import Exploratory.HypercubeGrayCodes
public import Exploratory.SquareZeroLaplacianParity
public import Exploratory.SymmetricHamiltonianPathsMod4

/-!
# Exploratory library

Root module of the `Exploratory` library: incomplete formal work, drafts, and
experiments. Declarations here may contain `sorry` and are **not** verified results.

`Exploratory` may import `Research`; `Research` must never import `Exploratory`
(enforced by `scripts/verify`). Build with `lake build Exploratory`.

Project modules are imported below by `scripts/new-project`.
-/
