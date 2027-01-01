/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Common
public import Research.Projects.HamiltonianCyclesMod4
public import Research.Projects.HamiltonianCycleCount
public import Research.Projects.HypercubeGrayCodes
public import Research.Projects.SquareZeroLaplacianParity
public import Research.Projects.SymmetricHamiltonianPathsMod4

/-!
# The verified library

This is the root module of the `Research` library, the verified build target of the
repository. Every module under `Research/` is compiled by `lake build` (the library is
declared with a glob in `lakefile.toml`), and every declaration in it is audited by
`scripts/verify`.

Modules under `Research/` must not contain `sorry`, must not use axioms other than
`propext`, `Classical.choice` and `Quot.sound` unless declared and justified in project
metadata, and must not import modules from `Exploratory/`. Compilation alone does not make a result
formally verified; see `VERIFICATION.md`.

Project modules are imported below by `scripts/new-project`.
-/
