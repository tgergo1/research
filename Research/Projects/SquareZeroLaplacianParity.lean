/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SquareZeroLaplacianParity.TreeCount
public import Research.Projects.SquareZeroLaplacianParity.Walks
public import Research.Projects.SquareZeroLaplacianParity.Reduction
public import Research.Projects.SquareZeroLaplacianParity.Degree
public import Research.Projects.SquareZeroLaplacianParity.Core
public import Research.Projects.SquareZeroLaplacianParity.Main
public import Research.Projects.SquareZeroLaplacianParity.Examples

/-!
# Parity of Hamiltonian paths in graphs whose Laplacian squares to zero over F_2

Theorem R1 of the research project `square-zero-laplacian-parity`
(`projects/square-zero-laplacian-parity/results.md`), "Theorem T" of the project
`hypercube-gray-codes`.

* `even_card_hamiltonian_paths` (Theorem R1): if `G` is a simple graph on at least five vertices
  and every entry of the square of its integer Laplacian is even, then the number of Hamiltonian
  paths from `u` to `v` is even for all `u ≠ v`.
* `finite_hamiltonian_paths`: the set counted is finite, so `Nat.card` is its true size.
* `lapMatrix_top_six`: the hypotheses hold for the complete graph on six vertices.
* `lapMatrix_cycle_four`, `card_hamiltonian_cycle_four`: for the 4-cycle, `L² ≡ 0 (mod 2)` and the
  number is `1` for two adjacent vertices, so the bound on the number of vertices is sharp.

A Hamiltonian path from `u` to `v` is a walk `q : G.Walk u v` with `q.IsHamiltonian`, that is, one
that visits every vertex exactly once. It is directed from `u` to `v`; since `u ≠ v`, every
undirected Hamiltonian path with ends `u` and `v` is counted once.

The theorem is in the submodule `Main`, the last three statements are in `Examples`, and the
steps of the proof are in `TreeCount`, `Walks`, `Reduction`, `Degree` and `Core`. The proof
follows `proof.md` with one change, described there: the sum of determinants is taken over the
sets that contain `v` and not `u`.

This module declares nothing itself, because `leanchecker` crashes when it is given a module that
has submodules; `scripts/verify` replays the submodules one by one.
-/
