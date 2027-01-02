/-
Copyright (c) 2027 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.SymmetricHamiltonianPathsMod4.Cycles
public import Research.Projects.SymmetricHamiltonianPathsMod4.Order
public import Research.Projects.SymmetricHamiltonianPathsMod4.Theta
public import Research.Projects.SymmetricHamiltonianPathsMod4.Paths
public import Research.Projects.SymmetricHamiltonianPathsMod4.CauchyBinet
public import Research.Projects.SymmetricHamiltonianPathsMod4.Code
public import Research.Projects.SymmetricHamiltonianPathsMod4.Words
public import Research.Projects.SymmetricHamiltonianPathsMod4.Forms
public import Research.Projects.SymmetricHamiltonianPathsMod4.Bridge
public import Research.Projects.SymmetricHamiltonianPathsMod4.OddOrder
public import Research.Projects.SymmetricHamiltonianPathsMod4.MinorSum
public import Research.Projects.SymmetricHamiltonianPathsMod4.PairMatrix
public import Research.Projects.SymmetricHamiltonianPathsMod4.BlockDet
public import Research.Projects.SymmetricHamiltonianPathsMod4.Reduction
public import Research.Projects.SymmetricHamiltonianPathsMod4.Count
public import Research.Projects.SymmetricHamiltonianPathsMod4.TripleSum
public import Research.Projects.SymmetricHamiltonianPathsMod4.PathSum
public import Research.Projects.SymmetricHamiltonianPathsMod4.EvenOrder
public import Research.Projects.SymmetricHamiltonianPathsMod4.Main
public import Research.Projects.SymmetricHamiltonianPathsMod4.Examples

/-!
# Divisibility by 4 of the number of Hamiltonian paths fixed by an involution

Results of the research project `symmetric-hamiltonian-paths-mod4`
(`projects/symmetric-hamiltonian-paths-mod4/results.md`): the cases of Conjecture F* of the project
`hypercube-gray-codes` for which a proof is known.

Let `G` be a simple graph on `K` vertices, and let `τ` be an automorphism of `G` with `τ² = 1` that
fixes `u` and `v`. The number of Hamiltonian paths from `u` to `v` is divisible by 4 in the
following cases.

* `four_dvd_card_hamiltonian_of_rank` (R1): `τ` moves at least four vertices, and some matrix `M`
  over `F_2` that agrees with the adjacency matrix off the diagonal has `2 · rank M + 1 < K`.
* `four_dvd_of_card_mod_four_eq_one` (R2): every entry of the square of the Laplacian is even,
  `K ≡ 1 (mod 4)`, and `τ` moves at least four vertices.
* `four_dvd_of_card_mod_four_eq_two` (R3): every entry of the square of the Laplacian is even,
  `K ≡ 2 (mod 4)`, `u ≠ v`, and `τ` moves 6 or at least 10 vertices.
* `four_dvd_of_card_mod_eight_eq_seven` (R4): the same with `K ≡ 7 (mod 8)`.
* `four_dvd_of_card_mod_four_eq_zero` (R6): the same with `K ≡ 0 (mod 4)` and `K ≥ 12`.
* `four_dvd_of_card_mod_four_eq_three` (R7): every entry of the square of the Laplacian is even,
  `K ≡ 3 (mod 4)`, `K ≥ 11`, and `τ` moves at least four vertices.

`four_dvd_card_hamiltonian_paths` states R2, R3 and R4 together.
`four_dvd_card_hamiltonian_paths_of_ne_eight` is the conclusion for every `K ≠ 8`, if `u ≠ v` and
`τ` moves 6 or at least 10 vertices.
`card_hamiltonian_eq_card_minors` (R5) expresses the number modulo 4, up to sign, by minors of the
Laplacian modulo 2, for every `K`.

The case of eight moved vertices with `K` even and a Laplacian of rank `K / 2` modulo 2, and the case
`K = 8`, are not claimed here.

A Hamiltonian path from `u` to `v` is a walk `q : G.Walk u v` with `q.IsHamiltonian`. The theorems
are in the submodules `Paths` (R1) and `Main`; `Examples` contains a graph that satisfies the
hypotheses of R3, is not covered by R1, and has a Hamiltonian path between the two vertices, and
graphs of the same kind for R6 and R7.

This module declares nothing itself, because `leanchecker` crashes when it is given a module that
has submodules; `scripts/verify` replays the submodules one by one.
-/
