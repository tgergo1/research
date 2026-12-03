/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Research.Projects.HamiltonianCyclesMod4.PathParity
public import Research.Projects.HamiltonianCyclesMod4.Prop6b

/-!
# The number of Hamiltonian cycles of a cubic bipartite graph modulo 4

Verified results of the research project `hamiltonian-cycles-mod4` (see
`projects/hamiltonian-cycles-mod4/`). The statements are numbered as in `results.md` there.

The development is in the submodules:

* `PathParity`: the prefix lemma and the parity of three-edge paths, with Hamiltonian cycles
  as bijections from `Fin n` (namespace `PathParity`).
* `ListHam`, `CubicBip`: Hamiltonian paths, cycles and two-path covers as lists inside a set of
  active vertices; the prefix lemma in this encoding.
* `Reduction`: the reduction formula, the two ends of a three-edge path, and the theorem on
  deleting two vertices of different colours.
* `Kempe`, `Bridge`, `Lemma9b`: edge colourings, the sign rule, and the parity of the number
  of perfect matchings whose complement is two cycles.
* `Mod4`: the number of Hamiltonian cycles modulo 4.
* `Consequences`, `Cuts`, `Prop6`, `Prop6b`: the corollaries, edge cuts, and the relation to
  the signs of edge colourings.
-/

public section

namespace Research.Projects.HamiltonianCyclesMod4

end Research.Projects.HamiltonianCyclesMod4

end
