# Research projects

Each subdirectory is one research project, created with

```sh
scripts/new-project <project-id> --title "Title of the project"
```

from the template in [`templates/project/`](../templates/project/). The authoritative
status of a project and of each of its results is its `metadata.yaml`; the meaning of
each status is defined in [`METHODOLOGY.md`](../METHODOLOGY.md) and the requirements for
formal verification in [`VERIFICATION.md`](../VERIFICATION.md).

Formal Lean developments do not live in this directory. They are part of the Lake
package: verified material in `Research/Projects/<Name>.lean` (namespace
`Research.Projects.<Name>`) and incomplete work in `Exploratory/<Name>.lean`. A
project's `verification.md` links its documentation to those modules.

## Index

<!-- project-index:start -->
| Project | Title | Status |
|---|---|---|
| [`hamiltonian-cycle-count`](hamiltonian-cycle-count/) | Counting Hamiltonian cycles through the grouping lemma of a formalised ETH development | see [`metadata.yaml`](hamiltonian-cycle-count/metadata.yaml) |
| [`hamiltonian-cycles-mod4`](hamiltonian-cycles-mod4/) | The number of Hamiltonian cycles of a cubic bipartite graph modulo 4 | see [`metadata.yaml`](hamiltonian-cycles-mod4/metadata.yaml) |
| [`hypercube-gray-codes`](hypercube-gray-codes/) | Symmetric Hamiltonian cycles of the hypercube and the number of 7-bit Gray codes | see [`metadata.yaml`](hypercube-gray-codes/metadata.yaml) |
| [`square-zero-laplacian-parity`](square-zero-laplacian-parity/) | Parity of Hamiltonian paths in graphs whose Laplacian squares to zero over F_2 | see [`metadata.yaml`](square-zero-laplacian-parity/metadata.yaml) |
| [`symmetric-hamiltonian-paths-mod4`](symmetric-hamiltonian-paths-mod4/) | Divisibility by 4 of the number of Hamiltonian paths fixed by an involution | see [`metadata.yaml`](symmetric-hamiltonian-paths-mod4/metadata.yaml) |
<!-- project-index:end -->

