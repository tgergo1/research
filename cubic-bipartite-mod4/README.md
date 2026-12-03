# The number of Hamiltonian cycles of a cubic bipartite graph modulo 4

Paper (draft, December 2026): [paper.pdf](paper.pdf), source [paper.tex](paper.tex), bibliography
[references.bib](references.bib). Build with `make` (pdflatex + bibtex).

**Result.** Let G be a connected cubic bipartite graph with 2m vertices.

1. All paths with three edges lie on the same number of Hamiltonian cycles modulo 2, and this
   parity π(G) is the parity of the number of Hamiltonian cycles of G − u − v for every edge uv.
2. The number of Hamiltonian cycles of G is congruent to π(G)(m² + m + 2) modulo 4.
3. G − x − y has π(G) Hamiltonian cycles modulo 2 for all vertices x, y of different colours.

If π(G) = 1, every three-edge path lies on a Hamiltonian cycle, G − x − y is Hamiltonian for
all x, y of different colours, and G has at least six Hamiltonian cycles. No planarity is used.

**Where the proofs are.** [tgergo1/hamiltonian-cycle-in-polynomial-time](https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time),
folder `lean/rounds/Rounds` (`PathParity.lean`, `Reduction.lean`, `Bridge.lean`, `Lemma9b.lean`,
`Mod4.lean`, `Consequences.lean`, `Cuts.lean`, `Prop6.lean`, `Prop6b.lean`; main theorems
`three_path_parity`, `ham_mod4`, `pairs_parity`), Lean 4 with Mathlib, no `sorry`, axioms
`propext`, `Classical.choice`, `Quot.sound`. The paper cites commit `db0600d`, which is on the
branch of pull request 2 of that repository and not on its main branch yet. The research note
behind the paper is `papers/three-path-parity.md` there, and the programs of the computations
are in `experiments/`.

**To do before submission.**

- A specialist should say whether the three theorems are known. The search behind the paper
  found nothing, but the proofs are elementary, and the papers of Tutte (1946), Thomason (1978)
  and Bosák (1967) were not read in full.
- Check the bibliography entries marked "not read" or "to be checked" against the originals
  (Bosák 1967 and the attribution to Kotzig, Lovász and Plummer Lemma 8.3.1, Abreu et al. 2008),
  and add the published versions of the arXiv preprints.
- Corollary 8 uses Corollary 7.2 of OpenAI's preprint on Barnette's conjecture only as a
  hypothesis. That preprint has not been checked here beyond its statement.
- A person should read the three Lean statements in Appendix A against the theorems.
- Merge the Lean branch, then replace the commit in Section 9 by a commit of the main branch.
- Choose a journal and adapt the format (the draft uses the plain article class).
