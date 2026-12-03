# Problem statement

## Original problem statement

The project did not start from a fixed mathematical statement. It started from two messages of
the researcher to an AI system on 2026-12-02, in the course of earlier work on algorithms for
Hamiltonian cycles. They are recorded here exactly as they are quoted in the research note
`papers/three-path-parity.md` of the repository
[tgergo1/hamiltonian-cycle-in-polynomial-time](https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time)
(commit `27c0831`), spelling included.

> What next, can you make anything new regarding this topic? Check all the new OpenAI and
> Anthropic math repos and proofs.

After the first result (Theorem R1) and the proposal to prove the formula modulo 4 that the
computations suggested:

> Yes do it an formulize it

Source: original question by the researcher, 2026-12-02; "this topic" is the Hamiltonian
cycle problem.

## Research question

For a connected cubic bipartite graph G: what is the number of Hamiltonian cycles of G modulo
4, and what is the parity of the number of Hamiltonian cycles through a prescribed path of
three edges, or in the graph obtained by deleting two vertices?

## Classification

- Mathematical field: graph theory (combinatorics)
- MSC 2020 codes: primary 05C45; secondary 05C30, 05C70, 05C15, 68V20
- Keywords: Hamiltonian cycle, cubic bipartite graph, parity, lollipop argument, perfect
  matching, edge colouring, formal verification, Lean 4

## Definitions and conventions

The definitions are standard; they are fixed in full in [`results.md`](results.md), section
"Notation and conventions". In short:

- graphs are finite and simple unless a multigraph is named explicitly (the two reductions at
  an edge are multigraphs);
- *cubic* means that every vertex has exactly three neighbours; *bipartite* means that the
  vertices can be coloured with two colours so that adjacent vertices have different colours;
- a Hamiltonian cycle is a cycle through all vertices, counted as a set of edges (without
  direction and starting point);
- HC(H) is the number of Hamiltonian cycles of H, and π(G) is the parity of HC(G − u − v) for
  an edge uv of a connected cubic bipartite graph G (well defined by Theorem R1).

## Assumptions

- Foundations: ordinary mathematics; the Lean development uses the axioms `propext`,
  `Classical.choice` and `Quot.sound` and no other.
- No result of this project depends on an unproved conjecture, with one exception that is
  stated as an explicit hypothesis: Corollary R7 assumes that every three-edge path of the
  graph lies on a Hamiltonian cycle.
- Quoted results (used in remarks and in the proof of Proposition R9, part 2) are listed in
  [`background.md`](background.md) with the state of their verification.

## Refinements of the statement

| Date | Change | Reason |
|---|---|---|
| 2026-12-02 | The open-ended question was narrowed to the parity of the number of Hamiltonian cycles through a three-edge path of a cubic bipartite graph (Theorem R1). | A statement of a manuscript in the repository `openai/math` (every three-edge path of a cubic 3-connected planar bipartite graph lies on a Hamiltonian cycle) led to computing these numbers; the computation showed one parity per graph. |
| 2026-12-02 | The question was extended to the number of Hamiltonian cycles modulo 4 (Theorem R2) and to the deletion of two arbitrary vertices of different colours (Theorem R3). | The computations showed the formula modulo 4 as a pattern; the researcher asked for its proof and formalization. |
| 2026-12-03 | The research question was written in the form given above when the project was entered into this repository. | The project template requires a precise research question. This is a formulation of the questions already answered, not a weakening. |
