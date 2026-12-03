# Conjectures

Statements believed or suspected to be true but not proved. Each conjecture should use
the structure of [`templates/conjecture.md`](../../templates/conjecture.md) and have a
corresponding `kind: conjecture` entry in `metadata.yaml`.

A conjecture is never promoted to a theorem in place: when it is proved, record the
proved statement as a new result and link the two. When it is disproved, keep the
entry, set its status to `DISPROVED`, and reference the counterexample.

<a id="k1"></a>
## Conjecture K1: planar graphs with n ≡ 2 (mod 4)

**Statement.** Every planar connected cubic bipartite graph G with n ≡ 2 (mod 4) vertices has
π(G) = 0; that is, HC(G − u − v) is even for every edge uv of G.

**Origin.** Suggested by computation in this project (2026-12-02; experiment
[`2026-12-02-exhaustive-checks`](experiments/2026-12-02-exhaustive-checks/)); the work was
done with an AI system, see [`ai-contributions.md`](ai-contributions.md#ai-1). The statement
is a pattern observed in data, recorded as a conjecture so that it is not mistaken for a
result.

**Definitions and conventions.** As in [`results.md`](results.md); π(G) is defined by
Theorem R1.

**Evidence.**
- Theoretical: none. For n ≡ 2 (mod 8) the conjecture says nothing about HC(G), which is
  divisible by 4 in any case (Theorem R2, proved here). For n ≡ 6 (mod 8) it is equivalent, by
  Theorem R2, to the statement that HC(G) is divisible by 4.
- Computational: holds for all planar connected cubic bipartite graphs with n ≡ 2 (mod 4) and
  n ≤ 22, which are 18 graphs. For n ≡ 0 (mod 4) both values of π occur among planar graphs.
  The sample is small.

**Known related results.** The Heawood graph (n = 14), which is not planar, also has π = 0
(computed), so planarity is not known to be the right hypothesis. No statement of this kind
was found in the literature search recorded in [`background.md`](background.md).

**Possible approaches.** In the reduction at an edge of a planar graph (Lemma R10), one of
G1, G2 can be drawn in the plane and the other with one crossing, so Lemma R13 alone does not
give an induction inside the class of planar graphs. An attempt through Kasteleyn signs of
perfect matchings was made on 2026-12-02 and did not lead to a proof; no written record of
that attempt was kept, so there is no file for it in `attempts/`.

**Consequences.** If true: for planar connected cubic bipartite graphs with n ≡ 6 (mod 8),
HC(G) is divisible by 4. If false: a planar counterexample with n ≥ 26.

**Status.** See `metadata.yaml` (result `K1`).
