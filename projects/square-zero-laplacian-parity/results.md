# Results

Precise statements of the results of this project. Each result has an HTML anchor
(`<a id="r1"></a>`) that matches its `statement_ref` in `metadata.yaml` and follows the structure of
[`templates/theorem.md`](../../templates/theorem.md).

The status of each result is recorded in `metadata.yaml`; do not duplicate it here in a
way that could drift. Distinguish explicitly between:

- statements proved here (with proof in `proof.md`),
- statements quoted from the literature (with citation),
- statements that are formally verified (with Lean declaration, see `verification.md`).

Both results below have written proofs that the researcher has not yet checked in full. R1 is
formally verified in Lean, by a proof that differs from the written one in some steps
([`proof.md`](proof.md)). R2 is a proof draft, not an established theorem.

<a id="r1"></a>
## Theorem R1: Hamiltonian paths in graphs with L² ≡ 0 (mod 2)

**Statement.** Let G be a simple graph on K ≥ 5 vertices with Laplacian L = D − A, and suppose
L² ≡ 0 (mod 2). Then for any two distinct vertices u, v the number of Hamiltonian paths of G
from u to v is even.

**Assumptions.** None beyond the hypotheses. (The written proof has not been checked in full by the
researcher.)

**Attribution.** Original to the project `hypercube-gray-codes` ("Theorem T" of its attempt
record of 2026-12-08). Statement and proof by an AI system; the improved degree bound and the
argument for the case of rank 3 on 6 vertices are the researcher's
([`ai-contributions.md`](ai-contributions.md)). The case in which all vertices other than u and v
have odd degree is classical; for other graphs no earlier statement was found, in a search that did not
include MathSciNet, but the statement can be derived from a published identity by about one page of
linear algebra ([`background.md`](background.md)).

**Proof.** See [proof.md](proof.md#proof-of-r1); a second, shorter proof from a published identity is in
[proof.md](proof.md#alternative-proof-of-r1).

**Formal verification.** Formally verified in Lean as
`Research.Projects.SquareZeroLaplacianParity.even_card_hamiltonian_paths`; the researcher
reviewed the statement on 2027-01-01 ([`verification.md`](verification.md)).

**Correspondence of the formal statement.** See the verification report in
[`verification.md`](verification.md). No differences from the statement above.

**Dependencies.** The matrix-tree theorem over F_2. No other result.

**Remarks.**
- The bound K ≥ 5 is needed: the single edge (K = 2) and the 4-cycle (K = 4) satisfy the
  hypothesis and have Ham(u, v) = 1 for adjacent u, v.
- For K odd the proof shows more: the reduced count of step (iv) is empty, because the
  all-ones vector is not in the image of L.
- When every vertex other than u and v has odd degree, the conclusion holds for every graph,
  without the hypothesis on L, by classical parity theorems
  ([`background.md`](background.md)). R1 concerns graphs that may have vertices of even
  degree.
- Examples. Every Cayley graph Cay(Z_2^k, S) satisfies A² ≡ |S| I (mod 2), hence L² ≡ 0: for
  x ≠ y the walks x, x + s, y of length 2 come in pairs (s, t), (t, s) with s + t = x + y.
  The odd parts of the quotients of the hypercube by freely acting subgroups of its
  automorphism group also satisfy the hypothesis (point 10 of the attempt record cited in
  `problem.md`). For hypercubes and for Cayley graphs of Z_2^k, k ≥ 3, the conclusion already follows
  from published results ([`background.md`](background.md)).
- The statement is specific to F_2: its analogue for symmetric matrices of square zero over GF(4) is
  false ([`background.md`](background.md)).

<a id="r2"></a>
## Proposition R2: low rank over F_2

**Statement.** Let E be a symmetric K × K matrix over F_2 of rank ρ, and let G be the simple
graph on {1, …, K} in which i ≠ j are adjacent when E_ij = 1. If K − 2 ≥ 2ρ, then for any two
distinct vertices u, v the number of Hamiltonian paths of G from u to v is even.

**Assumptions.** None beyond the hypotheses. The proof quotes the Amitsur–Levitzki theorem.
(Proof draft; not checked by the researcher.)

**Attribution.** Known. Found in the project `hypercube-gray-codes` ("Lemma A" of the same
attempt record; statement and proof by an AI system) and later located in the literature: the
corresponding statement for Hamiltonian cycles is in the encyclopedia article "Hamiltonian cycle
polynomial", and it follows from a determinant identity in arXiv:1710.01783
([`background.md`](background.md)).

**Proof.** See [proof.md](proof.md#proof-of-r2).

**Formal verification.** Not formalized.

**Correspondence of the formal statement.** Not applicable yet.

**Dependencies.** The Amitsur–Levitzki theorem (Amitsur and Levitzki 1950).

**Remarks.** R2 does not assume E² = 0 and R1 does not assume low rank: for L² ≡ 0 the rank is
at most K/2, and R2 covers rank at most (K − 2)/2. Odd counts occur for K − 2 = 2ρ − 1 in
samples with ρ = 2, 3, 4.
