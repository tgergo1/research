# Background and known results

## Known results

The following statements are known and are not results of this project.

1. **Numbers of Hamiltonian cycles of Q_n.** a(n) = 1, 1, 6, 1344, 906545760,
   35838213722570883870720 for n = 1, …, 6 (OEIS A066037, read on 2026-12-05). The value for
   n = 6 is credited there to Haanpää and Östergård (2012), correcting an earlier value of
   Deza and Shklyar. A066037 records that a(n) is a multiple of n!/2 (from the free action of
   the coordinate permutations on the directed cycles from 0). No value or residue for n = 7
   is given. *Quoted from OEIS.*
2. **Up to automorphism.** The numbers of orbits of B_n on Hamiltonian cycles are 1, 1, 1, 9,
   237675, 777739016577752714 for n = 1, …, 6 (OEIS A159344, read on 2026-12-05); n = 7 is
   not given. A091302 is a(n)/(n!/2). *Quoted from OEIS.*
3. **Automorphisms of Q_n.** Aut(Q_n) is the semidirect product of the translations
   Z_2^n and the coordinate permutations S_n, of order 2^n n!. *Standard; stated in this form
   in [`GregorMerinoMutze2022`], section 3, as read on 2026-12-05.*
4. **Rotational symmetry of Gray codes.** [`GregorMerinoMutze2022`] call a Hamiltonian cycle
   of a graph k-symmetric when the rotation of the cycle by N/k positions is induced by an
   automorphism, and define the Hamilton compression as the largest such k. For the
   hypercube: Lemma 3.2, a k-symmetric Hamiltonian cycle of Q_n (n ≥ 3) has k = 2^i < 2n;
   Theorem 3.8, the Hamilton compression of Q_n is 2^⌈log₂ n⌉ for n ≥ 3. *Quoted from the
   arXiv version, read through an AI summary of the PDF on 2026-12-05; the proofs were not
   read.* Theorem R1, part 2, proves a weaker form of Lemma 3.2 independently.
5. **Asymptotics.** [`PerezhoginPotapov2026`] give the asymptotics of the logarithm of the
   number of cycle decompositions of Q_n and a lower bound for the logarithm of a(n). *Quoted
   from the abstract.* Nothing about residues.

## Related work

- Haanpää and Östergård, "Counting Hamiltonian cycles in bipartite graphs", Math. Comp.
  (2014), computed a(6). *Seen only as a search result (DOI 10.1090/S0025-5718-2013-02741-X in
  a link); not read, so not in `references.bib`.* Whether they use or report stabilizers was
  not checked.
- Chebiryak and Kroening, "Towards a classification of Hamiltonian cycles in the 6-cube",
  ETH Zürich technical report (2008): classify cycles by their change sequences, a coarser
  equivalence than B_n; no counts by stabilizer (read through an AI summary on 2026-12-05).

## Literature search record

| Date | Source | Query | Outcome |
|---|---|---|---|
| 2026-12-05 | Web search (standard mode) | number of Hamiltonian cycles hypercube Q7 seven-dimensional cube unknown estimate OEIS A066037 | A066037, A159344, A091302, arXiv:2610.11941, arXiv:1003.4391. No value or residue of a(7). |
| 2026-12-05 | Web search (extended mode) | number of cyclic Gray codes 7 bits unknown "7-cube" Hamiltonian cycles count estimate symmetric antipodal Gray codes enumeration | Haanpää–Östergård (2014), Chebiryak–Kroening (2008), Gregor–Mütze surveys; nothing on residues or stabilizers. |
| 2026-12-05 | Web search (standard mode) | symmetric Gray codes hypercube automorphism group of a Hamiltonian cycle stabilizer order "Gray code" symmetry group dihedral 7-cube | [`GregorMerinoMutze2022`] and the Mütze survey on combinatorial Gray codes (not read). |
| 2026-12-05 | OEIS A066037, A159344, A091302 (read) | — | Only the divisibility by n!/2; no value for n = 7. |
| 2026-12-05 | arXiv:2205.08126, arXiv:2610.11941, arXiv:1003.4391 (abstracts; the relevant section of 2205.08126) | — | Rotational symmetry bounded as in item 4; no counting by stabilizer, no residues of a(n). |

**Limits of the search.** Web searches and OEIS only; MathSciNet and zbMATH were not
consulted, and the Haanpää–Östergård paper and the Mütze survey were not read. Theorem R1 is
an elementary consequence of item 4 and the orbit–stabilizer theorem, and may be known to
specialists. An assessment by a specialist in Gray codes is needed before any claim of novelty.

## Attribution notes

- The rotation bound of R1, part 2 is due, in a sharper form, to [`GregorMerinoMutze2022`].
- The method, the programs and the texts were produced with an AI system; see
  [`ai-contributions.md`](ai-contributions.md).
