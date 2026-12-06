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

- [`HaanpaaOstergard2014`] (Math. Comp. 83 (2014) 979–995) computed a(6) by dynamic
  programming with the automorphism group of the graph. Their abstract (read 2026-12-05; the
  full text was not read) gives 35 838 213 722 570 883 870 720 Hamiltonian cycles of the
  6-cube and 777 739 016 577 752 714 equivalence classes, "obtained via a classification",
  the values recorded in A066037 and A159344. Whether the paper reports the classes by the
  order of their automorphism group, which would allow a comparison with R2 and R4 for n = 6,
  could not be checked.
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
| 2026-12-05 | Web search (standard mode) | Gregor Merino Mütze "rotation" Gray codes hypercube symmetric Hamilton cycles arXiv 2205.08126 | arXiv:2205.08126; section 3 of the PDF re-read: Lemma 3.2 and Theorem 3.8 as in item 4 (adopted in R1, part 4). |
| 2026-12-05 | Web search (standard mode) | Haanpää Östergård "Counting Hamiltonian cycles in bipartite graphs" Mathematics of Computation hypercube | Abstract and metadata of [`HaanpaaOstergard2014`] (via unpaywall.org); arXiv:2610.11941 checked again: asymptotic bounds only, no value or residue for n = 7. |
| 2026-12-06 | Web search (standard mode); publisher page | Gregor Merino Mütze "Hamilton compression" hypercube Annals of Combinatorics | Journal version: Ann. Comb. 28 (2024), no. 2, 379–437, doi 10.1007/s00026-023-00674-y (Springer page; Lemma 3.2 as in arXiv v2). |
| 2026-12-06 | Web search (standard mode); ams.org | Haanpää Östergård "Counting Hamiltonian cycles in bipartite graphs" Mathematics of Computation 2014 pdf | Full text not obtained by the system (proxy 403 in the container; bot check from the researcher's computer). |
| 2026-12-06 | Full text of [`HaanpaaOstergard2014`] (PDF provided by the researcher; not committed) | — | R1 parts 1–2 and R6 known; R2, R4 known for n = 6; see the paragraph below. |

**Haanpää and Östergård, full text (read 2026-12-06, copy provided by the researcher).**
Section 3.2 classifies the Hamiltonian cycles of Q_6 with nontrivial automorphisms. It
contains: Lemma 1 / Corollary 1 (the automorphism group of a Hamiltonian cycle is a subgroup
of the dihedral group of the cycle, hence a 2-group); Lemma 2 (for n > 2 no involution fixing a
vertex is an automorphism of a Hamiltonian cycle; same argument as our Lemma Q0); Lemma 3 (an
involution of a Hamiltonian cycle that rotates it by 2^(n−1) cannot complement an odd number of
coordinates: the bipartition argument of our zero-count lemma, for order 2); Lemma 5 /
Corollary 3 (orders at most 2^(1+log₂ n) and 2^(2+log₂ n)); Lemma 6 (automorphisms preserve
the two perfect matchings of the cycle); Table 4 (n = 6: orbits with automorphism group of order
2, 4, 8, 16: 7001923981, 220165, 568, 20; with reflections 4369328232, 195606, 494, 20); eq. (8)
and the following lines (orbits with trivial group 777739009575607980, total
777739016577752714); Table 5 (directed cycles). It states that n < 6 was processed in the same
way but tabulates no numbers for n < 6, does not treat n = 7, and states no divisibility of
a(n). Consequences: R1 parts 1 and 2 and R6 are known (see `results.md`); R2 and R4 are known
for n = 6.

**Limits of the search.** Web searches and OEIS, and the full text of Haanpää–Östergård;
MathSciNet and zbMATH were not consulted, and the Mütze survey was not read. Theorem R1 is
an elementary consequence of item 4 and the orbit–stabilizer theorem, and may be known to
specialists. An assessment by a specialist in Gray codes is needed before any claim of novelty.

## Attribution notes

- The rotation bound of R1, part 2 is due, in a sharper form, to [`GregorMerinoMutze2022`].
- The method, the programs and the texts were produced with an AI system; see
  [`ai-contributions.md`](ai-contributions.md).
