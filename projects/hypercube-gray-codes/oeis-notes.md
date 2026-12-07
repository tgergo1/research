# Draft OEIS submission notes (`hypercube-gray-codes`, 2026-12-06)

> **Important (`AGENTS.md` §6).** These notes are local drafts prepared for the researcher's
> manual inspection and optional submission after reviewing [`proof.md`](proof.md) and
> [`verification.md`](verification.md). No external submission has been made.

---

## 1. OEIS A066037 — Number of undirected Hamiltonian cycles in the $n$-cube $Q_n$

**Target field:** `FORMULA` / `COMMENTS`

**Universal divisibility theorem (`R1`, parts 3–4, formally proved in Lean 4):**
- For all $n \ge 3$, $2^{n - \lceil \log_2 n \rceil - 1} \, n! \mid a(n)$ (and for all $n \ge 2$,
  $2^{n - \lfloor \log_2 n \rfloor - 2} \, n! \mid a(n)$), improving the existing OEIS formula
  "$a(n)$ is divisible by $n!/2$ for $n > 2$" by a factor of $2^{n - \lceil \log_2 n \rceil}$:
  - $n = 3$: $2^0 \cdot 3! = 6 \mid 6$;
  - $n = 4$: $2^1 \cdot 4! = 48 \mid 1344$ ($1344 = 28 \cdot 48$);
  - $n = 5$: $2^1 \cdot 5! = 240 \mid 906{,}545{,}760$ ($= 3{,}777{,}274 \cdot 240$);
  - $n = 6$: $2^2 \cdot 6! = 2880 \mid 35{,}838{,}213{,}722{,}570{,}883{,}870{,}720$;
  - $n = 7$: $2^3 \cdot 7! = 8! = 40{,}320 \mid a(7)$;
  - $n = 8$: $2^4 \cdot 8! = 645{,}120 \mid a(8)$;
  - $n = 9$: $2^4 \cdot 9! = 5{,}806{,}080 \mid a(9)$;
  - $n = 10$: $2^5 \cdot 10! = 116{,}121{,}600 \mid a(10)$.

**Exact computational divisibilities for $a(7)$, $a(8)$, $a(9)$, and $a(10)$ (`R5`, `R9(1)`, `R11`, `R14`):**
- $n = 7$: From exact enumeration of all $B_7$-orbits of Hamiltonian cycles of $Q_7$ with stabilizer
  order $16$, $8$, and $4$ ($1{,}326$, $4{,}166{,}525$, and $5{,}524{,}199{,}587{,}634$ orbits),
  $$8 \cdot 8! = 322{,}560 \mid a(7), \qquad \frac{a(7)}{8!} \equiv 8 \, O_2(7) \pmod{16}.$$
- $n = 8$: From triple-verified enumeration of all $B_8$-orbits with maximum stabilizer order $16$
  ($O_{16}(8) = 22{,}122{,}320 = 16 \cdot 1{,}382{,}645$),
  $$32 \cdot 8! = 1{,}290{,}240 \mid a(8), \qquad \frac{a(8)}{16 \cdot 8!} \equiv 2 \, O_8^{D_4}(8) \pmod{4}.$$
- $n = 9$: From triple-verified enumeration of all $B_9$-orbits with maximum stabilizer order $32$
  ($O_{32}(9) = 36{,}777{,}920 = 64 \cdot 574{,}655$),
  $$32 \cdot 9! = 11{,}612{,}160 \mid a(9), \qquad \frac{a(9)}{16 \cdot 9!} \equiv 2 \, O_{16}^{D_8}(9) \pmod{4}.$$
- $n = 10$: From dual-verified enumeration of all $B_{10}$-orbits with maximum stabilizer order $32$
  ($O_{32}(10) = 186{,}477{,}274{,}069{,}155{,}456 = 128 \cdot 1{,}456{,}853{,}703{,}665{,}277$),
  $$64 \cdot 10! = 232{,}243{,}200 \mid a(10), \qquad \frac{a(10)}{32 \cdot 10!} \equiv 2 \, O_{16}(10) \pmod{4}.$$

**Draft OEIS `FORMULA` line (concise OEIS style):**
```text
For n >= 3, 2^(n - ceiling(log_2(n)) - 1) * n! divides a(n) (since every stabilizer in Aut(Q_n) of order 2^n * n! has order dividing 2^(ceiling(log_2(n)) + 1)). Moreover, 8 * 8! = 322560 divides a(7), 32 * 8! = 1290240 divides a(8), 32 * 9! = 11612160 divides a(9), and 64 * 10! = 232243200 divides a(10).
```

**Statistical magnitude note (for `COMMENTS`, clearly labeled as Monte Carlo estimate, not exact):**
- Calibrated Warnsdorff sequential importance sampling ($5 \times 10^6$ trials, calibrated within
  $0.08\sigma$ of exact $a(6)$) estimates $a(7) \approx (1.652 \pm 0.026) \times 10^{53}$
  ($\log_{10} a(7) \approx 53.218 \pm 0.007$).

---

## 2. OEIS A091302 — $a(n) = \mathrm{A066037}(n) / (n!/2)$ (or normalized cyclic Gray codes)

**Target field:** `FORMULA` / `COMMENTS`

> *Verify exact indexing/definition of `A091302` on oeis.org before submitting (`A091302(n)` counts
> directed Hamiltonian cycles of $Q_n$ modulo coordinate permutations and starting vertex, i.e.,
> $2 \cdot \mathrm{A066037}(n) / n!$ or $\mathrm{A066037}(n) / (n!/2)$).*

**Draft OEIS `FORMULA` line:**
```text
For n >= 3, 2^(n - ceiling(log_2(n))) divides a(n). In particular, 2^7 = 128 divides a(7), 2^6 = 64 divides a(8), 2^6 = 64 divides a(9), and 2^7 = 128 divides a(10).
```

---

## 3. OEIS A159344 — Equivalence classes ($B_n$-orbits) of undirected Hamiltonian cycles of $Q_n$

**Target field:** `COMMENTS`

**Exact stabilizer-order refinements of $Q_7$, $Q_8$, and $Q_9$ (`R2`, `R4`, `R8`):**
- Known total for $n = 6$ (Haanpää and Östergård, *Math. Comp.* **83** (2014), 979–995, Table 4 & p. 992,
  independently reproduced via quotient counts and Burnside's lemma):
  $$\mathrm{A159344}(6) = 777{,}739{,}016{,}577{,}752{,}714 = 777{,}739{,}009{,}575{,}607{,}980_{|\mathrm{Stab}|=1} + 7{,}001{,}923{,}981_{|\mathrm{Stab}|=2} + 220{,}165_{|\mathrm{Stab}|=4} + 568_{|\mathrm{Stab}|=8} + 20_{|\mathrm{Stab}|=16}.$$
- New exact high-symmetry orbit counts for $n = 7, 8, 9$:
  - $n = 7$ ($\max |\mathrm{Stab}| = 16$, all dihedral $D_8$): $O_{16}(7) = 1{,}326$,
    $O_8(7) = 4{,}166{,}525$ ($326{,}191$ cyclic $C_8$, $3{,}840{,}334$ dihedral $D_4$),
    $O_4(7) = 5{,}524{,}199{,}587{,}634$.
  - $n = 8$ ($\max |\mathrm{Stab}| = 16$, all dihedral $D_8$): $O_{16}(8) = 22{,}122{,}320$,
    $O_8^{C_8}(8) = 88{,}261{,}561{,}764{,}984$.
  - $n = 9$ ($\max |\mathrm{Stab}| = 32$, all dihedral $D_{16}$): $O_{32}(9) = 36{,}777{,}920$,
    $O_{16}^{C_{16}}(9) = 4{,}114{,}368{,}379{,}228{,}704$.
  - $n = 10$ ($\max |\mathrm{Stab}| = 32$, all dihedral $D_{16}$): $O_{32}(10) = 186{,}477{,}274{,}069{,}155{,}456$.
- Calibrated Monte Carlo estimates for $n = 7$ (`sis_q7.c`, `sis_q7_inv.c`):
  $O_2(7) \approx (4.390 \pm 0.019) \times 10^{24}$ and
  $\mathrm{A159344}(7) \approx O_1(7) \approx (2.561 \pm 0.040) \times 10^{47}$.

**Draft OEIS `COMMENTS` block:**
```text
For n = 7, the numbers of equivalence classes with automorphism stabilizer of order 16, 8, and 4 are 1326, 4166525, and 5524199587634 (maximum stabilizer order 16). For n = 8 (maximum stabilizer order 16), there are 22122320 classes with |Stab| = 16 and 88261561764984 classes with cyclic stabilizer of order 8. For n = 9 (maximum stabilizer order 32), there are 36777920 classes with |Stab| = 32 and 4114368379228704 classes with cyclic stabilizer of order 16. For n = 10 (maximum stabilizer order 32), there are 186477274069155456 classes with |Stab| = 32.
```

---

## 4. OEIS A091299, A284673, A003043, A342631, and A006070 — Hamiltonian paths in $Q_n$

**Target field:** `COMMENTS` / `FORMULA` / `CROSSREFS`

**Exact symmetry-orbit divisibility, $Q_6$ reversible path orbits, and reflection bijection (`R12`, `R15`, `R16`, `R17`):**
- Every undirected Hamiltonian path $P$ of $Q_n$ ($n \ge 1$) has hyperoctahedral stabilizer
  $|\operatorname{Stab}_{B_n}(P)| \mid 2$, and every non-identity stabilizer element is a reversing
  reflection involution of signed cycle type $(1^+)^{n-1-2c}(1^-)(2^+)^c$ ($0 \le c \le \lfloor (n-1)/2 \rfloor$).
  Writing $P_1(n)$ and $P_2(n)$ for the numbers of rigid ($|\operatorname{Stab}| = 1$) and
  reversible ($|\operatorname{Stab}| = 2$) $B_n$-orbits of undirected Hamiltonian paths, and
  $P(n) = P_1(n) + P_2(n)$:
  - Universal orbit-stabilizer formulas and divisibilities for all $n \ge 1$:
    $$\mathrm{A284673}(n) = 2^{n-1} n! \bigl(P_2(n) + 2\,P_1(n)\bigr), \qquad
      \mathrm{A091299}(n) = 2^n n! \bigl(P_2(n) + 2\,P_1(n)\bigr),$$
    whence $2^{n-1} n! \mid \mathrm{A284673}(n)$, $2^n n! \mid \mathrm{A091299}(n)$,
    $n! \mid \mathrm{A003043}(n)$ (with $\mathrm{A342631}(n) = \mathrm{A003043}(n)/n! = P_2(n) + 2\,P_1(n)$),
    and (for $n \ge 3$) $2^n n! \mid \mathrm{A006070}(n)$, with
    $2^n n! \mid \mathrm{A284673}(n) \iff 2^{n+1} n! \mid \mathrm{A091299}(n) \iff 2 \mid \mathrm{A342631}(n) \iff P_2(n)$ is even.
  - Exact recursive Burnside formula (`R15`):
    $$P_2(n) = \mathrm{A342631}(n - 1) + \sum_{c = 1}^{\lfloor (n-1)/2 \rfloor}
      \frac{2\,\operatorname{Fix}_{\mathcal{P}(Q_n)}((1^+)^{n-1-2c}(1^-)(2^+)^c)}{2^n (n - 1 - 2c)!\, c!}.$$
  - Exact computed values (`R16`):
    - $P_2(1..6) = 1,\, 1,\, 3,\, 24,\, 11{,}854,\, 28{,}739{,}648{,}360$;
    - $P_1(1..5) = 0,\, 0,\, 0,\, 107,\, 24{,}408{,}091$;
    - $P(1..5) = 1,\, 1,\, 3,\, 131,\, 24{,}419{,}945$.
  - For $n = 6$, $P_2(6) = 28{,}739{,}648{,}360 = 48{,}828{,}036 + 4{,}140{,}655{,}968 + 24{,}550{,}164{,}356 = 8 \cdot 3{,}592{,}456{,}045$ is **even**, yielding (`R17`):
    - $2^6 \cdot 6! = 46{,}080 = 2^{10} \cdot 45 \mid \mathrm{A284673}(6)$;
    - $2^7 \cdot 6! = 92{,}160 = 2^{11} \cdot 45 \mid \mathrm{A091299}(6)$ and $92{,}160 \mid \mathrm{A006070}(6)$;
    - $2 \mid \mathrm{A342631}(6)$ ($1{,}440 \mid \mathrm{A003043}(6)$);
    - $2^{10} \mid |\operatorname{Fix}_{\mathcal{H}(Q_7)}((1^+)^6(1^-))|$ (and $2^{11}$ divides it iff $P_1(6)$ is even).
- Exact structural link to $Q_{n+1}$ reflection cycles (`R9(2)`, `R12(2)`, `R15(5)`):
  - Every Hamiltonian cycle of $Q_{n+1}$ fixed by the coordinate-reflection involution
    $g : (x_0, \dots, x_{n-1}, x_n) \mapsto (x_0, \dots, x_{n-1}, 1 - x_n)$ projects bijectively to an
    undirected Hamiltonian path of $Q_n$:
    $$F_{\mathrm{refl}}((1^+)^n(1^-)) = \mathrm{A284673}(n) = \tfrac{1}{2}\,\mathrm{A091299}(n) = 2^{n-1} n (n - 1) \, h_{0 \to 1 \to 3}(Q_n) \quad (n \ge 2),$$
    with calibrated SIS estimates $\mathrm{A091299}(6) \approx (2.409 \pm 0.022) \times 10^{25}$ and
    $\mathrm{A284673}(6) \approx (1.204 \pm 0.011) \times 10^{25}$.

**Draft OEIS `COMMENTS` block (`A091299` / `A284673` / `A342631`):**
```text
Every undirected Hamiltonian path of Q_n has hyperoctahedral stabilizer of order 1 or 2, so 2^(n-1)*n! divides A284673(n) and 2^n*n! divides A091299(n) for all n >= 1 (and 2^n*n! divides A006070(n) for n >= 3). Furthermore, A342631(n) = P_2(n) + 2*P_1(n), where P_2(n) is the number of B_n-orbits of symmetric (reversible) undirected paths and P_1(n) is the number of rigid orbits; thus A342631(n) has the same parity as P_2(n). For n = 1..6, P_2(n) = 1, 1, 3, 24, 11854, 28739648360; since P_2(6) is even, 2^6*6! = 46080 divides A284673(6), 2^7*6! = 92160 divides A091299(6) and A006070(6), and 2 divides A342631(6). For n = 1..5, the total numbers P(n) = P_1(n) + P_2(n) of B_n-orbits of undirected Hamiltonian paths are 1, 1, 3, 131, 24419945.
```
