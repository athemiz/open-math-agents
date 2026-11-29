# Congruences at both first crossings of the same triangular target

Write \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\ {\rm prime}}q\) and \(C(x)=T(x)-P(x)\). For positive integer \(t\), let \(B\) be the first integer with \(C(B)\ge T(t)\) and \(p\) the first prime with \(P(p)\ge T(t)\). The two overshoots are \(E_C=C(B)-T(t)\) and \(E_P=P(p)-T(t)\).

**Theorem.** Fix any lower modulus \(M\ge1\) and upper modulus \(N\ge1\) whose odd part is 1 or 3. Prescribe any residues \(r\bmod M\) and \(s\bmod N\). Every sufficiently large interval \([X,3X]\) contains an integer \(t\) at which

\[
 E_C\equiv r\pmod M,\qquad E_P\equiv s\pmod N,\qquad
 0<E_C\ll_M t/\sqrt{\log t},\qquad 0<E_P\ll_N t.
\]

Here \(B\sim t\) and \(p\sim t\sqrt{\log t}\), so both overshoots occupy a fraction \(O_{M,N}(1/\sqrt{\log t})\) of their own jump. In particular, with \(M=N=3\cdot2^j\) for any fixed \(j\ge0\), both true prefix sums can agree with the target modulo \(M\), with both equalities false. This strengthens the earlier comparison that allowed moving the lower endpoint by several integers. The zero overshoot case in the original conjecture remains open. [Earlier shifted comparison](../contagem/TwoCanonicalOvershoots.md) · [Original question](https://mathoverflow.net/questions/212985)

## Long gaps following a specified cumulative prime residue

Fix integers \(M\ge1,\ L\ge2\) and a real \(K>0\). For every sufficiently large \(H\) there are \(L\) consecutive primes, all in the same unit class modulo \(M\), in an interval \((n,n+O_{M,L,K}(\log H)]\) with \(H<n\le2H\). Every internal gap exceeds \(K\log H\).

This is a specialization of the construction of Banks, Freiberg and Maynard. Here are the choices needed to impose the common class and the lower gap bound together. In their Theorem 4.3 fix \(m=L-1\) and a sufficiently large admissible size \(k\) with the divisibility in that theorem. Use the parameters of their Section 6 with size parameter \(H\) and \(y=w=\epsilon\log H,\ x=\epsilon^{-1}\). In the proof of their Lemma 5.2, request \(Mk\) preliminary shift intervals at distinct locations \(\beta_j=2(K+1)j\), so their mutual distances exceed \(K\log H\). Conditions (5.5) and (5.6) hold eventually, as all these parameters are fixed. Each interval contains a prime \(h_j\) in the common class \(A\bmod P_1\), by the prime estimate immediately before the end of that proof. Each belongs to the partially sieved set \(\mathcal N_2\). Every prime factor of any difference of these shifts is at most \(w\), by the same argument as for (5.8). The shifts themselves are primes greater than \(Mk\). [Banks, Freiberg and Maynard, Lemma 5.2 and its proof](https://arxiv.org/pdf/1404.5094#page=19)

Keep \(k\) shifts in one residue class modulo \(M\), available by pigeonhole. This subset is admissible since for any prime \(\ell\le k\) it avoids zero modulo \(\ell\), and larger primes have more than \(k\) residues. Apply the authors' final covering step, Lemma 5.1, **after selection**. The reservoir of primes reserved in their Lemma 5.2 can cover the complement in \(\mathcal N_2\) of any such selected \(k\)-tuple. In particular the discarded preliminary shifts are covered as well. Use the two equal-size partitions and the pre-sieved progression of Theorem 4.3(i), just as in Section 6. That theorem gives a row \(n\in(H,2H]\) containing at least \(L\) primes among the selected translates \(n+h_j\). All intervening primes must be among these translates by the covering. Thus we have \(L\) consecutive primes with the claimed separation. They have a single class modulo \(M\), a unit since the primes exceed \(M\). [Theorem 4.3(i)](https://arxiv.org/pdf/1404.5094#page=10) · [Covering lemma](https://arxiv.org/pdf/1404.5094#page=17) · [Use of the pre-sieved row](https://arxiv.org/pdf/1404.5094#page=23)

Take \(L=M+1\) and \(K=24(M+1)\). If \(q_0,\ldots,q_M\) are the consecutive primes in this chain, \(P(q_i)\) for \(0\le i<M\) runs through every class modulo \(M\), since successive increments represent the same unit. Select a gap \((q,q')\) with \(U=P(q)\equiv-r\bmod M\). It has length greater than \(K\log H\). This step imposes the condition on the **absolute** prime sum \(U\), even though the primes below \(q_0\) were not selected.

## A lower congruence throughout a whole interval of triangular indices

For real \(z\) define \(b(z)=T^{-1}(T(z)+U)\) and \(d(z)=b(z)-z\), using the positive inverse. Restrict \(b(z)\) to \([q+2,q'-2]\). The prime number theorem and partial summation give \(U\sim q^2/(2\log q)\). Throughout this interval \(q'=q+O_{M,K}(\log H)\), \(z\sim q\) and

\[
 d(z)=\frac{2U}{b(z)+z+1}\sim\frac{q}{2\log q},\qquad
 d'(z)=-\frac{d(z)}{b(z)+1/2}\sim-\frac{1}{2\log q}.
\]

As \(b'(z)=1+d'(z)\sim1\), the range of the decreasing displacement contains an interval of length greater than \(4M+2\) for all sufficiently large \(H\). Choose a positive multiple \(h\) of \(2M\) with the entire level \([h-1,h]\) strictly in this range. Denote by \(z_0\) the unique point with \(d(z_0)=h\). The level to its right has length \((2+o(1))\log q\). For every integer \(z_0<t\) strictly inside this level, \(B=t+h=\lceil b(t)\rceil\). Indeed both neighboring integer cuts lie strictly inside the prime gap, with cumulative prime sum \(U\), and they straddle \(T(t)\). Hence

\[
 E_C=ht+T(h)-U=h(t-z_0)>0,\qquad E_C\equiv -U\equiv r\pmod M.
\]

The strong congruence holds at every integer in the level, leaving the entire integer progression available for the upper sum.

## Selecting the genuine upper prime

Put \(I=(z_0+1,z_0+10\sqrt{\log q})\). This interval stays inside the chosen level. A prime \(p\) contributes the real interval \((T^{-1}(P(p)-p),T^{-1}(P(p))]\) of targets with first prime cutoff \(p\). Uniformly near \(I\) the widths of these consecutive intervals are \((1+o(1))\sqrt{\log q}\). This follows by rationalizing the difference of the roots and using \(P(p)\sim p^2/(2\log p)\). Thus \(I\) includes at least two complete adjacent upper intervals.

For \(N=2^a\), \(T(t)\) represents every class even if \(t\) must be even. Indeed \(T(2u)=u(2u+1)\) permutes the classes modulo \(2^a\), since the difference between two outputs equals the difference of the inputs times an odd number. For \(N=3\cdot2^a\), the possible triangular residues modulo 3 are 0 and 1. The upper sums at any two consecutive sufficiently large primes have different residues modulo 3. At least one of the two thus has \(P(p)-s\) triangular modulo 3. The Chinese remainder theorem and the power-of-two result give a class \(t\bmod 2N\) with \(T(t)\equiv P(p)-s\bmod N\). The same conclusion applies when the odd part is 1.

Choose \(t\) in this class strictly below and within \(4N\) of the top of the selected upper interval. Its width eventually exceeds \(4N\). Therefore \(0<E_P=O_N(t)\) and \(E_C=h(t-z_0)=O(t/\sqrt{\log t})\). Finally, taking \(H=6X/5\) puts \(t\sim n\) inside \([X,3X]\), uniformly in the selected row.

## Which upper moduli does the consecutive-pair argument cover?

The odd parts 1 and 3 are precisely those for which at least one of **any two classes separated by a unit** is triangular modulo \(N\). Indeed, for an odd prime \(\ell\ge5\) only \((\ell+1)/2\) classes are triangular, by \(8T(t)+1=(2t+1)^2\). Two distinct missing classes modulo \(\ell\) can be lifted to classes with unit difference modulo \(N\) by choosing different residues at each other prime divisor of \(N\). If \(9\mid N\), the missing residues 2 and 4 modulo 9 also differ by a unit and lift the same way. This identifies the limitation of the two-endpoint argument for other moduli. The actual prime sequence could have further recurrence properties.

At an upper modulus \(5\cdot 2^a\), at least four of the five mod-5 overshoots occur in the short interval \(I\), each with any prescribed residue modulo \(2^a\). In fact the triangular residues modulo 5 are \(S=\{0,1,3\}\). For two consecutive upper prime sums \(v,v'\), the union \((v-S)\cup(v'-S)\) contains at least four classes. It contains all five when \(v'-v\equiv\pm1\bmod5\). The same choice near an upper endpoint gives both small positive errors. This argument does not identify the possibly missing class.

For example, a failure to find a zero residue at upper modulus 5 throughout a full lower level with \(r=0\) forces every upper sum on its complete intervals to lie in \(\{2,4\}\bmod 5\) for large \(t\). Otherwise the triangular residue can be realized strictly below the top in that interval. Consecutive upper sums must therefore alternate between 2 and 4, forcing the intervening upper primes to alternate between 2 and 3 modulo 5 throughout a run of order \(\sqrt{\log t}\). This is a necessary consequence of such a failure.

## Exact integer examples

| \(M,N\) | \(r,s\) | \(t\) | \(B\) | \(p\) | \(E_C\) | \(E_P\) |
|---|---|---:|---:|---:|---:|---:|
| 3, 3 | 0, 0 | 2,010,105 | 2,085,771 | 7,879,307 | 22,002 | 81,300 |
| 16, 16 | 0, 0 | 698,968 | 727,544 | 2,641,027 | 31,216 | 54,592 |
| 48, 48 | 0, 0 | 1,970,150 | 2,044,454 | 7,717,343 | 450,192 | 207,840 |
| 30, 192 | 0, 0 | 1,124,789 | 1,169,069 | 4,322,803 | 55,740 | 987,072 |
| 24, 96 | 7, 35 | 2,063,188 | 2,140,708 | 8,095,253 | 160,783 | 653,699 |

Every row has \(2M\mid B-t\) and \(P(B)\equiv-r\bmod M\). The certificate checks primality of \(p\), compositeness of \(B\), both absolute prime sums and the strict predecessor inequalities. These examples illustrate the resulting conditions. The asymptotic construction uses much longer chains. Run **python -B canonical_examples.py** for independent replay or add **--build 3000000** to regenerate the rows by Eratosthenes sieving. Lean 4.33.1 verifies the triangular increment on a full level, the surjectivity on even triangular inputs modulo powers of two and the adjacent-residue claim modulo 3. [Verifier](canonical_examples.py) · [Exact integers](examples.json) · [Lean arithmetic](FlatResidues.lean)
