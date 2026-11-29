# A repeated pair of squarefree parts forces an eighth-power increase in the cutoff

Suppose \(C(B)=T(t)\) and \(C(B')=T(t')\) are two triangular nonprime prefixes at actual nonprime cutoffs \(36\cdot10^{12}<B<B'\). Suppose \(T(B),T(B')\) have the same squarefree part \(D_B\), and \(T(t),T(t')\) have the same squarefree part \(D_t\). Then **\(B'>B^8\)**. If \(B\le10^{10^{100}}\), then **\(B'>B^{25/2}\)**. The second inequality also holds at any height above the stated starting cutoff whenever at least one of the two parts exceeds 97. The upper prime-prefix condition is optional. [Finite classification used below](README.md)

Write \(A=\log\varepsilon_{D_B}\), \(a=\log\varepsilon_{D_t}\) for the logs of the respective fundamental Pell units. Put \(x=nA,\ y=ma,\ Q=x(x-y)\) at the first hit and use primes on these symbols at the second hit. The squarefree parts \(D_B,D_t\) of a single hit are distinct by the Pell gap. We have \(x>\log(4B)>32\), and

\[
 \frac12-\frac{1}{100x}<Q<\frac12+\frac{5}{3x}.
\]

Indeed, the prime-sum estimates in the sieve proof give \(1/2<x\lambda<x/[2(x-3)]\) for \(\lambda=\frac12\log(T(B)/T(t))\), and \(|Q-x\lambda|\le34x e^{-2x}\). The latter is less than \(1/(100x)\) for \(x\ge32\), using \(e^{2x}>(2x)^6/6!\). The upper bound follows from \(3x/(2(x-3))+1/100\le48/29+1/100<5/3\). [Derivation of the analytic bounds](CrivoDeClasses.md) · [Pell parametrization and same-class exclusion](../familias-globais-novas/DuasClassesQuadradas.md)

Set \(r=x'/x>1\). The determinant \(\Delta=xy'-x'y=rQ-Q'/r\) is an integer multiple of \(Aa\). It is strictly positive. Indeed \(n'>n\), so \(x'-x\ge A>7/4\), since every unit is at least \(3+\sqrt8\). Consequently

\[
 r^2 Q >
 \left(1+\frac{7}{4x}\right)^2
 \left(\frac12-\frac1{100x}\right)
 >\frac12+\frac{5}{3x}\ge Q'.
\]

The middle inequality follows by expanding for \(x\ge32\). We conclude that \(\Delta\ge Aa\). Also \(Q'>0\), hence \(r>Aa/Q\).

If either squarefree part exceeds 97 it is at least 101. The first Pell trace coordinate for that part is an odd integer \(u\) with \(u^2=1+8D v^2\ge809\), hence \(u\ge29\). Its unit \(u+\sqrt{u^2-1}\) exceeds \(e^4\), while the other exceeds \(e^{7/4}\). Thus \(Aa>7\), whereas \(Q<1/2+5/96<14/25\). This gives \(r>25/2\).

For the remaining pairs the finite classification forces \(B>10^{10^{100}}\). In particular \(x>10\,000\) and \(Q<0.5002\). The two first trace coordinates are different since a coordinate \(u\) determines the squarefree part of \((u^2-1)/8\). The smaller unit is at least \(3+\sqrt8\) and the larger is at least \(5+\sqrt{24}\). Their logarithms exceed 1.76 and 2.28, respectively, giving \(Aa>4.0128>8Q\). Thus \(r>8\).

Finally, \(\log B'>x'-7/5\) and \(x>\log(4B)\). Whenever \(r>R\ge2\) it follows that \(\log B'>R\log B\), proving both cutoff inequalities. A single isolated hit in a previously unseen class pair still satisfies all these restrictions.
