# Three necessary rank restrictions at the same coincidence

Suppose a triple beyond 28 has \(i\) prime summands, \(t\) integer summands and \(j\) nonprime summands. Define \(\delta=t-j,\ d=2\delta+1,\ L=\log B\), where \(B\) is the final nonprime. The primitive differences from the empty prefixes and from 28, and the already studied odd numerator, are
\[
 g_0=\gcd(i,j,\delta),\quad g_1=\gcd(i-5,j-5,\delta-2),\quad
 g_*=\gcd(i,j,d),\qquad n_0=\delta/g_0,\quad n_1=(\delta-2)/g_1,\quad u=d/g_* .
\]
Without an upper cutoff on the sum,
\[
 n_0n_1>\frac{B}{8.28L^{3/2}},\qquad
 n_0n_1u>\frac{B^2}{20L^3}.
\]
In particular **at least one of the two primitive differences exceeds 178,000, and at least one of \(n_0,n_1,u\) exceeds 15,000,000**. The quantities that satisfy these bounds may vary from one candidate to another. [Finite result for each difference separately](DoublyExponential.md) · [Odd rank numerator](../ranks/PrimitiveDeterminant.md)

The first determinant uses just the prime count and the difference of the other two counts. It gives
\[
 g_0g_1\mid\delta(i-5)-i(\delta-2)=2i-5\delta.
\]
For the second determinant use the rows \((i,j,\delta)\), \((i-5,j-5,\delta-2)\), and \((2i,2j,2\delta+1)\). Each row is divisible by its respective gcd. Subtract twice the first row from the third to find the determinant \(5(j-i)\). Consequently \(g_0g_1g_*\mid 5(j-i)\). In fact all three gcds divide \(j-i\). The first is coprime to each of the others, since a common factor would divide both 2 and 5, or both \(\delta\) and \(2\delta+1\), respectively. The last two gcds have common divisor either 1 or 5. Unless \(i\equiv j\equiv0,\ \delta\equiv2\bmod5\), their product with \(g_0\) therefore divides \(j-i\) itself. [Lean verification of the two integer determinants](AnchorDivisibility.lean)

To put sizes on the determinants let \(p\) be the last prime, \(\ell=\log p\), and \(x=t+1/2\). Then
\[
 x/B>1-\frac{1}{2L}-\frac{1}{2L^2},\quad
 j/B<1-\frac1L-\frac1{L^2},\quad 1/B<1/(200L^2).
\]
It follows that \(\delta-2>B/(2L)\) and \(d>B/L\). At the upper cutoff \(p/B<\sqrt\ell\), \(\ell>L>31\), and \(i/p<(1+1/\ell+2.3/\ell^2)/\ell\). Hence \(i<1.035B/\sqrt L\). Both determinants are positive since \(i/d>5.27\) and \(j/i>5\). Thus \(g_0g_1\le2i-5\delta<2.07B/\sqrt L\), and \(g_0g_1g_*<5B\). Substitution proves the two displayed bounds. Outside the exceptional residue class, the second bound improves to \(B^2/(4L^3)\). [Explicit inequalities for the true ranks](../ranks/ThreeRankProduct.md)

The continuous search implies \(B>47{,}700{,}000{,}000{,}000\). The functions \(B/L^{3/2}\) and \(B^2/L^3\) increase on this range. At that lower cutoff \(L<32\), giving the two integer thresholds above by squaring or cubing. Asymptotically the prime number theorem gives \(\delta\sim B/(2L),\ i\sim B/\sqrt L,\ j\sim B\). The same determinant argument therefore gives \(n_0n_1\ge(1/8-o(1))B/L^{3/2}\). [Last verified nonprime anchor](../cruzamentos-triangulares-primos/Range2684.md) · [Lean checks of the numerical thresholds](AnchorDivisibility.lean)
