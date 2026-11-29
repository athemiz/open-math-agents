# Simultaneous rational approximation of the three endpoints

Let \(P(x)\) sum the primes through \(x\), let \(T(x)=x(x+1)/2\), and write \(T(t)=P(p)=T(B)-P(B)=Y\) at a triple. Put \(\alpha=t+1/2,\ \beta=B+1/2,\ \gamma=p+1/2,\ H=B-t,\ \epsilon=10^{-8}\). At every triple other than 28, for **all** integers \(a,b\) and \(1\le s\le8000\),
\[
 \max\bigl(|\alpha-a\gamma/s|,\ |\beta-b\gamma/s|\bigr)>\epsilon H.
\]
In particular, the two lower cuts cannot both lie close to grid points on the same division of the upper endpoint. The allowable error grows with the gap \(H\). At 28 the exact ratios have \(a=15,b=19,s=23\). [Original problem](https://mathoverflow.net/questions/212985) · [Direction list](directions.json) · [Exact checks](windows.json)

## Consequence for the two genuine prime sums

Put \(A=\gcd(2P(B),2P(p))\). For **every prime power** \(d\mid A\) and every \(1\le s\le8000\), a second hit requires
\[
                       |p-sd|>5\epsilon H>35{,}000 .
\]
Thus if \(m\) is any integer within 35,000 of the terminal prime, every prime power dividing \(\gcd(m,2P(B),2P(p))\) is at most \(m/8001\).

Indeed \(d\mid t(t+1)\) and \(d\mid B(B+1)\), since \(B(B+1)=2P(B)+2P(p)\). Coprimality of consecutive integers gives \(d\mid t+i,\ d\mid B+j\) for some \(i,j\in\{0,1\}\). Write \(t+i=ad,\ B+j=bd\). The previous prime-sum bounds give \(\gamma/\alpha>\sqrt{32}\), \(\alpha/H>58\), and \(B>47{,}175{,}000{,}000{,}000\). Hence \(\beta/\gamma<(59/58)/\sqrt{32}<0.181\). Also \(H=\beta(1-\sqrt{1-K_B})>\beta K_B/2>B/(2\log B)>7\cdot10^{11}\), using \(K_B^{-1}<\log B\) and the monotonicity of \(B/\log B\). If \(|p-sd|\le5\epsilon H\), then \(sd\ge(1-5\epsilon)p\) and both \(a/s,b/s<0.19\). Each approximation error is at most \(1/2+0.19(5\epsilon H+1/2)<\epsilon H\), a contradiction. The same argument works for every divisor \(d\) belonging to a single choice of \(i,j\), including composite divisors with multiple prime factors. [Prime-power selection in Lean](PrimePowerCells.lean) · [Endpoint bounds](../escala-do-complemento/README.md)

The four integers \(\gcd(m,t+i,B+j)\), for \(i,j=0,1\), are pairwise coprime and have product \(\gcd(m,2P(B),2P(p))\). To see the product statement, assign each full prime power of the right side by the two consecutive-factor choices. Conversely each of the four gcds divides both doubled masses. A common prime of two distinct cells would divide consecutive integers.

There is also a statement without any factorization. For integers \(|i|,|j|,|k|\le3000\), let \(d=\gcd(t+i,B+j,p+k)\). Then \((p+k)/d\ge8001\). Otherwise put \(s=(p+k)/d,\ a=(t+i)/d,\ b=(B+j)/d\). Both \(a/s,b/s\) are less than one, and each approximation error is at most \(6001<\epsilon H\).

## Enclosing the two endpoint logs

Assume both approximation errors are at most \(\epsilon H\). Reduce \(a,b,s\) by their common factor. Put \(u=b-a\) and \(\tau=\epsilon/(1-2\epsilon)\). Subtraction gives \(|u\gamma/s-H|\le2\epsilon H\), so \(u>0\). Hence
\[
  |s\alpha/\gamma-a|\le\tau u,\qquad |s\beta/\gamma-b|\le\tau u .
\]
In particular \(a/u\ge(58-\epsilon)/(1+2\epsilon)>57\), and \(s>5a\) follows from \(\gamma/\alpha>\sqrt{32}\) and \(H<\alpha/58\). For the factor of two in the first inequality, the primitive-center estimate gives \((2t+1)/(4H)>29\), hence \(\alpha/H>58\).

Use \(a_\pm=a\pm\tau u,\ b_\pm=b\pm\tau u\). The upper share \(K_p=(8P(p)+1)/(2p+1)^2\) lies in \([(a_-/s)^2,(a_+/s)^2]\). The lower share \(K_B=8P(B)/(2B+1)^2\) lies in \([1-(a_+/b_-)^2,1-(a_-/b_+)^2]\). The exact relation between the logs gives
\[
 \log(s/b_+)<\log p-\log B<\log(s/b_-)+10^{-13}.
\]
These constraints hold at the actual endpoints even when none of the central ratios is rational with small denominator.

For either share interval \([K_-,K_+]\), the existing bounds enclose \(w=\log x\) between \(1/K_++0.49\) and \(1/K_-+0.521\), subject to the previously verified lower endpoint. The verifier then inverts the decreasing function \(F(w)=\sum_{j=0}^{11}j!/(2^jw^{j+1})\) around the midpoint of the share interval, with its rigorous model error increased by half the interval width. For fixed \(a,u\), the enclosure for \(\log B\) and the log difference first restrict the possible integers \(s\). Specifically if \(l\le\log p\le r\), then \(a_-\sqrt{l-0.521}<s<a_+\sqrt{r-0.49}\). Iterating these bounds only discards impossible integers. A second inversion at each remaining \(s\) tests the full log difference. [Implementation](grid_directions.py) · [Source inequalities and rational error bounds](../escala-do-complemento/README.md)

## The six remaining intervals

The first enumeration starts with 21,658 pairs \((a,u)\) and tests 18,757 primitive choices for the denominator after the coarse bounds. Six directions survive the analytic comparison. For each, intersect the direct interval for \(\log B\) with the one obtained from \(\log p\) and the log difference. Exponentiate with outward rational bounds. The two integer scans cover **every nonprime cutoff** in the resulting interval, including cutoffs between the grid points. One uses rank blocks, the other steps through prime gaps. Endpoint prime sums were recomputed by Deléglise–Rivat. Each scanner also recovers the known pair \((B,t)=(9,7)\) in a separate exhaustive control. [Window verifier](check_windows.py) · [Rank scanner](../contraexemplo/README.md) · [Prime-gap scanner](../../distancias_em_lacunas.c)

| \(a,b,s\) | Integer positions checked | Lower triangular sums |
|---|---:|---:|
| 453, 460, 2675 | 1,562,383,651 | 0 |
| 700, 711, 4101 | 1,693,705,989 | 0 |
| 996, 1012, 5775 | 1,179,307,879 | 0 |
| 1185, 1204, 6877 | 1,216,763,269 | 0 |
| 1211, 1230, 7100 | 1,738,855,685 | 0 |
| 1304, 1325, 7552 | 902,702,767 | 0 |

The six disjoint windows cover 8,293,719,240 positions. A reverse enumeration starts from 5,955,980 pairs of denominator and numerator, reconstructs the other numerator by integer square roots, and gives exactly the same six directions. Its independently enclosed integer intervals are all contained in the scanned windows. The continuous common-value frontier is recorded separately. [Full window bounds and anchor sums](windows.json) · [Reverse audit](auditoria/README.md) · [Continuous frontier](../cruzamentos-triangulares-primos/README.md)

To reproduce, run the commands below in this directory. The second command takes optional paths for the native scanners, their dependency directory and the primesum executable.

~~~text
python -B grid_directions.py 8000 1/100000000 --check directions.json
python -B check_windows.py directions.json --check windows.json
~~~
