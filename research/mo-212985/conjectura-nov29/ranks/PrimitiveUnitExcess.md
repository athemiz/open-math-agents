# A doubly exponential exclusion when the rank excess divides both counts

At a triple let \(i,j,t\) be the prime, nonprime and triangular ranks, and put \(d=2t+1-2j\). At 28, \(d=i=j=5\). **If a second triple has \(d\mid i\) and \(d\mid j\), its last nonprime cutoff must exceed \(\exp(\exp(1024))\).** This conclusion covers a restricted family at heights far beyond the continuous search. The proof uses unconditional explicit upper and lower bounds for prime counts and prime sums.

For a prospective second triple, \(d>0\). Write \(m=i/d\), \(n=j/d\), and \(K=n-m^2\). The rank product bound gives \(K\ge1\) and \(n<(16/15)m^2\). The direction bound gives \(m\ge6\). Below we exclude every integer \(1\le K\le512\), at every height. [Rank product](ThreeRankProduct.md) · [Directions of the three ranks](ThreeRankDirections.md)

## A necessary inequality involving only integers and a logarithm

Write \(b,q\) for the last nonprime and prime, \(L=\log b\), \(\ell=\log q\), \(x=(2t+1)/2\), \(V=x^2/i^2\), and \(z=x/b\). Since \((2t+1)/j=2+1/n\), the lower rank estimate gives
\[
             n+9/4+1/L<L<n+9/4+2/L .
\]
In particular \(L>n\), \(L<n+2.32\), and \(\log(L/n)<2.32/n\), using \(n\ge37\). [Explicit lower-rank expansion, equation (1)](RankMonotonicity.md)

The prime-count and prime-sum polynomials also give
\[
       |V-(\ell-1.5)|<4/\ell .
\]
Indeed, with \(h=1/\ell\), the expression for \(hV\) has numerator \(1+0.5h+0.5h^2+c'h^3\) and denominator \((1+h+ch^2)^2\), where \(2<c<2.3\), \(0.3<c'<1.326\). The endpoint correction \(1/(4q^2)\) contributes less than \(0.001h^4\) to \(x^2/q^2\). This follows from \(q>e^{31}\) and the decrease of \(w^4e^{-2w}\) there. After subtracting \((1-1.5h)(1+h+ch^2)^2\) from the numerator, the absolute residual divided by \(h^2\) is at most \(2.1+5.13h+2h^2+8h^3<4\). [Explicit polynomials](ThreeRankProduct.md)

Since \(q/b=z/(x/q)\), \(1-0.5/L-0.5/L^2<z<1\), and \(h<x^2/q^2<h+0.52h^2\), one has
\[
 |\ell-L-\tfrac12\log\ell|<0.81/L.
\]
Also \(0<\ell-L<\tfrac12\log(1.07L)\), so replacing \(\log\ell\) by \(\log L\) in this estimate costs at most \(\log(1.07L)/(4L)\). Consequently
\[
  |V-(n+0.75+\tfrac12\log n)|<
                \frac{9+0.3\log n}{n}.
\]
For example, the error times \(n\) is bounded by \(4+2+0.81+0.25\log(1.07L)+1.16\), and \(L<n+2.32<1.07n\). But \(V=(n+1/2)^2/m^2=n+K+1+(K+1/2)^2/m^2\). This proves the required test
\[
 \left|K+\tfrac14+\frac{(K+1/2)^2}{m^2}-\tfrac12\log(m^2+K)\right|
    < \frac{9+0.3\log(m^2+K)}{m^2+K}.                           \tag{1}
\]

## Certifying the complete ranges of integers

For fixed \(K\) call the expression inside the absolute value \(F(m)\) and the right side \(E(m)\). Both \(F-E\) and \(F+E\) decrease strictly on \(m\ge6\). In fact \(-F'(m)\ge m/n\), while \(|E'(m)|<2m(9+0.3\log n)/n^2<m/n\) for \(n\ge37\). The checker uses an approximate exponential only to pick two trial endpoints. It verifies the appropriate signs there, excluding all integers on either exterior side, and tests every integer in between. Logarithms are enclosed by positive atanh series after scaling by powers of two. Both recurrence bounds are rounded outward as integers; the omitted geometric tail is included in the upper bound.

For \(1\le K\le512\), (1) leaves exactly three pairs \((m,n)\). Each passes to a finer test using only the same explicit polynomials. Set \(z_0=n+9/4\). The possible interval for \(L\) is contained in \([z_0+1/(z_0+2/z_0),\ z_0+2/z_0]\). Divide it into 128 intervals. For each, first test
\[
  \frac{1-2P(b)/b^2+1/b+1/(4b^2)}{(1-\pi(b)/b)^2}
                            =\left(1+\frac{1}{2n}\right)^2.
\]
For every interval that survives, start from \(L<\ell<1.07 L\). Enclose \(\ell\) eight times using \(\ell=L+\frac12\log(z^2/(x^2/q^2))\), always using the previous enclosure on the right. The resulting interval bounds for \((x^2/q^2)/(\pi(q)/q)^2\) exclude the required rational \((n+1/2)^2/m^2\). Here \(L>80\), so \(e^{-L}<10^{-30}\). All endpoint comparisons use rational arithmetic.

| \(m\) | \(n\) | \(K\) | Remaining lower intervals | Sign of upper quantity minus target | Minimum certified absolute separation |
| ---: | ---: | ---: | ---: | :---: | ---: |
| 9 | 83 | 2 | 78 | negative | 0.094944 |
| 10 | 102 | 2 | 79 | positive | 0.007425 |
| 26 | 679 | 3 | 80 | negative | 0.004219 |

Replay with `python3 -B verify_primitive_unit.py`. It needs only the Python standard library. [Complete integer and interval verifier](verify_primitive_unit.py)

Finally, (1), \(n\ge37\) and \(n<(16/15)m^2\) give \(K<\log m+0.1\): the positive term \((K+1/2)^2/m^2\) may be dropped, \(E(m)\le(9+0.3\log37)/37<0.273\), and \(\tfrac12\log(16/15)<0.033\). Any remaining triple in this family must therefore have \(K\ge513\), \(\log m>512\), and \(\log b>n>m^2>e^{1024}\).
