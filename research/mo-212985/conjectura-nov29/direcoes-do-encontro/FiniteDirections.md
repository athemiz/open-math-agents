# Exact rank constraints beyond the continuous search

For a possible second triple with terminal prime \(p\), prime rank \(i\), triangular index \(t\) and nonprime rank \(j\), compare it with 28 by putting \(K=i-5,\ W=t-7,\ J=j-5,\ D=W-J\). Divide \(K,W,J\) by their gcd \(g\) to obtain \(k,w,j'\), and write \(n=w-j'=D/g\). The following bands start at \(p_0=10^{15}\), beyond the continuous search. The ranks force the restrictions in the last column throughout each closed band. [Continuous range](../cruzamentos-triangulares-primos/Range2684.md) · [Arithmetic record for the bands](joint-bands.json)

| Width above \(p_0\) | New prime ranks | Necessary condition |
|---:|---:|:---|
| \(10^6\) | 28,845 | No triple, by rank constraints alone |
| \(10^7\) | 289,394 | No triple, after 127 exact checks of the nonprime prefix |
| \(10^9\) | 28,946,421 | \(n>200{,}000\) |
| \(10^{10}\) | 289,531,946 | \(n\ge6{,}994\) |
| \(10^{11}\) | 2,895,317,534 | \(n\ge1{,}890\) |
| \(10^{12}\) | 28,952,450,479 | \(n\ge145\) |
| \(10^{13}\) | 289,487,894,766 | \(n\ge4\) |

## Sum and count anchors

At \(p_0\), \(Y_0=P(p_0)=14{,}692{,}398{,}516{,}908{,}006{,}398{,}225{,}702{,}366\). Its first nonprime cutoff is \(b=174{,}138{,}227{,}988{,}056\), with \(C(b)-b<Y_0\le C(b)\). Write \(x_0=T^{-1}(Y_0)\), and \(u_0=b-\pi(b)+(Y_0-C(b))/b\) for the true interpolated nonprime rank. Integer square root puts \(x_0+1/2\) in an interval of width \(1/(2\cdot10^{12})\). Deléglise–Rivat and Lagarias–Miller–Odlyzko agree on the three prime-sum anchors, and Gourdon and Deléglise–Rivat agree on the ranks. A separate fixed-point search from the upper mass recovered the same lower cutoff. [Anchors and verifier](check_anchor.py)

For a band ending at \(p_1\), let \(h_*=\pi(p_1)-\pi(p_0)\). Increase the interpolated upper rank by \(h\in[0,h_*]\). On every open prime segment the mass has derivative \(q\in[p_0,p_1]\). Its total increment is at most \(h_*p_1\). Write \(x=T^{-1}(Y)\), \(u\) for the interpolated nonprime rank, and \(b'\) for the current nonprime endpoint. With \(a=x+1/2\), the three derivatives with respect to \(h\) are exactly
\[
 x'=q/a,\qquad u'=q/b',\qquad (x-u)'=q(1/a-1/b').
\]
Throughout the band, \(a\) is bounded below by the square-root enclosure at \(Y_0\) and above by the square-root enclosure at \(Y_0+h_*p_1\). Also
\[
 b\le b'\le b+2(\lceil h_*p_1/b\rceil+2).
\]
After the first partial segment, complete steps cost at least \(b\) and successive endpoints differ by at most two. On all the reported bands the upper bound for \(a\) is strictly below \(b\). Thus interval substitution in the three derivatives gives positive lower and upper rates; integration bounds each rank by two affine functions of the same \(h\).

## Eliminate the common multiplicity

At any triple \(h=gk-K_0\) where \(K_0=\pi(p_0)-5\). The two ratios \(K/D\) and \(W/D\) therefore lie in rational boxes computed by dividing the corresponding affine bounds. Each quotient of affine functions has extrema at the ends of the \(h\)-interval. For each integral \(n,k,w\) admitted by the boxes, impose the three affine constraints on \(v g\) with \(v=w,w-n,n\), respectively. For initial bounds \(l,u\) and rates \(a,b\), these reduce to
\[
 (v-ak)g\ge l-aK_0,\qquad (bk-v)g\ge bK_0-u.
\]
Intersecting the resulting intervals with the integers and \(0\le gk-K_0\le h_*\) tests the same multiplicity for all three coordinates. For the billion-position band the two separate boxes first allow a primitive direction at \(n=19{,}933\), but none through \(n=200{,}000\) admits a common integer \(g\). The first admitted direction in a wider band is only a necessary candidate. [Lean identities](RankDirections.lean) · [Companion all-height spacing statement](ExponentLabels.md)

For the small bands the verifier visits every integer \(h\). It intersects the integer ranges for \(W,D\) with the range for \(J=W-D\). In the first million positions the three ranges never intersect. In the ten-million-position band the 127 remaining triples of indices all fail at the genuine lower prefix. A segmented Eratosthenes sieve sums nonprimes from the exact lower anchor to the largest required rank. The least absolute difference from the target triangle was **13,389,717,323**. The terminal mass and rank of this lower sieve were checked independently with primesum and primecount. [Lower-prefix verifier](check_detached.py) · [All 127 differences](detached-lower.json)

~~~text
python -B check_anchor.py --check joint-bands.json
python -B check_detached.py --oracle
~~~
