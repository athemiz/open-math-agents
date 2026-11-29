# How far back a prime divisor of a triangular prime prefix occurs

Write \(P(x)=\sum_{p\le x}p\), \(T(t)=t(t+1)/2\), and \(C(x)=T(x)-P(x)\) at integer cuts. Let \(p=p_i\) and \(q=p_{i-d}\) be actual primes in ordinal order, with \(d\ge2\). Suppose \(q\mid P(p)=T(t)\).

## The actual tail

Since \(P(p)>0\), \(t\ge1\). Primality gives \(q\mid t\) or \(q\mid t+1\), so \(q\le t+1\). Hence the exact sum of the \(d\) intervening upper primes satisfies

\[
R=P(p)-P(q)=\sum_{j=1}^d p_{i-d+j}\ \ge\ T(q-1)-P(q)=C(q)-q.
\]

For odd \(q\), \(T(q-1)\) is the smallest positive triangular multiple of \(q\). Every prime in the tail is odd. If \(T(q-1)\not\equiv P(q)+d\pmod 2\), then \(t\ge q\) and the lower bound improves to \(R\ge C(q)\). For \(q=2\), the smallest positive triangular multiple is \(T(3)=6\), since \(T(t)\) is even exactly for \(t\equiv0,3\pmod4\). Divisibility by \(2\) also forces even \(d\), because \(P(2)=2\) and the remaining primes are odd.

For odd \(q\), replacing the odd primes through \(q\) by all the odd integers from \(3\) through \(q\) gives \(P(q)\le((q+1)/2)^2+1\). Thus

\[
4R\ge q^2-4q-5.
\]

Bertrand's postulate and integer endpoints give \(p_{i-d+j}\le 2^j(q-1)+1\). Set \(L_d=2^{d+1}-2\). Then \(R\le L_d(q-1)+d\), so the excess of the lower bound for \(4R\) over its upper bound is

\[
q\bigl(q-(4L_d+4)\bigr)+4L_d-4d-5.
\]

The constant term is positive for \(d\ge2\). The expression is therefore positive whenever \(q\ge 4L_d+4=2^{d+3}-4\).

## Exact classification at distance two

For \(d=2\) the excess is \(q^2-28q+11>0\) for \(q\ge29\). Thus \(q\le23\), its successor \(r\le29\), and \(p\le31\). These are all the finite cases. The only one with \(q\mid P(p)\) is

\[
(q,r,p,t,P(p))=(2,3,5,4,10).
\]

Indeed \(10=T(4)\) and \(C(5)=5<10<C(6)=11\). Monotonicity of \(C\) then excludes 10 from all nonprime prefixes. Consequently the second preceding prime of every triple overlap fails to divide its value. The finite step and the general tail lower bound were checked in Lean using the official integer sums. The source and build log are [tail241_CaudaDeDoisPrimos.lean](tail241_CaudaDeDoisPrimos.lean) and [tail241_lean_build.txt](tail241_lean_build.txt).

## Other fixed distances

For \(q\ge25\), apply Nagura's original interval theorem at each prime in the tail to get \(R<6q((6/5)^d-1)\). If \(q\ge 5+24((6/5)^d-1)\), then \(q^2-(4+24((6/5)^d-1))q-5\ge q-5>0\), contradicting the lower bound for \(4R\). Thus it suffices to enumerate primes \(q\) below the smaller of the Bertrand threshold and \(\max(25,\lceil5+24((6/5)^d-1)\rceil)\). [Nagura, *On the interval containing at least one prime number*](https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_pdf)

For \(2\le d\le60\), the independent integer sieve checks 674,695 pairs \((d,q)\) below these proven thresholds and finds precisely

| \(d\) | \(q\) | \(p\) | \(t\) | \(P(p)\) |
|---:|---:|---:|---:|---:|
| 2 | 2 | 5 | 4 | 10 |
| 4 | 2 | 11 | 7 | 28 |

The second row gives the genuine triple \(C(9)=28\). The separate predecessor theorem supplies \((d,q,p,P(p))=(1,7,11,28)\). [Lean predecessor classification](PreviousPrimeOfATriangularPrimeSum.md)

Two useful controls are \(P(47)=328=8\cdot41\), where 41 is the second predecessor and \(325=T(25)<328<T(26)=351\), and \(P(1327)=133386=T(516)\), which is divisible by the actual earlier summand 47 at distance 202. Thus the triangular hypothesis is relevant at distance two, and divisibility of a triangular prefix by one of its own summands occurs at larger distances. [Python verifier](tail241_controls.py) and [computed data](tail241_controls.json)

```text
python work/tail241_controls.py --max-lag 60 --out work/tail241_controls.json
```

## Depth for a prime divisor of a new triple

For \(p\ge1000\), the certified wheel yields \(250P(p)\le27p^2\). Since \(q\le t+1\), this gives \(125q(q-1)\le27p^2\). If \(p\le2q\), then \(17q^2\le125q\), impossible since \(q\ge500\). Thus \(q<p/2\), a theorem in the Lean module above. [Wheel certificate](CotaFinaDaRoda.lean)

Here is an explicit count of the genuine upper primes this forces past \(q\). The Rosser–Schoenfeld estimates \(\pi(x)>x/\log x\) for \(x\ge17\) and \(\pi(x)<1.25506x/\log x\) for \(x>1\) give, for \(L=\log p\ge18\),

\[
d\ge \pi(p)-\pi(p/2)>
\frac{p}{L}\left(1-0.62753\frac{L}{L-\log 2}\right)
>\frac{17}{50}\frac{p}{L}.
\]

For the last inequality use \(\log2<0.7\) and \(1-0.62753\cdot180/173>17/50\). The function \(p/\log p\) is increasing here. The resulting integer bounds for \(d\) are at least 4,176,027 if \(p\ge245,648,639\), using \(\log(245,648,639)<20\), and more than \(2\cdot10^{12}\) if \(p>2\cdot10^{14}\), using \(\log(2\cdot10^{14})<33\). The comparisons with integer logarithms use \(1359/500<e<68/25\), obtained by summing through \(1/6!\) and bounding the tail by a geometric series. Also \(1+0.7+0.7^2/2+0.7^3/6>2\). [Rosser–Schoenfeld, Corollary 1, (3.5) and (3.6)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6)

For a new triple, Lean proves the stronger cutoff bound $p>254,683,531$. The certified singleton interval puts its value above 3,603,538,956,517,304. At the fixed cutoff 254,683,531, the Selberg bound gives $18P(p)\le p^2$, which falls below 18 times the minimum new value. Monotonicity covers every earlier cutoff. In particular the analytic inequality above gives at least 4,329,621 prime positions after a prime divisor, using $\log(254,683,531)<20$. The larger floor $p>2\cdot10^{14}$ uses continuous numerical coverage. The estimates for the prime counts use the cited analytic inequalities. [Kernel-checked cutoff](lean-after-second/CorteSuperiorDeOutroAcerto.lean) · [Formal interval](ThirdLowerInterval.md) · [Selberg bound](PesosDeSelberg.lean) · [Continuous coverage](ContinuousCoverage36100.md)

For a triple \(P(p)=T(t)=C(B)\) with \(P(B)>0\), one also has \(T(B)=T(t)+P(B)>T(t)\), so \(q\le t+1\le B\). This comparison is in the Lean module as well. Together with the established coverage by interval length it gives the stronger \(d\ge\pi(p)-\pi(B)>5\cdot10^{12}\) for any second triple. Each assertion applies to any prime divisor \(q\) of the common value. [Coverage by interval length](MultiplicityByPrimeIntervalLength.md)
