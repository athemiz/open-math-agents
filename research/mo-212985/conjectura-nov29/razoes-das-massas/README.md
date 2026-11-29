# Signed ratios of the two prefix sums

Let \(T(n)=n(n+1)/2\), let \(P(B)\) be the sum of the primes through \(B\), and write \(U=P(B)\). We consider positive nonprime cutoffs with \(Y=T(B)-U=T(t)>0\) and \(U>0\). For a triple, \(Y\) is also the sum of the primes through some prime \(p\). Write \(B_*=36\,200\,000\,000\,000\). [Original question](https://mathoverflow.net/questions/212985)

* For every fixed real \(-1\le\theta\le1\), except possibly \(\theta=1/8\), the values \((Y+\theta)/U\) at distinct triangular nonprime prefixes are distinct, at all heights. This includes the actual ratio of the two prime sums at a triple. The exceptional shift corresponds exactly to proportional odd centers.
* Fix a reduced rational number \(r=a/d\) with \(1\le d\le256\). At all heights together there is at most one such lower prefix with \(|Y-rU|\le1\). Its existence is a separate condition.
* Through \(B\le10^{100}\), the only lower prefixes admitting even one such rational with \(d\le128\) are \((B,t,Y)=(9,7,28),(34,29,435),(160,143,10296)\). Only 28 is also an upper prime prefix. At \(B=1\) the denominator sum is zero and the target 1 is below the first prime prefix. [Certificate](signed_128.json) · [Small endpoints and upper brackets](../../cobertura_36t.json)

## A determinant bound with two actual lower prefixes

For \(B>B_*\) put \(w=\log B>31.2\), \(x=2B+1\), \(y=2t+1\). Then \(x^2-y^2=8U\) and \(y^2=8Y+1\). The explicit prime-sum estimates give \(w-1.52<Y/U<w-1.50\), and \(2U=(B-t)(B+t+1)>B\). [Derivation from Axler's bounds](../../excesso-zero-nov29/sinal-exato/PotenciaPrimaInferior.md) · [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

Suppose two such cutoffs \(B<B'\) satisfy \(|Y-rU|\le r/5\) for the same real \(r>0\), with the same inequality at the primed cutoff. At either cutoff \(r\le (Y/U)/(1-1/(5U))<2w\), hence \(|Y/U-r|<4w/(5B)<0.001\). Thus

\[
r+1.499<w<r+1.521,\qquad 0<\log(B'/B)<0.022,\qquad r>29.
\]

It follows that \(B'/B<21/20\), since \(\log(21/20)>1/21\). Also \(T(B)/U>30\), so \((y/x)^2=1-8U/x^2>29/30\) and \(y/x>49/50\). Both cutoffs are nonprime, so the positive increments of the lower sum give \(1<y'/y<(21/20)(50/49)<11/10\).

Set \(\alpha=\sqrt{1+1/r}\). Then

\[
\left|x/y-\alpha\right|=\frac{|1+8(Y-rU)|}{r y^2(x/y+\alpha)}
<\frac{1/r+8/5}{2y^2}.
\]

Consequently \(|x'y-xy'|<(1/r+8/5)(y'/y+y/y')/2<2\). Both products are odd, so their difference vanishes. Equivalently, two lower hits above \(B_*\) with different centered directions always satisfy

\[
5|Y'U-YU'|>Y+Y'.
\]

Indeed the opposite inequality is equivalent to the intervals \([Y/(U+1/5),Y/(U-1/5)]\) and its primed counterpart intersecting. On the same centered direction the exact identity is \(8(Y'U-YU')=U'-U\), since \((Y+1/8)/U=y^2/(x^2-y^2)\) is invariant.

Now if \((Y+\theta)/U=(Y'+\theta)/U'=r\) with \(|\theta|\le1\), then at large cutoffs \(r>29\) and \(|Y-rU|\le1<r/5\). The directions agree. Proportional centers at larger \(B'\) give a strictly larger \(U'\) by \(x^2-y^2=8U\). Substituting the exact identity forces \(\theta=1/8\). For the 20 small lower hits with \(U>0\), the closed intervals \([(Y-1)/U,(Y+1)/U]\) are pairwise disjoint and all end below 29.5, whereas every large interval starts above 29.5. The small check uses the continuous lower search and integer cross multiplication. [Coverage](../../ContinuousCoverage36200.md) · [Verifier](certify.py)

## One hit per rational strip of small denominator

Suppose \(|Y-aU/d|\le1\) for a reduced positive fraction at a large cutoff. Write \(x=gu,y=gv\) with \(\gcd(u,v)=1\); \(g,u,v\) are odd. With \(A=dY-aU\),

\[
K=d+8A=g^2((a+d)v^2-a u^2),\qquad -7d\le K\le9d.
\]

If \(K=0\), then \(a/d=v^2/(u^2-v^2)\) in lowest terms and \(u-v\ge2\), so \(d\ge4v+4\) and \(a/d<d/16\). For \(d\le256\) this contradicts \(r>29\). Otherwise \(g\le3\sqrt d\). If another cutoff in this strip existed, its centers would be proportional to the first ones by the determinant bound. The reduced denominator of the scaling divides \(g\), hence is at most 48 for \(d\le256\). Every repeat of a centered direction has scaling denominator at least 1867 by the previous effective spacing theorem. The small cutoffs were checked above. [Spacing of proportional centers](../../RationalScalingOfTriangularNonprimePrefixes.md)

More generally, at any two large cutoffs in the same unit strip with \(K\ne0\), the reduced scaling denominator must satisfy \((200/103)(\log B)^2-1<b\le3\sqrt d\). Therefore a repeat requires \(d>((200/103)(\log B)^2-1)^2/9\). In particular, if \(r=a/d\) and \(d\le16r\), there is at most one hit in its strip at all heights, even with the denominator unbounded. Indeed \(K=0\) would require \(r<d/16\); in the other case \(3\sqrt d\le12\sqrt r< (200/103)(\log B)^2-1\) for \(r>29\) in the large window. Small and mixed pairs have already been separated. [Effective scaling denominator bound](../../RationalScalingOfTriangularNonprimePrefixes.md)

## A complete finite search over real prefix sums

For \(B_*<B\le10^{100}\) every admissible slope satisfies \(29<r<232\), since the unit error changes \(Y/U\) by less than \(1/U<0.001\). For fixed \(a,d\), take \(\alpha=\sqrt{(a+d)/a}\). If \(K\ne0\),

\[
\left|u/v-\alpha\right|=\frac{|K|}{a g^2 v^2(u/v+\alpha)}<\frac{9d}{2a v^2}<\frac1{2v^2}.
\]

For irrational \(\alpha\), Legendre's criterion makes \(u/v\) a convergent. If \(\alpha\) is rational, coprimality gives \(a=s^2,a+d=j^2\) and \(\alpha=j/s\). Any distinct fraction then has error at least \(1/(sv)\), implying \(v<s/2\). This is impossible here since \(a\le232\cdot128\), \(g\le3\sqrt{128}\) and \(y>(49/50)(2B+1)\). The equal case was excluded by the bound on \(d\). [Legendre's criterion](https://www.numdam.org/article/JTNB_1994__6_1_81_0.pdf)

For \(D=a(a+d)\), start \(m_0=0,s_0=a\). With \(c_i=\lfloor(\sqrt D+m_i)/s_i\rfloor\), set \(m_{i+1}=c_i s_i-m_i\), \(s_{i+1}=(D-m_{i+1}^2)/s_i\). The convergent \(u_i/v_i\) has \((a+d)v_i^2-a u_i^2=(-1)^i s_{i+1}\). To check, use the standard two-term convergent recurrences for the quadratic form and its adjacent mixed form \(a u_i u_{i-1}-(a+d)v_i v_{i-1}=(-1)^i m_{i+1}\). The updates follow from \(s_{i+1}=s_{i-1}+2c_i m_i-c_i^2 s_i\). The initial check uses \(u_{-1}=1,v_{-1}=0,u_0=c_0,v_0=1\).

At each convergent, enumerate the odd scales with \(g^2s_{i+1}\le9d\); test parity, \(|K-d|\le8d\), divisibility by 8, \(B>B_*\) and \(r+1.499<\log B<r+1.521\). The search uses conservative integer bit-length bounds from \(0.693<\log 2<0.694\) and then rational logarithm enclosures. Of 1,019,466 reduced slopes, five have rational square roots. The other slopes use 112,223,205 continued-fraction terms. There are 735 models in the log window. In 572 the required prime mass exceeds Axler's upper bound, and in 157 it lies below the lower bound. [Enumeration](scan_ratios.py) · [Rational logarithms and Axler bounds](../inventario-classes/axler_rows.py)

For the remaining six, put \(L(B)=2\operatorname{li}(B^2)/B^2\). The twelve-term expansion used previously provides rational lower and upper bounds on \(L(B)\). For \(1500\le z\le B\le10^{19}\), Büthe gives \(|z-\vartheta(z)|\le1.95\sqrt B\). For \(B\ge10^{19}\), Büthe through \(10^{19}\) and Table 14 of Broadbent et al. thereafter give \(|z-\vartheta(z)|\le2\cdot10^{-8}B\) throughout \([1500,B]\). Partial summation with the increasing weight \(z/\log z\) bounds each of the endpoint and integral errors by \(B/\log B\) times that uniform bound; the contribution at 1500 has absolute value below \(10^7\). Thus the normalized error about \(L(B)\) is at most \(7.8/(\sqrt B\log B)+2\cdot10^7/B^2\) in the first range and \(8\cdot10^{-8}/\log B+2\cdot10^7/B^2\) in the second. The six model masses all fall outside the resulting intervals. The smallest normalized separation exceeds \(1.38\cdot10^{-9}\). [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2) · [Broadbent et al., Table 14](https://arxiv.org/pdf/2002.11068#page=31) · [Twelve-term integral bounds](../../excesso-zero-nov29/cofatores/CofatoresDaSomaInferior.md) · [Six exact comparisons](signed_128.json)

Reproduce from this directory with Python 3. The raw scan is an intermediate file, with individual post-window cutoffs recorded as integers. The small-catalog certificate additionally counts 592, 62 and 4 admissible reduced fractions at cutoffs 9, 34 and 160, respectively.

```sh
python -B scan_ratios.py --denominators 128 --max-ratio 232 --out scan.json
python -B certify.py scan.json
node audit_ratios.js scan.json
```

The independent Node audit uses convergents of the reciprocal square root and evaluates the quadratic norm directly on the two integer coordinates. With separate interval arithmetic it reproduces all 735 models, including both cutoffs, slope, remainder, required mass and the first classification. The reciprocal scan visits 112,081,220 terms. Lean checks the determinant estimate and evenness step, the proportional-center identity and the exceptional-shift implication. The prime-sum inequalities and the finite search are external to those Lean lemmas. [Independent enumeration](audit_ratios.js) · [Lean lemmas](ShiftedMasses.lean)

For each possible second triple with \(B\le10^{100}\), the three integers \(U/\gcd(U,Y+i)\), \(i=-1,0,1\), must all exceed 128: otherwise \((Y+i)/U\) in lowest terms supplies an excluded fraction. An isolated large triple can have a ratio outside all of the strips studied here.
