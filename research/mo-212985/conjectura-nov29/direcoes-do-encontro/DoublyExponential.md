# Ten primitive differences excluded through a doubly exponential cutoff

Write \(i,t,j\) for the three numbers of prime, integer and nonprime summands at a proposed second coincidence, and \(B\) for its last nonprime. Start at the empty prefixes or at the known ranks \((5,7,5)\) of 28. With increments \(K,W,J\), set
\[
 g=\gcd(K,W,J),\quad k=K/g,\quad w=W/g,\quad n=(W-J)/g .
\]
**For either choice of start, \(n\ge11\) whenever \(B\le\exp(\exp(1024))\). For \(n=1\) the exclusion extends to \(B\le\exp(\exp(2052))\).** Both statements concern a proposed second coincidence. The continuous search for arbitrary ranks still has the bound in the numerical certificate. [Continuous search](../cruzamentos-triangulares-primos/Range2684.md) · [Unrestricted restrictions for the two starts together](BothAnchors.md)

## The two low windows

The continuous computation for \(31\le\log B\le120\) previously left only two primitive directions with \(n\le10\). Both are now excluded. Sharper separate bounds for prime counts and prime sums eliminate \((7,85,544)\) in five closed cells, and \((10,179,1650)\) in two. Independently, a joint count and sum bound cancels the boundary term of the Chebyshev function exactly and needs only three cells across the two windows. The existing general numerical search covers \(B\le e^{31}\). [Initial windows](LogarithmicBands.md) · [Separate counts and sums](refined-ten.json) · [Independent joint moment](../raios-dos-postos/JointPrimeMoment.md)

For the sharper separate bounds, put \(r=1,2\),
\[
 J_r(w)=r e^{-rw}\sum_{p\le e^w}p^{r-1},\qquad f_r(w)=\sum_{s=0}^{15}\frac{s!}{r^s w^{s+1}}.
\]
Intersect the previous enclosures of \(J_r\) with the following. For \(40\le a\le w\le b\le43\), set \(v=31\). For \(80\le a\le w\le b\), set \(v=60\). Obtain \(A_r\ge|J_r(v)-f_r(v)|\) directly from the previous rational count and sum bounds. The propagated anchor error is \(A_re^{-r(w-v)}\). Since \(f'_r+rf_r=r/w-16!/(r^{15}w^{17})\), the smooth integral remainder is at most \(16!/[r^{15}(r-17/v)a^{17}]\) by differentiation of \(e^{rw}/w^{17}\).

For the Chebyshev error, integrate the weight \(rt^{r-1}/\log t\) by parts against \(d(\vartheta(t)-t)\) from \(e^v\) to \(x=e^w\), and normalize by \(x^r\). In the lower band, Büthe gives \(|\vartheta(t)-t|\le1.95\sqrt t\) over the whole interval since \(e^{43}<10^{19}\). For \(r=1\) the boundary terms contribute at most \(3.9/(v\sqrt x)\) and the derivative integral contributes at most \(3.9/(v^2\sqrt x)\). For \(r=2\) the corresponding bounds are \(7.8/(v\sqrt x)\) and \(2.6/(v\sqrt x)\). In the upper band take \(\epsilon=1.2\cdot10^{-11}\), with \(|\vartheta(t)-t|\le\epsilon t\) for \(t\ge e^{60}\). Both boundary terms and the integral are then bounded in total by \((2+1/v)\epsilon/v\) for \(r=1\), or \(5\epsilon/v\) for \(r=2\). All bounds are evaluated outward using rationals, including \(e>2.7\) in the decaying terms. [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2) · [Fiori, Kadiri and Swidinsky, Definition 5 and Table 2](https://arxiv.org/pdf/2206.12557#page=16) · [Verifier](check_last_windows.py)

## Transferring the true rank estimate

Set \(L=\log B\), \(d=2(t-j)+1\), \(M_*=i/d\), \(N_*=j/d\), \(S_*=N_*-M_*^2\). The previously established bounds at every possible second coincidence give \(N_*>233/8\), \(M_*>5.27\), \(15N_*/16<M_*^2<N_*\), and
\[
 N_*+\tfrac94+1/L<L<N_*+\tfrac94+2/L,\qquad
 |F_*|<(9+0.3\log N_*)/N_*,
\]
where \(F_*=S_*+1/4+(S_*+1/2)^2/M_*^2-(\log N_*)/2\). [Rank estimates and derivation](../ranks/PrimitiveDeterminant.md) · [Lower bound on the projected rank](../ranks/check_three_rank_frontier.py)

Put \(M=k/(2n)\), \(N=(w-n)/(2n)\), \(S=N-M^2\). For the empty start set \((a,s)=(1,0)\), and for 28 set \((a,s)=(5,5)\). Direct substitution gives
\[
 M-M_*=\frac{aM_*-s}{d-a},\qquad N-N_*=\frac{aN_*-s}{d-a}.
\]
These differences are positive. The rank bound \(j=B-\pi(B)>B/2\) and \(N_*<L\) imply \(d-a>B/(4L)\) for \(L\ge31\). Hence \(|M-M_*|<20L^{3/2}/B\), \(|N-N_*|<20L^2/B\), and \(|S-S_*|<80L^2/B\) using \(M+M_*<3\sqrt L\). For \(L\ge120\) each is less than \(L^{-8}\) by monotonicity of \(e^L/L^{10}\). These margins give
\[
 \left|S+\tfrac14+(S+1/2)^2/M^2-\tfrac12\log N\right|
 <(10+0.3\log N)/N. \tag{1}
\]
For example, on the transfer segment \(M>5,\ -1<S<L+1,\ N>L-3\). The partial derivatives in \(S,M,N\) bound the change of the left expression by \(2L^{-6}\) for \(L\ge120\), and the change in the old error bound is less than \(L^{-7}\). Also \(M^2>0.9N\), and
\[
 N+2<L<N+3,\qquad N+\tfrac94+\frac{0.9}{N+3}<L<N+\tfrac94+\frac{2.1}{N+2}. \tag{2}
\]
The latter follows from the original bracket since \(L^{-8}<0.1/L\).

In fact \(S>1\) for all \(L\ge31\) in the unknown range. The transfer costs less than \(10^{-7}\) there since \(80L^2/e^L\) decreases. If \(S_*\le1.000001\), positivity of \(S_*\) and the bounds on \(M_*,N_*\) would give \(F_*<1.250001+(1.500001)^2/5.27^2-(\log29)/2<-0.35\), whereas the error is less than \(0.35\). This proves \(S>1\).

## Enumerating integer labels

For \(L\ge120\), (1) forces \(S<(\log N)/2\) because \(N>117\) and the error is less than \(0.1\). It also forces \((\log N)/2<S+0.5\), since \((S+1/2)^2/M^2<0.1\). Substitute \((\log M)+\frac12\log(1+S/M^2)\) for \((\log N)/2\) and use \(0<\log(1+x)\le x\) to get
\[
 |\log M-(S+1/4)|\le (S+4)^2/M^2.
\]
Indeed after multiplication by \(M^2\) the cost is at most \((S+1/2)^2+S/2+10+0.3\log N<(S+4)^2\). The right side is below \(0.4\) for \(N>117\), and below \(0.01\) for \(N>9997\), by monotonicity of \((\frac12\log N+4)^2/(0.9N)\). For \(C=2n\exp(S+1/4)\), exponentiation gives
\[
 |k-C|\le b\,n^2(S+4)^2/C,\qquad
 b=10\ (L\ge120),\quad b=6\ (L\ge10000).
\]
To see the constants, write \(q=\log M-(S+1/4)\). The factor \(e^{-2q}|(e^q-1)/q|\) is at most \(1\) for \(q\ge0\) and at most \(e^{2|q|}\) otherwise. Multiplying this factor by 4 suffices.

The integer \(h=4n^2S=2n(w-n)-k^2\) is positive. If \(\log L\le H\) then \(h<2n^2H\), since \(S<(\log N)/2\) and \(N<L\). For each such integer the checker encloses \(C\) by repeated outward multiplication with \(\exp(1/(4n^2))\), starting at \(2n\exp(1/4)\). The exponential step uses its positive Taylor series and a geometric upper tail. The radius above encloses every possible integer \(k\). Keep only \(2n\mid k^2+h\), set \(w=n+(k^2+h)/(2n)\), and require \(\gcd(k,w,n)=1\). Test (1), then successively bisect (2) and test the original three necessary rank ratios on each closed cell. For the upper prime cutoff initialization at any \(L\ge31\), the initial multiplier \(q_0=1+\lfloor\sqrt{3\lceil r\rceil+30}\rfloor<r\) on a cell with right end \(r\) satisfies \(2P(q_0B)/B^2>q_0^2/(r+\log q_0)>1.5\). [Rank-ratio tests](LogarithmicBands.md) · [Label verifier](check_exponential_labels.py)

| Band | Labels checked | Integer candidates | Directions sent to rank tests | Closed cells for those tests |
|---|---:|---:|---:|---:|
| \(120\le L\le10000,\ n\le10\) | 7,700 | 53,145 | 2,402 | 3,650 |
| \(10000\le L,\ \log L\le1024,\ n\le10\) | 788,480 | 3,303 | 352 | 525 |
| \(10000\le L,\ \log L\le2052,\ n=1\) | 4,104 | 13 | 2 | 2 |

No direction survived. An independent enumeration using directed decimal exponentials reproduced the complete integer lists in the first two bands. [Lower band](bridge-ten.json) · [Upper band](labels-1024.json) · [Extended unit direction](labels-2052-unit.json)

~~~text
python -B check_last_windows.py
python -B check_exponential_labels.py --bridge --output bridge-local.json
python -B check_exponential_labels.py --height 1024 --output upper-local.json
python -B check_exponential_labels.py --height 2052 --cap 1 --output unit-local.json
~~~
