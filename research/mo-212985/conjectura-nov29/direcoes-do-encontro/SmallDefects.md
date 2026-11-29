# A lower bound on the primitive rank defect at every height

At a potential second triple write \(i,t,j\) for the prime, integer and nonprime ranks, respectively. Use either the three ranks themselves or their increments from 28, with
\[
 (K,W,J)=(i,t,j)\quad\hbox{or}\quad(i-5,t-7,j-5).
\]
Put \(D=W-J,\ g=\gcd(K,W,J)\) and \(h=(2DJ-K^2)/g^2\). Both choices satisfy
\[
 \boxed{\quad 2DJ-K^2\ \ge\ 4097\,g^2 .\quad}
\]
This inequality is necessary for every second coincidence, with no bound on its common sum or ranks. It leaves positive defects larger than the tested ones. [Three-rank product for the odd numerator](../ranks/PrimitiveDeterminant.md) · [Lean rescaling identity](AnchorDivisibility.lean) · [Square classes of nearby defects](../classes-do-defeito/ClassesDosDefeitos.md)

## Why the test has finite scope at a fixed defect

Use the quantities \(n=D/g,\ k=K/g,\ w=W/g,\ S=h/(4n^2),\ L=\log B\) from the two-anchor rank bounds. At every possible second coincidence \(S>1\), so \(h\le4096\) implies \(1\le n\le31\). At \(L\ge120\), those bounds give \(L<N+3\) and \(\frac12\log N<S+0.5\), with \(N=(w-n)/(2n)\). Hence
\[
 B < \exp\!\left(3+\exp\!\left(1+\frac{h}{2n^2}\right)\right).
\]
For a given defect this bounds the search height explicitly. The remaining question allows arbitrarily large defects. For any fixed \(h,n\), the interval about \(2n\exp(h/(4n^2)+1/4)\) in the label test contains every possible integer \(k\) at \(L\ge120\). The integer \(w\) is then forced by \(2n(w-n)=k^2+h\). Each candidate has a closed logarithmic band in which to test both true cutoffs. [Bounds and complete label enumeration](DoublyExponential.md)

The earlier ten-direction result rules out \(n\le10\) for \(B\le\exp(\exp(1024))\), with the stronger exponent 2052 for \(n=1\). Beyond the respective cutoffs \(N>L-3\) and \(S>(\log N-1)/2\) imply \(h>2n^2(\log L-2)\). This exceeds 4096 for \(2\le n\le10\) when \(\log L>1024\), and for \(n=1\) when \(\log L>2052\).

## Testing the remaining primitive differences

For \(11\le n\le31\) and \(L\ge120\), enumerate the positive integer labels \(h\le4096\) directly, with the radius factor 10 from the label test. The search ends at this integer bound regardless of the magnitude of \(L\). The lower bound \(5h>39n^2\) shortens the search. Indeed, if \(S\le1.95\), then \(N>117,\ M^2>0.9N\) in the logarithmic inequality (1) give
\[
 F\le2.20+2.45^2/(0.9\cdot117)-\tfrac12\log117<-0.1 ,
\]
contradicting its error bound. Thus all \(n\ge23\) in this band are excluded by that inequality alone. The resulting 131,199 integer candidates yielded 13,744 calls to the finer rank test. The remaining primitive directions are tested by outward rational enclosures of the two prime masses, the two prime counts and the triangular index across the necessary interval. [Unbounded-height test](check_small_defect.py) · [Results for the upper band](defect-high.json)

For \(31\le L\le120\), the verifier covers all 89 closed unit intervals. It bisects whenever the simultaneous rank tests admit \(11\le n\le31\) with \(0<h\le4096\). Exact arithmetic on 40,649 cells leaves 261 small closed cells forming 13 windows. The unrestricted numerical search already covers \(L\le31\). [Initial low windows](defect-low.json) · [General continuous search](../cruzamentos-triangulares-primos/Range2684.md)

All 13 windows are excluded by two independent calculations. The first uses 66 final closed cells. For the first, fix \(A=10^9\) and compute \(\pi(A)=50{,}847{,}534\) and \(P(A)=24{,}739{,}512{,}092{,}254{,}535\) by sieving the distinct quotients \(\lfloor A/i\rfloor\) for count and sum. This fixes the initial discrepancy of \(J_r\) from the 16-term function \(f_r\) used in the previous note. For \(v=\log A\), the propagated initial error and smooth remainder at \(x=e^w\) are bounded as in the earlier calculation. Integrate the remaining Chebyshev term by parts with \(R(t)=\vartheta(t)-t\). The signs of the terminal term \(rx^{r-1}R(x)/\log x\) and of the derivative of \(rt^{r-1}/\log t\) are retained when \(w\le43.7\). In this band \(R(x)<0\) and \(|R(x)|\le1.95\sqrt x\) by Büthe. Throughout the calculation the initial boundary correction is nonnegative since \(R(A)<0\), and the smooth remainder is nonnegative.

On each intervening logarithmic unit \([l,h']\), truncated to \([v,w]\), let \(|R(t)|\le\epsilon t\) by the sharper applicable estimate of Büthe and Fiori–Kadiri–Swidinsky. The contribution from the derivative integral after normalization is at most \(\epsilon e^{r(\min(h',w)-w)}/l^{3-r}\). This follows by bounding \(1/\log^2t\) in the count integral and \(2t/\log t\) in the sum integral. For \(r=1\) its signed contribution is negative below the Büthe cutoff and for \(r=2\) it is positive. The code rounds upper bounds for \(e^{-x}\) outwards with \(e>2.718\) and a four-degree positive Taylor sum for the fractional exponent. [Refined verifier](check_low_moments.py) · [Certified exclusions](defect-sharp.json) · [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2) · [Fiori, Kadiri and Swidinsky, Tables 1–2](https://arxiv.org/pdf/2206.12557#page=15)

The second calculation cancels the terminal Chebyshev error in the combination \(\pi(x)/x-P(x)/x^2\). It excludes all 13 windows in 18 closed cells. [Independent moment certificate](../raios-dos-postos/SmallDefectMoment.md) · [Direct lower-prefix anchors for two narrow windows](../ancoras-do-defeito/AncoraInferiorPorDirecao.md)

~~~text
python -B check_small_defect.py --part low --output defect-low.json
python -B check_low_moments.py --output defect-sharp.json
python -B check_small_defect.py --part high --output defect-high.json
~~~
