# Long windows where the two necessary pivot gaps cannot coincide

Write \(T(t)=t(t+1)/2\). At a positive integer \(t\), take the first nonprime endpoint \(B\) and the first prime endpoint \(p\) whose respective sums \(C(B)\) and \(P(p)\) reach \(T(t)\). Write \(E_C=C(B)-T(t)\), \(E_P=P(p)-T(t)\). Every common value above 1 satisfies both narrow gap conditions

\[
 E_C<B-t,\qquad E_P<t+1 .
\]

Fix \(M\ge1\) and a constant \(A>e^{2M}\). For **every** sufficiently large \(X\), the interval \([X,AX]\) contains

\[
 \gg_{A,M} X^{19/40}(\log X)^{19/80}
\]

consecutive triangular indices at each of which \(E_C>M(B-t)\) or \(E_P>M(t+1)\). In particular \([X,8X]\) always contains such a block with \(M=1\). In a constructed block of length \(N\) there are asymptotically \(N/(2\log X)\) successes of the first narrow gap test and \(N/\sqrt{\log X}\) successes of the second. Their sets of successful indices are disjoint. This excludes an observation required before the exact growing-modulus test can succeed. It leaves the indices outside the block undecided. [Equivalence for the three prefix sums](pivot_sieve244_exact.md)

## Two real counting functions

Interpolate the prime and nonprime partial sums linearly in their counts, and use \(V(x),U(x)\) for their real inverse counts at \(T(x)\), respectively. Put \(D(x)=x-U(x)\). At integer \(t\), the nonnegative fractions \(\rho_C=E_C/B,\rho_P=E_P/p\) are the differences from \(U(t),V(t)\) to their respective ceilings, including zero at exact hits. Therefore for positive integers \(d,m\),

\[
 Z(t)=dV(t)-mD(t)\equiv -(d\rho_P+m\rho_C)\pmod1.
\]

Let \(L=\log X\). Use the smooth rates \(u(w),v(w)\) for the two inverse counts from the discrepancy calculation, set \(a=1-u\) and \(\beta=v/a\). Uniformly across the fixed multiplicative band the actual rates differ from the smooth ones by \(O_N(L^{-N})\) for any fixed \(N\), almost everywhere. The explicit formulas for the segment rates give the same estimates for their right limits at the breakpoints. With \(w=\log x\),

\[
 a\sim 1/(2w),\qquad a'\sim-1/(2w^2),\qquad
 v\sim1/\sqrt w,\qquad v'\sim-1/(2w^{3/2}).
\]

It follows from \(\beta'=(v'a-va')/a^2\) that \(\beta\sim2\sqrt w\) and \(\beta'\sim1/\sqrt w\). The derivative asymptotics matter since the variation over a fixed multiplicative band is small. [Smooth rates, derivatives and approximation by the true steps](DiscrepancyAtTriangularIndices.md)

Choose \(A_0\) with \(e^{2M}<A_0<A\) and a fixed \(\kappa\) strictly between \(1/\log A_0\) and \(1/(2M)\). Set \(d=\lfloor\kappa\sqrt L\rfloor\). Across \([X,A_0X]\), the increase in \(d\beta(\log x)\) tends to \(\kappa\log A_0>1\). Select an integer \(m\) strictly between the endpoint values with a fixed positive margin from both. Then \(m\sim2\kappa L\). The smooth expression \(dv-ma=a(d\beta-m)\) is negative by \(\gg 1/L\) at the left and positive by \(\gg 1/L\) at the right. These signs and margins persist for the true right-hand rates of \(Z\) at the nearest integers, by the smooth approximation.

## Controlling the true slope on a block

Put \(P_*=X\sqrt L\), \(\theta=21/40\). For any positive \(W\le P_*^{1-\theta}\) tending to infinity, any two real arguments in the band within \(4W\) have upper prime cutoffs separated by \(O_{A}(P_*^\theta)\). Indeed \(p\asymp_A P_*\), and the target changes by \(O_A(XW)\). Only \(O_A(1+W/\sqrt L)\) prime terms can be required. The quantitative estimate at the end of the Baker–Harman–Pintz proof puts \(\gg p^\theta/\log p\) primes into the forward interval of length \(p^\theta\) at the smaller prime. This exceeds the required rank span. The nonprime cutoff changes by \(O_A(1+W)\), because its terms have size comparable to \(X\) and all positive even integers beyond 2 are nonprime. [Baker, Harman and Pintz, closing prime-count estimate on p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)

Use the right-hand rates \(V'_+(x)=(x+1/2)/p_+(x)\), \(U'_+(x)=(x+1/2)/B_+(x)\), taking the next term at an exact endpoint. The preceding bounds give, for \(|x-y|\le4W\),

\[
 |Z'_+(x)-Z'_+(y)|\ll_{A,M} LW/X+P_*^{\theta-1}.
\]

For the prime term multiply \(O(W/P_*+X P_*^{\theta-2})\) by \(d=O(\sqrt L)\). For the nonprime term multiply \(O((1+W)/X)\) by \(m=O(L)\). All estimates concern the actual cutoffs.

Take \(W=\lfloor cP_*^{1-\theta}\rfloor\). The variation bound multiplied by \(W\) is \(O_{A,M}(c)+o(1)\), since \(LW^2/X=o(1)\). Choose \(c>0\) small enough for the phase margin used below. By the opposite endpoint signs there is a pair of consecutive integers bracketing the slope \(1/W\), whether or not the sequence of slopes is monotone. At one of these integers \(x_0\), and for \(0\le s\le2W\), integration gives

\[
 Z(x_0+s)=Z(x_0)+s/W+O_{A,M}(c)+o(1).
\]

All inverse counts are continuous and piecewise smooth on the compact interval, so integration across their breakpoints is valid. The extra room from \(A_0<A\) keeps the entire construction inside the prescribed band.

## Excluding the two endpoint tests

Choose a closed arc strictly inside \((2M\kappa,1)\) of positive length. By making \(c\) sufficiently small and using an interior subarc, the last phase estimate gives \(\gg_{A,M}W\) consecutive integers with \(\{-Z(t)\}\) in the chosen arc. The ideal phase traverses two complete turns and advances by \(1/W\) per step. At each selected integer the nonnegative weight \(d\rho_P+m\rho_C\) is at least the left endpoint of the arc.

If \(E_C\le M(B-t)\) and \(E_P\le M(t+1)\), the weight is at most

\[
 M\{d(t+1)/p +m(B-t)/B\}=2M\kappa+o(1).
\]

Here \(p/t\sim\sqrt L\), and \((B-t)/B\sim1/(2L)\) uniformly. This contradicts the fixed margin to the arc and proves the assertion.

For the individual counts, \(J(t)=\lceil U(t)\rceil\) and \(K(t)=\lceil V(t)\rceil\) each advance by zero or one per integer step, since their real rates are strictly between zero and one. The lower gap is precisely \(J(t-1)=J(t)\) and the upper gap is \(K(t+1)>K(t)\). Thus their individual totals telescope. Over \(N\) successive steps they equal \((1+o(1))N/(2L)+O(1)\) and \((1+o(1))N/\sqrt L+O(1)\) by the uniform derivative estimates. Rounding each endpoint costs at most one, and the constructed \(N\) dominates \(L\).

Over a complete octave \([X,2X)\), the number of integer pivots satisfying **both** narrow observations is asymptotic to \(X/(2L^{3/2})\). Indeed the success region in the two ceiling differences is squeezed between rectangles with side lengths \((1\pm o(1))/(2L)\) and \((1\pm o(1))/\sqrt L\). Reflection on the unit circle converts the earlier rectangle discrepancy for \(U,V\) to the same discrepancy for both ceiling differences. Atoms on rectangle boundaries are bounded by taking arbitrarily small enlargements. The error \(O_k(XL^{-k})\) for fixed \(k>2\) is smaller than the leading count. Thus the two tests have the product of their individual proportions at this scale, despite intervals of polynomial length with no joint success. This octave count concerns the gap observations alone.

## How often the actual growing residue is small

On the two narrow observations the least nonnegative remainder of \(P(p)-P(B)+T(B)-2T(t)\) modulo \(B\) equals \(E_C+E_P\) itself. Write \(a=1/(2L)\) and \(Z_X=L^{3/5}(\log L)^{-1/5}\). There is an absolute \(c>0\) such that, uniformly for \(e^{-cZ_X}\le\eta\le1/2\), the number of pivots in \([X,2X)\) passing both gap tests and satisfying \(0<E_C+E_P\le\eta B\) is

\[
 (1+o(1))\frac{X}{2\sqrt L}
 \left[\eta^2-(\eta-a)_+^2\right],\qquad z_+=\max(z,0).
\]

The asymptotic also holds when one requires each excess to be positive. For \(\eta=o(1/L)\) the main term is \(X\eta^2/(2\sqrt L)\). For \(\eta L\to\infty\) it is \(X\eta/(2L^{3/2})\). The transition at scale \(1/L\) comes from the width allowed by the lower gap.

To see this, use coordinates \(u=\rho_C,\ v=\rho_P\), put \(a_t=(B-t)/B\), \(\lambda_t=p/B\). The region is \(0\le u<a_t,\ u+\lambda_t v\le\eta\). The prime gap restriction is automatic since \(\eta B<t+1\) for all large \(X\). Uniformly on the octave \(a_t/a\to1,\ \lambda_t/\sqrt L\to1\). Constant upper and lower enclosures of the two parameters give two trapezoids, possibly triangles. With constants \(a',\lambda'\) their areas are \([\eta^2-(\eta-a')_+^2]/(2\lambda')\), by integration in \(u\). Relative changes \(o(1)\) to \(a'\) and \(\lambda'\) change this area by \(o(1)\) relatively, uniformly even when \(\eta\) straddles \(a'\). This follows also from the integral of the decreasing height on \(0\le u\le\min(a',\eta)\).

Subdivide that horizontal range into \(\lceil L\rceil\) equal parts. Inner and outer sums of rectangle areas differ by \(O(1/L)\) times its area. The strengthened octave rectangle discrepancy is \(O(e^{-c_0Z_X})\), so all the rectangles together cost \(O(L e^{-c_0 Z_X})\) in normalized counts. Taking \(0<c<c_0/4\) makes this negligible compared with the smallest area in the stated range. Each zero coordinate contributes \(O(Xe^{-c_0Z_X})\), by a thin rectangle. This counts positive remainders much smaller than a typical sum increment. The unit scale where an exact zero might occur lies beyond the proved range. [Subexponential rectangle discrepancy](determinant241_bilateral.md)

## An exact finite check

With \(d=1,m=11\), the 117 consecutive indices from 985,198,052,661,286 to 985,198,052,661,402 have \(\{d\rho_P+m\rho_C\}\ge2/5\). At every index the upper bound from the two gap tests is below \(2/5\). Two of the indices have the prescribed nonprime gap and twenty have the prescribed prime gap, with no index in common. The verifier uses both actual prefix sums, checks the two gap definitions from neighboring sums and compares the rational weights exactly. [Verifier](check_coupled_pivot_gaps.py) · [Exact results](coupled_pivot_gaps.json) · [Prime-sum anchors](joint248_brackets.json)

Across the full 903,014 indices in the data, the lower test succeeds 13,366 times, the upper test 150,910 times, and both succeed 2,231 times. Among these joint successes, thresholds of \(B/2,B/16,B/128,B/256\) leave 1,113, 126, 3 and 1 pivots, respectively. The smallest normalized residue occurs at \(t=985198052870720\), where \(E_C=808287288642\) and \(E_P=652766773714\). The kernel-checked arithmetic criterion uses the numerator \(dB E_P+mpE_C\) modulo \(pB\) and compares it with the bound allowed by the two gaps. [Lean arithmetic criterion](GapObservationsAtAPivot.lean)
