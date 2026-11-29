# Bilateral returns in prime rank and the integer curvature test

Let \(p_i\) be the successive primes, \(Y_i=P(p_i)\), and \(T(x)=x(x+1)/2\). Let \(C(B)=T(B)-P(B)\), and let \(B(Y)\) be the first nonprime cutoff to reach \(Y\). Write \(a(Y)=T^{-1}(Y)\), \(b(Y)=T^{-1}(Y+P(B(Y)))\), and \(j(Y)=b(Y)-\pi(B(Y))\). The upper integer cutoff is \(A=\lceil a\rceil\), and \(J=B-\pi(B)=\lceil j\rceil\) counts the lower terms through \(B\). A hit means \(A=a\) and \(J=j\), equivalently \(T(A)=C(B)=Y_i\). As in the preceding note, \(j\) is continuous across a skipped prime because \(b\) and \(\pi(B)\) have equal jumps. Its derivative between transitions is \(1/(b+1/2)\). [Real cutoff identities](phase240_overshoot.md)

## Linearization and which returns follow from Dirichlet

Fix a center \(p=p_i\), \(Y=Y_i\), \(L=\log p\), and put

\[
\lambda=\frac{p}{a(Y)+1/2},\qquad \mu=\frac{p}{b(Y)+1/2}.
\]

Uniformly for integer \(|r|\le R\), if \(W\) bounds \(|p_{i+s}-p|\) for all \(|s|\le R\) and \(W=o(p)\), then for \(R\sqrt L=o(p/\sqrt L)\) one has

\[
\begin{split}
 a(Y_{i+r})-a(Y)&=r\lambda+O\left( \frac{|r| W\sqrt L}{p}+\frac{r^2 L^{3/2}}p\right),\\
 j(Y_{i+r})-j(Y)&=r\mu+O\left( \frac{|r| W\sqrt L}{p}+\frac{r^2 L^{3/2}}p\right). \tag{1}
\end{split}
\]

Indeed \(Y_{i+r}-Y_i=rp+O(|r|W)\) for the genuine prime sums, with the center prime included on the backward side only. For the lower estimate, throughout the interval of targets the raw lower cutoff moves by \(O(|r|\sqrt L+1)\). Each lower term in that interval has size \(\asymp p/\sqrt L\), and consecutive nonprimes differ by at most two. The cutoff estimate bounds the change of \(b\), including its jumps. Integrating the derivative over its smooth pieces changes the first-order approximation by \(O(r^2 L^{3/2}/p)\) for \(|r|\ge1\). The upper estimate uses the same integral with the smooth triangular inverse. Also \(\lambda,\mu\sim\sqrt L\), \(\lambda-\mu\sim 1/(2\sqrt L)\).

For an integer parameter \(H\), Dirichlet's boxes in two dimensions give integers \(1\le q\le H^2\), \(u,v\), with \(|q\lambda-u|,|q\mu-v|\le H^{-1}\). This approximates phases by **nearest integers**, permitting signed residuals in the two sums. The linear errors at the two symmetric endpoints have opposite signs. Dirichlet's statement therefore gives no bilateral assertion about the *positive canonical* excesses measured to the ceilings.

The pointwise power scale is available. The closing estimate on p. 562 of Baker, Harman and Pintz gives \(\gg p^{21/40}/L\) primes in an interval of length \(p^{21/40}\) immediately above \(p\). Apply their estimate below \(p\) from \(p-2p^{21/40}\) to obtain the same lower bound there. Consequently for \(R\le p^{19/40}\) one can take \(W=2p^{21/40}\) in (1). Choose \(H=\lfloor p^{19/120}L^{-1/6}\rfloor\) and apply (1) for \(r=kq\) with \(|k|\le H\). Then \(R\le H^3\), both errors in (1) are \(O(|k|/H)\), and at a hit the real indices lie within \(O(|k|/H)\) of \(A+ku,J+kv\). For the nonprime sum use the actual nonprime whose count is \(J+kv\). For fixed \(k\), the resulting signed sum residuals are \(O(|k|p^{101/120}L^{-1/3})\) in each sum. To see the passage from phase to sum, the inverse of \(j\) has derivative \(b+1/2\asymp p/\sqrt L\) on a neighboring unit interval, with integral \(j\) exactly at a nonprime prefix. The upper map is just \(T\). [Baker, Harman and Pintz, last estimate on p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

In fact the **centered** sum residuals obey the same polynomial-precision bounds at every genuine prime. At any center, (1) and Dirichlet put the two phases at ranks \(i+kq\) within \(O(|k|/H)\) of \(a(Y)+ku,j(Y)+kv\). Let \(\mathcal C\) be the inverse of \(j\). The centered residuals for the integer lifts are

\[
 T(A+ku)-T(A)-(Y_{i+kq}-Y_i),\qquad
 \mathcal C(J+kv)-\mathcal C(J)-(Y_{i+kq}-Y_i).
\]

For the first, shifting the base of the triangular increment from \(a(Y)\) to \(A\) changes it by \((A-a(Y))ku\), of magnitude at most \(|ku|\). For the second, shifting the base from \(j(Y)\) to \(J\) changes the increment by the difference of two integrals of \(\mathcal C'\) over intervals of length \(J-j(Y)<1\), separated by \(kv\). The derivative values differ by \(O(|kv|+1)\) because consecutive nonprimes have spacing at most 2. This also follows by locating \(b(\mathcal C(s))\) within one of the integer cutoff of rank \(\lceil s\rceil\). The error from the final phase approximation costs \(O(|k|B/H)\) by the size of the derivatives. Both costs of shifting the base are smaller, since \(u,v\ll H^2\sqrt L\) and \(H^3 L/p\to0\). Thus centered residuals and their second differences have this precision even when both original excesses are large. The center being a hit makes the bounds apply to the uncentered residuals as well.

## Exact second differences

For a fixed positive stride \(q\), let \(Y_\pm=Y_{i\pm q}\), and let \(B_\pm\) be the nonprime cutoffs of ranks \(J\pm v\). Write

\[
 D_q=Y_++Y_--2Y_i=\sum_{s=1}^q(p_{i+s}-p_{i-q+s}).
\]

This is even when the primes in the window are odd, and \(D_q\ge2q^2\) by prime spacing. Put \(R_{T,\pm}=T(A\pm u)-Y_\pm\), \(R_{C,\pm}=C(B_\pm)-Y_\pm\), and put the analogous residuals at the center. For each omitted lower prime in \((B,B_+]\), count nonprime terms after it in that interval and sum these contributions to get \(M_+\). For each omitted lower prime in \((B_-,B]\), count nonprime terms before it in that interval and sum to get \(M_-\). Then

\[
\begin{aligned}
 \Delta^2R_T&=u^2-D_q,\\
 \Delta^2R_C&=v^2+M_++M_--D_q,\\
 \Delta^2(R_C-R_T)&=v^2-u^2+M_++M_- , \tag{2}
\end{aligned}
\]

where \(\Delta^2R=R_++R_--2R_0\). To obtain the lower difference, the true forward sum is \(vB+v(v+1)/2+M_+\). In reverse order starting at \(B\), the true backward sum is \(vB-v(v-1)/2-M_-\), since each omitted prime decreases the subsequent terms by one. Subtracting proves (2). These identities also hold at a false center, with its actual two residuals in the central term.

For a small exact check, take \(q=1,u=v=2\). At the hit \(p=11\), \((A,B,B_-,B_+)=(7,9,6,12)\) and \((D_q,M_+,M_-)=(2,1,0)\), yielding \((\Delta^2R_T,\Delta^2R_C)=(2,3)\). At \(p=13\) the corresponding tuples are \((9,12,9,15)\), \((4,2,1)\), and \((0,3)\). This checks the sign and direction of both omission moments using the actual prefixes.

With Dirichlet lifts, \(u^2-v^2\sim q^2\) at the power choice of \(H\), by the asymptotics for \(\lambda\) and \(\mu\). On the scale above, the errors in (2) are bounded by \(O(B/H)\). The geometry of the true lower terms gives \(0\le M_++M_-\le2v^2\), since at most \(v\) primes can be omitted in each interval once all primes are odd. So the scale of the ordinary lower prime-prefix curvature is at most \(O(q^2L)\). Even this larger scale satisfies

\[
 \frac{q^2 L}{B/H}\ll\frac{H^5 L^{3/2}}p=p^{-5/24+o(1)}. \tag{3}
\]

The determinant of the three rows \((1,i-q,Y_-),(1,i,Y_i),(1,i+q,Y_+)\) is exactly \(qD_q\). The corresponding determinant for triangular integer lifts is \(q u^2\). Cancelling the guaranteed factor \(q\) therefore recovers the integer \(D_q-u^2\) with the error in (2), which grows without bound. Evenness of \(D_q\) only gives a congruence modulo 2. Fixed higher differences of the upper ordinates cancel the quadratic and amplify the bound by at most \(2^d\) at order \(d\), with no improvement to integral accuracy.

Even to make the \(q^2\) term dominate the error \(B/H\), one needs \(Hq^2\gg B\), hence \(H\gg B^{1/5}\) up to constants, since \(q\le H^2\). This exceeds the power parameter above. It is also the scale at which an approximation using only straight lines must address quadratic phase drift, whose generic size is \(q^2/A\). If \(M_++M_-=0\), sufficiently small *absolute* errors compared with \(q^2\) would indeed exclude a hit by (2), but the errors in (3) do not reach that regime. With omissions the exact moment enters the same comparison and requires further control.

For the upper ordinary curvature, the comparison is between \(D_q/q^2\), an average of the true gaps with triangular weights, and \(u^2/q^2=L-1/2+o(1)\). The latter follows from \(2P(p)=p^2(L^{-1}+(2L^2)^{-1}+O(L^{-3}))\) and the Dirichlet approximation. An estimate of \(D_q/q^2\) with relative error \(o(1)\) around \(L\) would still miss this constant gap. An integer rigidity argument based on the absolute value of \(D_q-u^2\) would require precision on the mean of order \(q^{-2}\). With the power choice above, the residual error estimate on that mean has scale \(B/(Hq^2)\), which is of order \(p^{5/24}L^{1/3}\) even at the largest allowed \(q\). [Two-term prime-prefix expansion](ThreeWayCurvatureBound.md)

### The sign of the true upper curve can change at any fixed stride

For \(d_a^+=a(Y_+)-a(Y_i)\) and \(d_a^-=a(Y_i)-a(Y_-)\), the exact triangular difference gives

\[
 D_q-(d_a^-)^2=(d_a^+-d_a^-)\left(a(Y_i)+\tfrac12+\tfrac12(d_a^++d_a^-)\right).
\]

For any fixed \(q\ge1\), \((d_a^-)^2\sim q^2 L\). The bounded-cluster theorem supplies infinitely many centers with \(2q+1\) consecutive primes in a bounded interval, so \(D_q\) is bounded there and the curvature is negative. On the other hand, \(D_q\ge q(p_{i+1}-p_i)\), and arbitrarily large normalized central gaps force positive curvature infinitely often. This concerns fixed \(q\) and gives no sign theorem for increasing Dirichlet strides or a center conditioned on being a hit. The earlier chord results on intervals of power length require longer spans and do not imply a pointwise sign here. [Maynard, bounded prime clusters](https://arxiv.org/abs/1311.4600), [Ford, Green, Konyagin, Maynard and Tao, large gaps](https://arxiv.org/abs/1412.5029), [Earlier results on the signs of long chords](OppositeCurvaturesAtPrimeNonprimeOverlaps.md)

## Genuine false centers with subexponentially accurate bilateral returns

There is an independent way to see a limitation of a criterion involving only signed phase recurrence. Put \(V=(\log X)^{3/5}(\log\log X)^{-1/5}\). There are absolute positive constants \(c_1,c_2\) such that each sufficiently large octave \([X,2X]\) contains \(\gg Xe^{-c_1 V}/\log X\) genuine upper primes with both central excesses positive and with a bilateral progression of \(\lfloor e^{c_2 V}\rfloor\) points on each side, with stride \(q\le e^{4c_2 V}\). The phase distance from the same symmetric integer lifts is \(O(e^{-c_2 V})\) on the whole progression.

To prove the central assertion, start with the zero-free region remainder \(\pi(x)=\operatorname{li}(x)+O(xe^{-cV_x})\). Partial summation and shrinking \(c\) gives the analogous weighted remainder \(P(x)=I(x)+O(x^2e^{-c'V_x})\), where \(I(x)=\int_2^x t/\log t\,dt\). For the integral remainder, split the partial summation integral at \(\sqrt x\) and use \(V_t\gg V_x\) above it. Define \(U(t),F(t)\) as the linearly interpolated counts of nonprimes and primes reaching \(T(t)\). At \(t\asymp X/\sqrt{\log X}\), the argument of the earlier discrepancy proof gives

\[
 U'(t)=u_0(\log t)+O(e^{-c_0V}),\qquad F'(t)=v_0(\log t)+O(e^{-c_0V}) \tag{4}
\]

almost everywhere. In that proof the only remainder-dependent loss in passing to the smooth inverse and differentiating is polynomial in \(\log X\). Explicitly the smooth inverse derivatives in the lower and upper equations have sizes \(\asymp t\) and \(\asymp t/\sqrt{\log X}\) respectively. The errors from the bracket between two actual successive terms cost at most \(O(t+p)\) in those equations. This proves (4) after shrinking \(c_0\). [Bellotti, p. 3](https://arxiv.org/pdf/2306.10680#page=3), [Discrepancy at triangular indices](DiscrepancyAtTriangularIndices.md)

For completeness, the parameters in the discrepancy proof can grow exponentially in \(V\). Use Fourier cutoff \(D=e^{\sigma V}\), bad slope width \(\delta=e^{-6\sigma V}\), and block length \(N=e^{8\sigma V}\), with integer floors where needed and \(0<\sigma<c_0/12\). The smooth derivatives satisfy \(v_0'\asymp-(\log X)^{-3/2}\) and \((u_0'/v_0')'\asymp(\log X)^{-3/2}\). For each frequency \((d,e)\ne(0,0)\) with \(|d|,|e|\le D\), the set where \(d u_0+e v_0\) is within \(\delta\) of an integer has logarithmic length \(O(((\log X)^3+D)\sqrt\delta)\) in \(O(D+1)\) intervals. Indeed, if \(d\ne0\) the set where \(|e+d u_0'/v_0'|\ll (\log X)^{3/2}\sqrt\delta\) has length \(O((\log X)^3\sqrt\delta)\) by the ratio derivative. Outside it the slope derivative has magnitude \(\gg\sqrt\delta\) in at most two monotone pieces. Each meets \(O(D+1)\) nearby integers. If \(d=0\), the magnitude bound is available throughout. On good blocks a geometric sum with normalized size \(O(1/(N\delta))\) approximates the true Fourier sum, with normalized error \(O(D N e^{-c_0 V}+D N^2\sqrt{\log X}/X)\) by (4) and the variation in the smooth step. Divide the bad interval lengths by the logarithmic length of the fixed ratio band. Padding the \(O(D+1)\) bad intervals by two blocks adds \(O(D N\sqrt{\log X}/X)\) to their normalized length. The choices give normalized Fourier sums \(O(e^{-2\sigma V+o(V)})\). The two-dimensional discrepancy inequality therefore gives discrepancy \(O(e^{-\sigma V})\), since the sum of frequency weights grows polynomially in \(V\).

Take \(\eta=e^{-\sigma V/4}\). On \(1.1X/\sqrt{\log X}\le t\le1.7X/\sqrt{\log X}\), count the points with \(\{U(t)\}\in(\eta/8,\eta/4)\) and \(\{F(t)\}\in(\eta/(2\sqrt{\log X}),3\eta/(4\sqrt{\log X}))\). The rectangle has area \(\asymp \eta^2/\sqrt{\log X}\), larger than the discrepancy. If \(P(p),C(B)\) are the integer lower prefixes for these interpolated counts, then \(P(p)<C(B)<T(t)\). In fact their subtractions from \(T(t)\) are the respective fractional counts times the actual next terms \(\sim t\) and \(\sim t\sqrt{\log X}\). Both positive excesses relative to \(P(p)\) are less than \(\eta t\), and \(A=t,B\) are the first integer cutoffs reaching \(P(p)\) because each excess is smaller than the last term. The values of \(p\) belong to \([X,2X]\) by inversion, and different \(t\)'s give distinct \(p\)'s by uniqueness of \(A\). There are \(\gg X\eta^2/\log X\) of them. This uses actual prime and nonprime terms throughout.

Shrink \(\sigma\) further if necessary. In (1) the prime number theorem remainder supplies a consecutive gap bound \(O(p e^{-c_0 V})\), after absorbing the prime density factor and shrinking \(c_0\). More explicitly, subtract \(\pi(p)\) from \(\pi(p+p e^{-c_0 V})\) and compare the main term and remainder. Thus one may take \(W\ll R p e^{-c_0 V}\) on a subexponential rank window. Let \(H=\lfloor e^{\sigma V/8}\rfloor\) and \(K=\lfloor e^{\sigma V/16}\rfloor\). Apply the same Dirichlet approximation at each false center using its actual real slopes. For \(|k|\le K\), (1) has errors \(o(e^{-\sigma V/16})\) since \(R=K H^2\ll e^{5\sigma V/16}\). The cumulative linear errors are at most \(K/H=O(e^{-\sigma V/16})\). The central phase distances to \(A,J\) are \(O(\eta)\). It follows that the two real phases at ranks \(i+kq\) have distance \(O(e^{-\sigma V/16})\) from \(A+ku,J+kv\), for every \(|k|\le K\). The absolute signed sum residuals are \(O(B e^{-\sigma V/16})\). The count and lengths claimed above hold with \(c_1=\sigma/2\), \(c_2=\sigma/16\), and the precise stride bound \(q\le e^{4c_2V}\).

Thus near coincidence and bilateral signed phase recurrence coexist for genuine prefixes at unbounded height. The power-accuracy statement for a hypothetical hit is stronger than this false-center construction. The exact second differences explain why the available pointwise power errors still do not yield an all-height contradiction by comparing the usual integer curvatures or determinants. Any such extension needs additional information on the centered upper prime moments, on the omitted lower primes, or on a growing congruence that improves the integrality threshold.
