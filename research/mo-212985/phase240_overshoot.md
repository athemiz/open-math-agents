# Advances of the two cutoffs between genuine prime prefixes

Write \(T(x)=x(x+1)/2\), \(P(x)=\sum_{q\le x,\ q\text{ prime}}q\), \(C=T-P\), and let \(p_i\) be the consecutive primes. Put \(Y_i=P(p_i)\). At a real target \(Y\) let \(A=\lceil a\rceil\), \(a=T^{-1}(Y)\), and let \(B\) be the least integer with \(C(B)\ge Y\). Write \(b=T^{-1}(Y+P(B))\), \(j=b-\pi(B)\), and \(J=B-\pi(B)=\lceil j\rceil\). The excesses are \(e_T=T(A)-Y\) and \(e_C=C(B)-Y\). At upper prime prefixes they are integers in \([0,A)\) and \([0,B)\) respectively. A hit means that both are zero. Subscripts designate targets \(Y_i\) unless specified otherwise.

## An exact test using the lower primes omitted by the cut

Take two upper prime prefixes with subscripts 0 and 1, in increasing order, and put \(h=B_0-A_0\) and \(E_i=e_{C,i}-e_{T,i}\). Let \(r_1<\cdots<r_m\) be the primes in \((B_0,B_1]\). If the actual integer cutoffs advance by the same amount, \(A_1-A_0=B_1-B_0=k>0\), then

\[
E_1-E_0=kh-\sum_{u=1}^m r_u. \tag{1}
\]

Both triangular increments are \(kA_0+T(k)\) and \(kB_0+T(k)\). Subtract their difference and the change of \(P(B)\) to get (1). If \(\sum r_u\ge kh+\max(A_1,B_0)\), neither endpoint can be a hit. A hit at the first endpoint would give \(E_1\le-A_1\), while a hit at the last would give \(E_0\ge B_0\). In particular it suffices that \(m\ge2\) and

\[
kh+\max(A_1,B_0)\le2(B_0+1). \tag{2}
\]

If \(m=1\) and \(r_1>kh\), a hit at the first endpoint forces \(e_{T,1}\ge r_1-kh\) and \(e_{C,1}<A_1+kh-r_1\). A hit at the last endpoint forces \(e_{C,0}\ge r_1-kh\) and \(e_{T,0}<B_0+kh-r_1\). These are one-sided tests using the actual prime in the interval.

When the counts advance equally, \(A_1-A_0=J_1-J_0=k>0\), the exact identity is instead

\[
E_1-E_0=kh+D,\qquad
D=\sum_{u=1}^m \#\{v:r_u<v\le B_1,\ v\text{ nonprime}\}. \tag{3}
\]

The \(v\)-th lower term, for \(1\le v\le k\), has value \(B_0+v\) plus the number of omitted primes preceding it. Summing gives (3). If \(B_0\ge3\), every omitted prime is odd, there is an even nonprime between each pair of successive omitted primes, and \(B_1\) is nonprime. Thus the \(u\)-th omitted prime has at least \(m-u+1\) nonprimes after it and at least \(u-1\) before it. Consequently

\[
\frac{m(m+1)}2\le D\le mk-\frac{m(m-1)}2. \tag{4}
\]

When \(h>0\), \(E\) strictly increases along a run of equal count advances. This allows a single zero in the run. Formula (1) uses advances of \(B\) itself, for which the sign can reverse.

Two genuine controls can be reproduced with `python work/phase240_controls.py`. In the pair \(p_0=113,p_1=137\) the cutoff triples \((A,B,(e_T,e_C))\) are \((56,65,(3,51))\) and \((63,72,(28,1))\). The two omitted primes are 67 and 71 and (2) holds with left side 128 and right side 132. The difference in (1) is \(-75\). For \(p_0=11,p_1=13\), the cutoff triples are \((7,9,(0,0))\) and \((9,12,(4,9))\). This time the two count advances are 2, the omitted prime is 11, and the one lower term beyond it is 12. Thus (3) gives \(2\cdot2+1=5\).

## Uniform estimates for genuine upper jumps

Put \(\Phi=a-j\). At a transition of \(B\) that omits prime terms, the right-limit jumps in \(b\) and \(\pi(B)\) coincide. In fact at the previous level the new real triangular inverse is the last integer before the next nonprime. The resulting \(\Phi\) is continuous and on each smooth piece

\[
\Phi'(Y)=\frac{b-a}{(a+1/2)(b+1/2)}.
\]

This is the same real phase as in the earlier derivation. Only its sampled, rounded consequences below are new. [Integer levels at prime endpoints](IntegerLevelsAtPrimeEndpoints.md)

The classical prime number theorem with remainder and partial summation give \(P(x)=x^2/(2\log x)(1+O(1/\log x))\). Axler's short-interval estimate gives \(p_{i+1}-p_i\ll p_i/(\log p_i)^3\), which also bounds backward gaps locally. On \([X,2X]\) write \(L=\log X\). Uniformly over the upper prime jumps there, \(a\sim b\sim B\sim p_i/\sqrt L\) and \(b-a=2P(B)/(a+b+1)\sim B/(2L)\). Through an upper jump the target lies between two asymptotically equal upper prefix sums, which makes these estimates uniform throughout the jump as well. Integrating the derivative and using the exact triangular difference for the upper increment gives

\[
\Phi_{i+1}-\Phi_i=\frac{1+o(1)}{2\sqrt L},\quad
a_{i+1}-a_i=\frac{2p_{i+1}}{a_{i+1}+a_i+1}=\sqrt L+O(L^{-1/2}),\quad
j_{i+1}-j_i=\sqrt L+O(L^{-1/2}). \tag{5}
\]

The estimate for \(a_{i+1}-a_i\) uses the pointwise approximation \(a_i=p_i/\sqrt{\log p_i}\,(1+O(1/L))\). The same formulas hold in any fixed bounded enlargement of the octave. [Axler, prime-counting estimates (1.2)–(1.4)](https://numdam.org/item/10.5802/jtnb.1081.pdf) and [Axler, short intervals, Theorem 4](https://math.colgate.edu/~integers/s52/s52.pdf)

As a consequence, uniformly over at most \(c\sqrt{\log p}\) consecutive upper jumps starting at a large prime \(p\), for any fixed \(c<2\), equal raw advances of size \(k\) satisfy (2). Indeed \(k\le(c+o(1))L\), \(h\sim B_0/(2L)\), and \(A_1/B_0\to1\). Thus if at least two actual lower primes are omitted in such an equal-advance interval, both endpoints are excluded at arbitrarily large height. This criterion only covers intervals with the stated equal advances and omitted primes.

## Limiting mismatch frequencies on selected octaves

Let \(\alpha=(\sqrt5-1)/2\) and \(X_n=\exp((n+\alpha)^2)\). Consider upper steps whose endpoints are both in \([X_n,2X_n]\). The proportions with \((A_{i+1}-A_i)-(J_{i+1}-J_i)\) equal to \(+1\), \(-1\), and 0 tend, respectively, to

\[
\alpha(1-\alpha),\qquad \alpha(1-\alpha),\qquad 1-2\alpha(1-\alpha). \tag{6}
\]

The same limits hold with \(B\) in place of \(J\). In particular the first two limiting proportions are each \(\sqrt5-2\).

To prove this, write \(L=\log X_n\) and \(N\sim X_n/L\) for the number of steps. The second and third increments in (5) have common integer part \(n\) for sufficiently large \(n\). The first increment implies that \(\{\Phi_i\}\) is uniformly distributed in the limit along the octave. For a fixed subinterval \([u,v]\subset[0,1]\), each fully traversed unit contains \((v-u+o(1))2\sqrt L+O(1)\) samples in the subinterval and \((1+o(1))2\sqrt L+O(1)\) in the full unit. The monotone traversal has \(\asymp N/\sqrt L\) such units, and the two incompletely traversed ones have \(O(\sqrt L)\) samples.

There is joint limiting uniform distribution of \((\{a_i\},\{\Phi_i\})\). Partition the steps into blocks of Fibonacci length \(F\asymp L^{1/4}\), discarding fewer than \(F\) steps. Over a block, \(\Phi\) changes by \(O(F/\sqrt L)=o(1)\). The \(a_i\) phases are within \(O(F/\sqrt L)\) of the rotation by \(\alpha\) from the starting point, by (5). If \(u/F\) is the Fibonacci convergent (with numerator coprime to \(F\)), then \(|\alpha-u/F|<1/F^2\), so the rotation is within \(1/F\) of a translated uniform grid on these \(F\) steps. The proportion in any fixed first-coordinate interval tends to its length uniformly over the blocks. For a fixed rectangle, count the blocks whose \(\Phi\) phases lie entirely inside the second interval. The only excluded blocks that could contribute have phases within \(O(F/\sqrt L)\) of the endpoints. Their total fraction is \(o(1)\) by the one-dimensional conclusion applied to fixed arbitrarily small neighborhoods of those endpoints. This proves the joint limit. In particular, because \(\{j_i\}=\{a_i-\Phi_i\}\), the first and lower phases \((\{a_i\},\{j_i\})\) are jointly uniform as well. The map of the two unit circles preserves area and the preimages of rectangles have boundary of area zero.

Apart from phases within \(O(L^{-1/2})\) of 0 or \(1-\alpha\), each ceiling increment is \(n+1\) if its starting phase is in \((1-\alpha,1)\), and \(n\) otherwise. Joint uniformity makes the discarded fraction \(o(1)\) and proves (6). To replace \(J\) with \(B\), observe that the number of steps with any lower prime omitted is at most the total number omitted, which is at most \(\pi(B_{\mathrm{last}})\ll X_n/L^{3/2}=o(N)\).

## Bilateral resonance at a possible hit

For a central prime \(p=p_i\), use \(L=\log p\) in this paragraph and put \(\lambda=p/(A_i+1/2)\). For a positive integer \(r\le L^{1/4}\), let \(W^+=Y_{i+r}-Y_i\) and \(W^-=Y_i-Y_{i-r}\). These are exact sums of \(r\) actual upper primes. The short-interval estimate on consecutive primes gives \(W^\pm=rp+O(r^2p/L^3)\). For the positive increments in each direction put \(d_a^\pm=\pm(a_{i\pm r}-a_i)\), \(d_j^\pm=\pm(j_{i\pm r}-j_i)\). The exact identity \(W^\pm=(a_i+1/2)d_a^\pm\pm(d_a^\pm)^2/2\), and \(|A_i-a_i|<1\), give uniformly

\[
d_a^\pm=r\lambda+O\!\left(\frac{r^2}{L^{5/2}}+\frac{r^2 L^{3/2}}p\right)
           =r\lambda+o(r/\sqrt L),\qquad
d_a^\pm-d_j^\pm=(1+o(1))\frac{r}{2\sqrt L}. \tag{7}
\]

At a hit the forward integer advances are the ceilings of the two real increments and the backward advances are their floors. Any difference of the two integer counts forces an integer between \(d_j^\pm\) and \(d_a^\pm\), with the endpoint inclusion determined by the direction. Thus any observed cumulative mismatch at a candidate hit requires

\[
\|r\lambda\|\le (1/2+o(1))r/\sqrt L. \tag{8}
\]

For the selected octaves \(\lambda=n+\alpha+O(L^{-1/2})\) uniformly. The inequality \(\|r\alpha\|\ge1/(3r)\) follows by evaluating \(x^2+x-1\) at the nearest fraction to \(\alpha\) of denominator \(r\). Its absolute value is at least \(1/r^2\), while the distance to the other root is less than 3. Choose a sufficiently small absolute \(c_0>0\). Then for all integers \(1\le r\le c_0 L^{1/4}\), \(\|r\lambda\|\) exceeds the bound in (8). Hence at a hit in the octave all cumulative advances agree for \(A\) and \(J\) up to this radius, in both directions. Taking differences also gives agreement of every successive step in that bilateral run. For (B) itself the amount by which it advances more is exactly the number of lower primes omitted.

There are also arbitrarily late genuine upper prefixes with strictly positive excesses \(e_T/A,e_C/B<L^{-M}\) for any fixed \(M>1/4\), and with the same bilateral run of matching count advances. The established discrepancy theorem supplies such positive excesses in every sufficiently large octave, including the selected ones. Here the initial ceiling distances \(\rho_a=A_i-a_i\) and \(\rho_j=J_i-j_i=B_i-b_i\) are \(O(L^{-M})\), by the triangular difference. The rounded forward advances are \(\lceil d_a^+-\rho_a\rceil,\lceil d_j^+-\rho_j\rceil\) and the backward advances are \(\lfloor d_a^-+\rho_a\rfloor,\lfloor d_j^-+\rho_j\rfloor\). By reducing \(c_0\) once if necessary, the separation from the nearest integer in (7) is \(\gg1/r\), whereas the additional shifts \(O(L^{-M})\) are \(o(1/r)\) uniformly on the run. The same reasoning therefore gives equal count advances. Arbitrarily accurate fixed inverse powers of the logarithm, together with these equal advances, permit genuine false positives at unbounded height. [Discrepancy at triangular indices, primes with two small positive excesses](DiscrepancyAtTriangularIndices.md)

Even the equal advances of \(A\) and \(B\) themselves can persist near a false positive. Fix \(0<\gamma<1/4\) and apply the prime-free interval construction in the congruence result with modulus 2. It puts the lower cutoff in the middle half of a true composite interval of length \(\gg L\), with both positive excess ratios at most \(L^{-\gamma}\). Each center has \(\lambda=4n+2\alpha+O(L^{-1/2})\), where \(\|2r\alpha\|\ge1/(6r)\). For \(r\le c_1 L^\gamma\), a sufficiently small fixed \(c_1\) ensures that this Diophantine separation exceeds the combined detuning and starting shifts in (7). The cumulative target changes there are \(O(L^\gamma p)=o(BL)\), less than the distances in target value to the ends of the composite interval. Indeed, between each midpoint cutoff and either end there are \(\gg L\) consecutive nonprimes of size \((1+o(1))B\). Thus no lower primes are omitted throughout the bilateral run. This gives actual false positives with equal raw advances for \(\gg L^\gamma\) steps on both sides. [Congruences near the three sums, fixed-modulus construction](CongruencesNearTheThreeSums.md)

These tests restrict a joint zero at a specified prime using its neighboring prime prefixes. They leave open the case of an isolated zero with the required local advances and sums.
