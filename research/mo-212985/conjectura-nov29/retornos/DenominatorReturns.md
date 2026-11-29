# Bilateral returns and the reduced rank period

An exact common value forces a computable number of symmetric near returns in prime rank. The lower bound depends on the reduced period of the two linear slopes \(2p/(2t+1)\) and \(p/B\). A large common divisor of \(2t+1\) and \(B\) increases the guarantee. With the available curvature and prime-span estimates, the guaranteed returns occur at tolerances above the range of the existing density bound.

## Exact period and residue count

Let \(P_i\) sum the first \(i\) primes, \(C(B)\) sum the positive nonprimes through its last term \(B\), and \(T(t)=t(t+1)/2\). Suppose \(P_i=T(t)=C(B)=Y\) and \(p=p_i\). Define

\[
A=2t+1,\qquad g=\gcd(A,B),\qquad L_0=AB/g.
\]

Assume \(\gcd(p,AB)=1\). This holds at the example \(Y=28\) and at every sufficiently large candidate by the prime number theorem, which gives \(A\sim2p/\sqrt{\log p}\) and \(B\sim p/\sqrt{\log p}\). The displacement map

\[
r\longmapsto (2pr\bmod A,\;pr\bmod B)
\]

has exact period \(L_0\). Its image consists of the pairs \((x,y)\) with \(x\equiv2y\pmod g\). Necessity follows by reducing the two residues modulo \(g\), and sufficiency follows from the Chinese remainder theorem after inverting the multipliers. The integral lattice in the two residue coordinates has determinant \(g\). The three-dimensional displacement lattice in coordinates \((r,2pr-Au,pr-Bv)\) has determinant \(AB\).

For an integer \(d\ge0\) with \(2d<A\) and \(d<B\), the one-sided rectangle \([0,2d]\times[0,d]\) contains exactly

\[
N_g(d)=d+1+2\sum_{j=0}^d \left\lfloor\frac{2j}{g}\right\rfloor
\tag{1}
\]

of the compatible residue pairs. For fixed \(y=j\), the admissible \(x\) are \(2j+gk\) within the stated interval. There are \(1+\lfloor2j/g\rfloor+\lfloor2(d-j)/g\rfloor\) of them. These give (1) after summing. Since \(g\) is odd, write \(d=qg+s\) and \(h=(g-1)/2\). Then the floor sum in (1) equals \(gq(q-1)+qh+2q(s+1)+\max(0,s-h)\). In particular \(N_g(d)\asymp(d+1)(1+d/g)\), with uniform positive constants.

The equality at the center gives two further restrictions. With \(s_0=B-t\),

\[
g=\gcd(B,2s_0-1)\le2s_0-1,
\qquad g^2\mid 8P_i+1,
\qquad g^2\mid 8P(B)-4B-1,
\tag{2}
\]

where \(P(B)\) is the sum of the primes through \(B\). Indeed \(8P_i+1=A^2\), and \(8P(B)-4B-1=4B^2-A^2\) follows from \(P(B)+T(t)=T(B)\). In particular \(g\mid8P(B)-1\).

The difference of the two slopes has a possibly shorter period. Put \(m_0=(2B-A)/g\) and \(h_0=\gcd(m_0,g)\). Since \(A/g\) and \(B/g\) are coprime and \(A/g\) is odd, \(\gcd(m_0,(A/g)(B/g))=1\). Therefore the reduced denominator of \(p(2B-A)/(AB)\) is \(L_0/h_0\). This is still at least \(AB/(2B-A)\), since \(gh_0\le 2B-A\). At a sufficiently large coincidence this lower bound has order \(p\sqrt{\log p}\).

## From the rectangle to genuine signed returns

In the cyclic group of ranks modulo \(L_0\), average over all translates of the set of the \(N_g(d)\) compatible rectangle points. The average number of integer ranks in \(\{0,\ldots,R\}\) covered by a translate is \((R+1)N_g(d)/L_0\). The count includes each integer rank even when ranks repeat modulo \(L_0\). A translate attains at least the ceiling of this average. Subtract the least covered integer rank from all the others. This gives at least

\[
K=\left\lfloor\frac{(R+1)N_g(d)-1}{L_0}\right\rfloor
\tag{3}
\]

distinct positive ranks \(r\le R\) with lifts \((u,v)\) satisfying

\[
|2pr-Au|\le2d,\qquad |pr-Bv|\le d.\tag{4}
\]

The bounds follow by taking the difference between the ordinary integer representatives of the rectangle, which are unique for each coordinate under the width hypotheses. Each \(r\) gives the same lifts with the opposite signs at rank \(-r\).

Let \(b_v\) be the nonprime at displacement \(v\) from \(B\) in nonprime rank. Assume \(i>R\) and that all lifted indices exist, with the lower terms at least 4. It suffices to require \(t\ge U\) and \(B-2V\ge4\), where

\[
U=\left\lfloor\frac{2pR+2d}{A}\right\rfloor,
\qquad V=\left\lfloor\frac{pR+d}{B}\right\rfloor.
\]

Set \(W=\max(p_{i+R}-p,\,p-p_{i-R})\). The exact signed increments are

\[
T(t+u)-Y=Au/2+u^2/2,
\quad C(b_v)-Y=Bv+R_v,
\quad P_{i+r}-Y=pr+E_r.
\]

Here \(0\le E_r\le |r|W\), and \(0\le R_v\le |v|(|v|+1)\) because consecutive nonprimes differ by at most two. At either sign of each rank from (3), both true distances are at most

\[
D_0=d+\max\{RW,\;U^2/2,\;V(V+1)\}.
\tag{5}
\]

This uses that the difference of two nonnegative corrections is at most their maximum in absolute value. The distances are signed before taking absolute values. The statement also applies to centered increments when only \(T(t)=C(B)\) is known. In that case the actual central prime surplus must be added to compare with an unshifted prime sum. The simultaneous Dirichlet argument in `SymmetricReturnsAroundAHit.md` yields an arithmetic progression of returns with error increasing along the progression. Formula (3) counts distinct ranks at one tolerance and retains the exact reduced period.

## Explicit condition on a possible remaining coincidence

Suppose a rank neighborhood \([i-R,i+R]\) contains at most \(M\) prime prefixes within an absolute tolerance \(D\) of *both* lower sequences. For a possible exact center with \(D\ge D_0\), let \(J=\lfloor(M-1)/2\rfloor\). The required \(1+2K\) distinct prime prefixes in that neighborhood give

\[
(R+1)N_g(d)\le(J+1)L_0,
\qquad
g\le\frac{(J+1)AB}{(R+1)(d+1)}.
\tag{6}
\]

In particular a neighborhood containing only the center at tolerance \(D\) excludes it as an exact center whenever \((R+1)N_g(d)>L_0\). This gives an explicit exclusion test for a proposed center using verified information about its neighborhood. An isolated exact coincidence can still have a neighborhood with many nonzero signed errors less than \(D\).

The determinant restricts the directions of such returns. For three vectors \((r_j,u_j,v_j)\) satisfying (4), put \(x_j=2pr_j-Au_j\) and \(y_j=pr_j-Bv_j\). Subtract the appropriate multiples of the first column to get

\[
AB\det[r,u,v]=\det[r,x,y],\qquad |\det[r,x,y]|\le 8R d^2.
\]

For the bound, the maximum absolute determinant after scaling the three columns to \([-1,1]\) is at a vertex, by multilinearity. At a vertex the determinant is a multiple of four by subtracting the first row from the other rows, and has absolute value below eight by Hadamard's inequality. Thus if \(8Rd^2<AB\), all the displacement vectors lie in one rational plane through the origin. If \(4d<g\), they lie in the specific plane \(Au=2Bv\), since \(x-2y\) is divisible by \(g\) and its absolute value is at most \(4d\). The vectors guaranteed by (3) lie in that plane already when \(2d<g\), since all rectangle representatives then satisfy \(x=2y\). On the plane, the exact one-dimensional condition is \(\min_{h\in\mathbb Z}|pr-L_0h|\le d\), with \(u=2Bh/g\) and \(v=Ah/g\).

For actual sum errors \(e_T=T(t+u)-P_{i+r}\) and \(e_C=C(b_v)-P_{i+r}\), the upper prime curvature cancels in the difference and leaves the exact relation

\[
2(e_T-e_C)=Au-2Bv+u^2-2R_v.
\]

Thus any actual \(D\)-return with \(|u^2-2R_v|+4D<g\) has \(Au=2Bv\), so \(v\) must be a multiple of \(A/g\). If this hypothesis holds at both signs for the same lifts, then \(|R_v-R_{-v}|\le4D\). The omitted primes determine this difference. A center equality alone supplies no pointwise estimate for their imbalance sufficient to make that last inequality fail.

## Size of the guaranteed tolerance

Write \(L=\log p\) and \(\theta=21/40\). The pointwise bound \(\pi(x+x^\theta)-\pi(x)\gg x^\theta/\log x\) gives \(W\le2p^\theta\) for every \(R\le p^{1-\theta}\) at sufficiently large \(p\). Apply the bound at \(p\) and at \(p-2p^\theta\). Since \(AB\asymp p^2/L\) and \(s_0\sim B/(2L)\), we have \(g\ll p/L^{3/2}\). [Baker, Harman and Pintz, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31) · [Prime-sum asymptotic, Axler](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

For a fixed positive number of pairs, take \(R\) proportional to \(d/p^\theta\) and use \(N_g(d)/L_0\asymp(d^2+gd)/(AB)\) for \(d\ge1\). The curvature terms \(U^2,V(V+1)\) in (5) are \(O(R^2L)=o(d)\) at the following choices. With arbitrary \(g\), the first term gives a tolerance of order \((ABp^\theta)^{1/3}\asymp p^{101/120}L^{-1/3}\). If \(g\asymp B/L\), the second gives the smaller tolerance \((ABp^\theta/g)^{1/2}\asymp p^{61/80}L^{1/4}\). This is a conditional improvement for such centers.

Schoenfeld's estimate \(\vartheta(x)=x+O(\sqrt{x}(\log x)^2)\) is available from the verified proof of the Riemann hypothesis. It also follows from the independently checked bound for \(\psi(x)\), since prime powers of exponent at least two contribute \(O(\sqrt{x}(\log x)^2)\). For \(W=C\sqrt{p}L^2\) with a sufficiently large absolute \(C\), the increase in \(\vartheta\) is \(\gg W\) on each side of \(p\). Each prime contributes \(O(L)\), so there are \(\gg\sqrt{p}L\) primes on each side. This supplies \(W\ll\sqrt p L^2\) for all \(R\le\sqrt p\) for large \(p\). Balancing \(R\asymp d/W\) as above gives tolerances of orders \(p^{5/6}L^{1/3}\) for arbitrary \(g\) and \(p^{3/4}L^{5/4}\) when \(g\asymp B/L\). Both choices satisfy \(R\le\sqrt p\) and \(R^2L=o(d)\). [Schoenfeld, Theorem 10](https://www.ams.org/mcom/1976-30-134/S0025-5718-1976-0457374-X/S0025-5718-1976-0457374-X.pdf) · [Independent verification of the prime-number input](https://math.mit.edu/~drew/shortgrh/#an-arithmetic-consequence-schoenfelds-bound)

The guarantee (3) is zero uniformly if \(D=o(p^{2/3}L^{2/3})\), even if the term \(RW\) is dropped from (5). Indeed \(U^2/2\le D\) requires \(R\ll\sqrt{D/L}\), and \(d\le D\). For \(D\ge L\) the average in (3) is

\[
O\left(\frac{(R+1)(D^2+gD)}{AB}\right)
=O\left(\frac{D^{5/2}\sqrt L}{p^2}+\frac{D^{3/2}}{pL}\right)=o(1).
\]

For smaller \(D\) the same conclusion follows by bounding above with \(D=L\). In particular this argument cannot force returns at the known near-coincidence scale \(D=p^{3/5}\). The obstruction comes from bounding the curvature terms separately. Using the signed difference of the true prime curvature and one of the lower curvatures could change it.

## Exact controls

The arithmetic checker verified 2,000 finite period and rectangle counts and 10 qualifying noncollinear plane cases. It also reconstructed the actual prime and nonprime sums around 19 cataloged lower intersections and checked 233 centered bilateral pairs. At \(Y=28\), the verified one-rank window has a guaranteed tolerance of 10 and one observed pair. At the largest checked lower center, \(B=19{,}124{,}668{,}901{,}030\), \(g=1\), \(R=4096\), the tolerance is 593,084,690,351. Four bilateral pairs are guaranteed and thirteen are observed for the linear lifts. This last center has a nonzero prime surplus of 38,766,980,862,476. The control at \(B=34\) has \(p=A=59\) and falls outside the coprimality hypothesis. [Recorded checks](controls.json) · [Verification program](check_returns.py)

```sh
python3 -B check_returns.py --research-root PATH_TO_RESEARCH_ROOT --output controls.json
```
