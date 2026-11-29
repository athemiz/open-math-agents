# A three-fifths upper bound for genuine triple coincidences

Let \(P(x)=\sum_{p\le x}p\), \(T(t)=t(t+1)/2\), and \(C(B)=T(B)-P(B)\). Let \(N(X)\) count last primes \(p\in[X,2X)\) with \(P(p)=T(t)=C(B)\), where \(B\) is the last nonprime summand. The Riemann hypothesis implies, for an absolute constant \(C_1\),

\[
                         N(X)\ll X^{3/5}(\log X)^{C_1}.
\]

The Riemann input here is the zero statement for \(\zeta\). The joint Lean FRO and Mathlib Initiative statement of November 21, 2026 certifies that Levent Alpöge's Lean proof establishes that statement, with the theorem compared to Mathlib and the proof accepted by several independent checkers. The following argument takes that theorem as input. [Joint verification statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

Put \(L=\log X\), and let \(L^C\) below denote an unspecified fixed power whose value may increase. Write

\[
 B(x)=\min\{b:C(b)\ge P(x)\},\quad
 a_1(x)=\frac{x}{\sqrt{2P(x)+1/4}},\quad a_2(x)=\frac{x}{B(x)}.
\]

Let \(I(x)=\int_2^x y/\log y\,dy\), let \(b_0(x)\) be the large solution of \(T(b_0)-I(b_0)=I(x)\), and set \(S(w)=x/\sqrt{2I(x)}\), \(R(w)=x/b_0(x)=f(S(w))\) for \(w=\log x\). The truncated explicit formula with all nontrivial zeros on the critical line gives \(\psi(x)=x+O(\sqrt x\log^2 x)\), by summing \(1/|\rho|\) to height \(x^2\). Prime powers and partial summation then give \(P(x)=I(x)+O(x^{3/2}\log^2 x)\). On the fixed enlargement \([X/2,4X]\) these estimates imply

\[
 a_1(x)=S(\log x)+O(\epsilon),\qquad
 a_2(x)=R(\log x)+O(\epsilon),\qquad \epsilon=X^{-1/2}L^{C_2},        \tag{1}
\]

where \(C_2\) is a fixed sufficiently large constant. Inversion of \(T-I\) costs a derivative \(\asymp X/\sqrt L\). The \(O(B(x))\) error from rounding the cutoff is smaller still. The smooth curvature estimates are \(S'\asymp L^{-1/2}\), \(f'=1+O(L^{-1})\), \(-f''\asymp L^{-3/2}\), and \(f'''=O(L^{-2})\). For the last estimate, the earlier expansion \(f(s)=s-1/(2s)+O((\log s)/s^3)\) can be differentiated three times. In detail, \(D(w)=2e^{-2w}I(e^w)\) has expansion \(w^{-1}+\tfrac12w^{-2}+O(w^{-3})\) with differentiated errors through order three, by its integral representation. In the implicit equation \(2(u-w)=\log D(w)-\log(1+e^{-u}-D(u))\), with \(u=\log b_0(e^w)\), differentiation yields \(u'=1-\tfrac1{2w}+O(w^{-2})\), \(u''=\tfrac1{2w^2}+O(w^{-3})\), and \(u'''=-w^{-3}+O(w^{-4})\). Substitute \(u=w-\tfrac12\log w+O(w^{-1})\) and these derivatives into \(S^2-R^2=S^2(D(u)-e^{-u})\). The difference from 1 and its derivatives of orders \(j\le3\) are \(O((\log w)w^{-1-j})\). Taylor expansion of \(R=S\sqrt{1-(S^2-R^2)/S^2}\) now gives the differentiated expansion. [Smooth rates and curvature calculation](../../ThreeWayCurvatureBound.md) · [Truncated explicit formula with endpoint error](https://kskedlaya.org/ant/chap-von-mangoldt.html)

## A maximal second moment on disjoint intervals

For \(Z\ge3\), \(1\le h\le Z\), and intervals \(J_i\) of lengths \(\asymp h\) with disjoint interiors in a fixed multiplicative band of scale \(Z\), one has

\[
 \sum_i\ \sup_{x,y\in J_i}
     |\psi(y)-\psi(x)-(y-x)|^2 \ll Z(\log Z)^4.                    \tag{2}
\]

The intervals may depend on the primes. To prove (2), truncate the explicit formula at one height comparable to \(Z^2\) chosen away from zero ordinates. The remaining terms, including the endpoint conventions, are \(O(\log Z)\) pointwise. With \(w=\log x\), group the zero terms by dyadic \(G\le 1+|\Im\rho|<2G\) and write

\[
 F_G(w)=\sum_\rho e^{\rho w}/\rho
\]

on each such group. On a fixed enlargement of the logarithmic band, the integral of \(|F_G^{(j)}|^2\), for \(j=0,1,2\), is \(O(ZG^{2j-1}(\log Z)^2)\). Insert a fixed smooth bump in \(w-\log Z\) dominating the band's indicator. Expanding the square gives a kernel bounded by a constant times \((1+|\gamma-\gamma'|)^{-2}\), where \(\gamma=\Im\rho\). The number of ordinates per unit interval is \(O(\log Z)\) by the Riemann–von Mangoldt formula, and there are \(O(G\log Z)\) terms. Each coefficient has absolute value \(O(\sqrt Z\,G^{j-1})\). This proves the integral estimate, including \(G=1\).

Put \(U=Z/h\). The intervals \(\log J_i\) have lengths \(\asymp U^{-1}\) and disjoint interiors. For \(G\le U\), choose a point of maximum \(|F_G'|\) in each \(\log J_i\), and estimate that point by the inequality

\[
 |F_G'(w_i)|^2\ll U\!\int_{|w-w_i|\le U^{-1}}\! |F_G'(w)|^2dw
      +U^{-1}\!\int_{|w-w_i|\le U^{-1}}\! |F_G''(w)|^2dw .
\]

It follows by integrating the fundamental theorem of calculus and applying Cauchy–Schwarz. The integration neighborhoods overlap boundedly, even for maxima on the boundaries. The squared oscillation of \(F_G\) is bounded by \(O(U^{-2})\) times the squared derivative maximum. Thus the sum of squared oscillations is \(O(Z(\log Z)^2(G/U+(G/U)^3))\). For \(G>U\), choose the maxima of \(|F_G|\) and apply the same inequality to \(F_G\) with radius \(G^{-1}\) and bounds on \(F_G,F_G'\). The neighborhoods still overlap boundedly and this gives \(O(Z(\log Z)^2)\) for the sum of squared oscillations. There are \(O(\log Z)\) bands. The triangle inequality for the norm on the interval index \(i\) finishes (2), since the truncated formula error contributes \(O((Z/h)(\log Z)^2)\) to the sum of squares. [Zero count and example of this integral estimate, Gafni–Tao, Lemma 2.3](https://arxiv.org/html/2505.24017v1#S2)

## A mesh for the actual rate increments

Use an upper geometric mesh of width \(h\asymp Y=X^{3/10}L^{-50}\), and let \(x,x+h\) be one upper cell's endpoints. Set

\[
 e_U=\frac{|\psi(x+h)-\psi(x)-h|}{h}.
\]

Call a cell with \(e_U>1/4\) large-error. By (2) the number of such cells is \(O(X/Y^2\cdot L^C)\). Otherwise, removing prime powers and freezing the weight \(p/\log p\) yields \(\Delta P\asymp XY/L\). Thus the lower image \([B(x),B(x+h)]\) has width \(d\asymp Y/\sqrt L\), since its \(C\) increment equals \(\Delta P+O(X/\sqrt L)\) and the nonprimes in its range include all the even integers. The images of these cells have disjoint interiors. On each define \(e_D\) as the absolute relative error of its Mangoldt sum against \(d\). Apply (2) with scale \(Z\asymp X/\sqrt L\) and width \(d\asymp Y/\sqrt L\). It gives \(\sum e_D^2\ll X/Y^2\cdot L^C\) over these cells. Hence the error parameter \(e_j=e_U+e_D+X^{-1/4}\) on the other cells, and \(e_j=1\) on large-error cells, satisfies

\[
 \sum_j e_j^2\ll X^{2/5}L^C .                                    \tag{3}
\]

For either \(i=1,2\), the difference between the scaled increment \(\frac{x}{h}\Delta a_i\) and the corresponding smooth derivative \(S'(\log x)\) or \(R'(\log x)\) is \(O(L^C e_j)\). For \(i=1\), the weighted sum increment differs from \(xh/\log x\) by relative \(O(L^C(e_U+X^{-1/4}))\), and Taylor expansion of \(a_1\) gives the formula after (1). For \(i=2\), put \(b=B(x)\), \(d=B(x+h)-b\) and \(C_0=T-I\). On each lower image, removing prime powers, freezing weights and using the definition of \(e_D\) gives

\[
 C(b+d)-C(b)=C_0'(b)d+O(bd L^C(e_D+X^{-1/4})).
\]

The same increase equals the upper prime mass increment up to \(O(b)\). It follows that \(xd/(hb)=x^2/(b C_0'(b)\log x)+O(L^C e_j)\); the expansion of \(a_2\) and (1) give \(R'\) by implicit differentiation. Freezing either weight costs \(O(Y L^C/X)\). Prime-power and endpoint errors have absolute size \(L^C\) in the Mangoldt count, since both lengths are below the square-root scale. Dividing by their respective lengths gives an error absorbed by \(X^{-1/4}L^C\). On a large-error cell, simply use the elementary within-cell oscillation bound \(O(YL^{3/2}/X)\) for both rates, so the scaled error is \(O(L^C e_j)\) there as well. [Rate increment derivation with two meshes](SublevelDerivativeSaving.md)

Set \(\eta=X^{-1/10}\). Discard a cell when \(e_j>c\eta/L^C\), where \(c>0\) is sufficiently small and \(C\) sufficiently large to use the preceding error estimate uniformly. Give it \(O(1+e_j L^C/\eta)\) units of debt with a sufficiently large absolute coefficient. While debt remains, discard each successive good cell and let it pay one unit. The total number of discarded cells, including the initially bad cells, is \(O(X^{3/5}L^C)\) by (3), since on the initially bad cells \(1+e_j L^C/\eta\ll e_j^2 L^{C'}/\eta^2\) for a fixed \(C'\). This deletion is independent of the normal vector.

More precisely, if \(r\le\max(|D|,|E|)<2r\), define \(G=(A+D a_1+E a_2)/r\) and \(\tau=(D+E f'(S))/r\). In any interval where \(|\tau|\ge\lambda/2\) has fixed sign, with \(\lambda\ge\eta\), the signed increment on a good cell is at least \(s_\lambda=c_0Y\lambda/(X\sqrt L)\), with \(c_0>0\) fixed. On a bad cell its negative part is at most \(O(YL^C e_j/X)\), by the increment estimates and the fact that the smooth signed derivative is positive. Its assigned debt can be chosen to exceed twice this negative bound divided by \(s_\eta\), plus one. Therefore between two kept starts in one such sign interval the signed change is at least \(s_\lambda/2\) times the number of mesh steps. Every intervening discarded run has paid its debt in full before the next kept start. This proves the monotonicity at all the \(\lambda\) scales with the same deletion.

## Gap ranges and containing planes

Let \(W=X^{2/5}L^{-2}\). Group the starts of consecutive coincidence gaps by dyadic \([H,2H)\). For \(H>W\), \(H\)-spacing costs \(O(X/W)\). For \(H\le X^{1/10}\), use the rational-slope counting proof of the earlier three-way estimate with a pointwise regular upper mesh of width \(X^{1/2}L^{30}\). The bound on \(\psi\) above supplies the required relative \(L^{-12}\) precision. The resulting bound \((X^{1/2}L^{30}H+H^2)L^C\) is \(O(X^{3/5}L^C)\). For \(X^{1/10}\le H\le X^{3/10}\), use the mesh of width \(Y\). Its number of logarithmically irregular cells is \(O(X^{2/5}L^C)\) by (2). The rational-slope and removal bounds give

\[
 O\bigl(L^C(YH+H^2+X^{2/5}(1+Y/H))\bigr)=O(X^{3/5}L^C).
\]

The spacing for any one group holds irrespective of whether its next hit is in the same block. [Rational-slope bounds for all shorter gaps](../../ThreeWayCurvatureBound.md)

For \(X^{3/10}\le H\le W\), partition the band into blocks of length \(W\). The logarithmic upper mesh regularity suffices for the collinear-block argument in the earlier proof, since \(Y/H\le L^{-50}\) makes the endpoint errors in the short-interval count and weighted average negligible. Mark any block meeting one of its irregular upper cells. These blocks cost \(O(X^{2/5}L^C(1+W/H))\) starts. An unmarked collinear block has at most two starts, costing \(O(X/W)\) in total. In each noncollinear block all hit tuples \((\pi(p),t,B-\pi(B))\) lie in one plane by the bound \(O(W^5L^3/X^2)=O(L^{-7})\) on the integral determinant. Any primitive normal \(n=(A,D,E)\) has norm at most \(K=C W^3L^2/X\), by the area bound and the existence of a nondegenerate integral triangle. The number of hits in its block is \(O(1+K/|n|)\). For \(r\le\max(|D|,|E|)<2r\) the actual secants give

\[
 |G(p)|= |A+D a_1(p)+E a_2(p)|/r\ll WL^{3/2}/X.                  \tag{4}
\]

As before \(1\le r\le K\) can be taken dyadic, and (4) implies \(|A|\ll r\sqrt L\). The discarded upper mesh cells from (3) cost \(O(X^{3/5}L^C)\) starts, since \(H>Y\). It remains to count the noncollinear blocks with kept starts satisfying (4). [Plane and area estimates](../../ThreeWayCurvatureBound.md)

## The uniform rational-point count for normals

Write \(F_n(s)=A+D s+E f(s)\). If \(|\tau(\log p)|\) is at most \(2L^{-3}\) at a hit, then \(|E|\asymp r\), and \(F_n\) has a unique stationary point \(s_*\) in the enlarged smooth band. Indeed the variation of \(f'\) from either original band endpoint to the corresponding enlarged endpoint is \(\gg L^{-2}\). Orient the normal so \(E>0\). Define \(g(u)=u s_*+f(s_*)\) for \(u=-f'(s_*)\). One has \(g'=s_*\), \(g''=-1/f''(s_*)\asymp L^{3/2}\), and \(g'''=O(L^{5/2})\). With integers \(m=\lceil L\rceil\) and \(M=\lceil\sqrt L\rceil\), set \(g_0(v)=M g(v/m-1)\). The range of \(v=m(u+1)\) lies in a fixed bounded interval by \(f'=1+O(L^{-1})\); \(g_0''\) is between fixed positive constants and \(g_0'''\) is uniformly bounded there. Extend \(g_0\) to a fixed larger interval by quadratics matching its value and first two derivatives at both endpoints. Its second derivative has a uniform Lipschitz constant.

For \(z\ge\epsilon\), the number of stationary normals in a shell \(r\) with \(|F_n(s_*)|\le rz\) is

\[
                         O\bigl(L^C(zr^3+r^{1+\xi})\bigr)          \tag{5}
\]

for any fixed \(\xi>0\). If \(Mrz\ge1/4\), the elementary upper bound \(O(r^2(1+rz))\ll L^C z r^3\) suffices. Otherwise use Huang's Theorem 3 on \(g_0\) with \(q=E\le2r\), \(a=m(D+E)\), and \(\delta=2Mrz\). The rescaling preserves injectivity of the pair \((D,E)\mapsto(a,q)\). Moreover \(\big|q g_0(a/q)+MA\big|\le Mrz\), and there is at most one \(A\) per pair. The middle term of Huang's bound is \(\ll L^C\sqrt z\,r^2\) because \(z\ge\epsilon\), and \(\sqrt z\,r^2\le (zr^3+r)/2\). The theorem's constant is uniform by the normalized curvature, fixed interval and Lipschitz bound. [Huang, Theorem 3](https://arxiv.org/pdf/1403.7388#page=6)

## Summing the near-tangent and transverse contributions

For any kept start with \(|\tau(\log p)|<\eta\), estimate (1) and (4) give \(|F_n(S(\log p))|\ll r\epsilon\), since \(W L^{3/2}/X\ll\epsilon\). Also \(|S(\log p)-s_*|\ll L^{3/2}\eta\) and \(|F_n(s_*)|/r\ll L^C\eta^2+\epsilon\), by the curvature. For \(|F_n(s_*)|/r\ll\epsilon\), the first sublevel set has total \(s\)-length \(O(L^C\sqrt\epsilon)\) in at most two intervals. For \(|F_n(s_*)|/r\asymp z\gg\epsilon\) its length is \(O(L^C\epsilon/\sqrt z)\), again in at most two intervals, because \(|F_n'|\gg rL^{-3/4}\sqrt z\) there. Multiply by (5) and sum over dyadic \(z\) from \(\epsilon\) to \(O(L^C\eta^2)\). The total length over a shell \(r\) is

\[
                 O\bigl(L^C(\epsilon\eta\,r^3+\sqrt\epsilon\,r^{1+\xi})\bigr).
\]

Converting \(s\)-length to prime argument costs \(O(X\sqrt L)\). A connected interval of prime arguments of length \(U\) meets \(O(1+U/W)\) blocks. There are \(O(r^3L^C)\) normals in a shell from the bound on \(A\), and a normal's intervals contribute \(O(1)\) extra blocks for rounding. Weight each block by \(O(1+K/r)\) hits and sum over shells. The resulting cost is

\[
 O\left(L^C\left[\frac{X}{W}
  \bigl(\epsilon\eta K^3+\sqrt\epsilon K^{1+\xi}\bigr)+K^3\right]\right).
\]

Here \(X/W=X^{3/5}L^2\), \(\epsilon\eta=X^{-3/5}L^{C_2}\), \(\sqrt\epsilon=X^{-1/4}L^{C_2/2}\), and \(K=X^{1/5}L^{O(1)}\), so take any fixed \(0<\xi<1/4\). This contribution is \(O(X^{3/5}L^C)\).

For the transverse starts with \(|\tau(\log p)|\ge L^{-3}\), use the monotonicity on kept starts at threshold \(\lambda=L^{-3}\) and (4). The cell-start variation in \(\tau\) is \(O((Y/X)L^{-2})\ll\eta\); the within-cell oscillation of \(G\) is \(O(YL^{3/2}/X)\). The possible kept hits for one normal therefore lie in at most two intervals of total width \(O(WL^C)\). The block count weighted by \(1+K/r\), and summed over \(O(r^3L^C)\) normals, is \(O(K^3L^C)\).

For the remaining transverse starts use dyadic shells \(\lambda\le|\tau(\log p)|<2\lambda\) with \(\eta\le\lambda<L^{-3}\), allowing a truncated endpoint shell. The same monotonicity bound with step \(s_\lambda\) confines the kept hits for each normal to at most two intervals of total width \(O(WL^C/\lambda)\). The stationary discrepancy is at most \(O(L^C\lambda^2+\epsilon)=O(L^C\lambda^2)\) by Taylor expansion, since \(\lambda\ge\eta\). Thus (5) bounds the number of normals by \(O(L^C(\lambda^2r^3+r^{1+\xi}))\) per shell. Multiplying by the number of blocks and their area weight gives

\[
 O\bigl(L^C(1+K/r)(\lambda r^3+r^{1+\xi}/\lambda)\bigr).
\]

The geometric sums over the slope scales and normal sizes are \(O(L^C(K^3+K^{1+\xi}/\eta))\), of order at most \(X^{3/5}L^C\). Finally there are \(O(\log X)\) gap groups, and at most one hit without a following hit inside the octave. This proves the count for all genuine triples. It permits infinitely many sufficiently rare hits, so the uniqueness of 28 remains open by this argument.
