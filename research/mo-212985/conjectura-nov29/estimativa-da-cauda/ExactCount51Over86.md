# Exact coincidences at exponent \(51/86\) under RH

Let \(P(x)=\sum_{p\le x}p\), \(T(t)=t(t+1)/2\), \(C(b)=T(b)-P(b)\) for nonnegative integers \(b\), and \(B(x)=\min\{b\in\mathbb Z_{\ge0}:C(b)\ge P(x)\}\). Assume the Riemann hypothesis. The number \(N(X)\) of primes \(p\in[X,2X)\) with \(P(p)=T(t)=C(B(p))\) satisfies
\[
N(X)\ll X^{51/86}(\log X)^C.
\]
Here \(C\) is absolute. The argument uses no other conjectural inputs. It uses Huang's Theorem 3 on the original smooth curve while keeping zeros up to height \(X^{1/4}\) up to logarithmic factors in the approximating curve. [Huang, Theorem 3](https://arxiv.org/pdf/1403.7388#page=6) · [Previous exponent \(77/129\)](../contagem/ExactCountParameters.md)

## Scales and smooth rates

Write \(L=\log X\). Unspecified fixed powers of \(L\) are denoted by \(L^C\). Take
\[
\begin{gathered}
 W=X^{35/86},\quad H_0=X^{51/172},\quad Y=H_0L^{-50},
 \quad \eta=X^{-8/86},\quad \delta=X^{-7/86},\\
 \delta_W=X^{-4/86},\quad T_0\asymp X^{1/4}L^{-A_0},
 \quad \epsilon=X^{-49/86}L^{C_0},\quad E_0=X^{-1/2}L^{C_0}.
\end{gathered}
\]
Take \(A_0\) large enough for the required derivative bounds, and \(C_0\) large enough for the pointwise errors. The height \(T_0\) may be chosen off the zero ordinates.

Use the true rates \(a_1(x)=x/\sqrt{2P(x)+1/4}\) and \(a_2(x)=x/B(x)\). Put \(I(x)=\int_2^x y/\log y\,dy\), \(S(\log x)=x/\sqrt{2I(x)}\) and \(R(\log x)=x/b_0(x)\), where \(T(b_0)-I(b_0)=I(x)\). On a fixed enlargement of the prime band, \(R=f(S)\) with \(S'\asymp L^{-1/2}\), \(f'=1+O(L^{-1})\), \(-f''\asymp L^{-3/2}\) and \(f'''=O(L^{-2})\). Under RH, \(P(x)=I(x)+O(x^{3/2}L^C)\), hence \(a_1-S,a_2-R=O(X^{-1/2}L^C)\) for \(x\asymp X\). The lower cutoff \(B(x)\asymp X/\sqrt L\) satisfies \(0\le C(B(x))-P(x)<B(x)\); when the overshoot vanishes, \(B(x)\) is the last nonprime summand. [Smooth bounds and maximal Mangoldt second moment](../contagem/ThreeFifths.md)

The maximal Mangoldt estimate used below is \(\sum_J\sup_{x,y\in J}|\psi(y)-\psi(x)-(y-x)|^2\ll ZL^C\) for disjoint intervals of comparable lengths in a fixed multiplicative band of scale \(Z\). It follows under RH as in the earlier proof from the truncated explicit formula and the square-integral estimates for dyadic groups of zeros. The intervals may depend on the primes. [Maximal estimate](../contagem/ThreeFifths.md#a-maximal-second-moment-on-disjoint-intervals)

## Two low-zero approximations

Use an upper band \(Z\asymp X\) containing \([X/4,8X]\) and a lower band \(Z\asymp X/\sqrt L\) containing the relevant \(B(x),b_0(x)\) with fixed margins. For either band, with left endpoint \(a\), define
\[
\theta_0(z)=z-\sqrt z-\sum_{|\Im\rho|\le T_0}z^\rho/\rho,\qquad
P_0(z)=P(a)+w(z)\theta_0(z)-w(a)\theta(a)-\int_a^z w'(v)\theta_0(v)\,dv,
\]
where \(w(z)=z/\log z\) and \(\theta(z)=\sum_{p\le z}\log p\). Partial summation gives \(P-P_0=w(\theta-\theta_0)-\int_a^z w'(\theta-\theta_0)\). The truncated explicit formula at suitable height \(T\asymp Z^2\) gives
\[
 \theta(z)-\theta_0(z)=-\sum_{T_0<|\Im\rho|\le T}z^\rho/\rho+O(Z^{1/3}L^C).
\]
Here the square contribution is \(\theta(\sqrt z)=\sqrt z+O(Z^{1/4}L^C)\) by RH, the higher prime powers fit within the displayed error, and the integer endpoint convention changes the formula by at most \(O(L)\). [Truncated explicit formula](https://kskedlaya.org/ant/chap-von-mangoldt.html) · [Earlier low-zero construction](../contagem/BelowThreeFifths.md)

For a dyadic group \(G\le 1+|\Im\rho|<2G\) of the high-zero sum, write \(F_G(v)=\sum e^{\rho v}/\rho\) with \(v=\log z\). Over a fixed enlargement of the log band,
\[
\int |F_G^{(j)}(v)|^2\,dv\ll Z G^{2j-1}L^C\quad (j=0,1).
\]
Insert a fixed smooth bump dominating the band's indicator. On expanding the square, the kernel decays as \((1+|\Im(\rho-\rho')|)^{-2}\), and the Riemann–von Mangoldt count gives \(O(L)\) ordinates in each unit interval and \(O(GL)\) ordinates in the group. Each coefficient under RH has magnitude \(O(\sqrt Z\,G^{j-1})\). These bounds apply to all subsets of a group, including endpoints clipped at \(T_0,T\). The triangle inequality in the square-integral norm gives \(O(ZT_0^{-1}L^C)\) for the squared norm of the full tail. Cauchy–Schwarz then bounds the integral term of \(P-P_0\) by \(O((Z^{3/2}T_0^{-1/2}+Z^{4/3})L^C)\) uniformly.

Now take any intervals \(J\) with disjoint interiors and widths \(\asymp Z/U\), where \(U\asymp X/W\). Choose one maximum of \(|F_G|\) in each log interval. At the chosen point apply the inequality \(|F_G|^2\ll V\int |F_G|^2+V^{-1}\int |F_G'|^2\) on the neighborhood of radius \(1/V\), with \(V=U\) for \(G\le U\) and \(V=G\) otherwise. The inequality follows from the fundamental theorem of calculus and Cauchy–Schwarz. The neighborhoods overlap boundedly because the log intervals have disjoint interiors and lengths comparable to \(U^{-1}\). The sum of squared maxima is \(O(Z(U/G+G/U)L^C)\) for \(G\le U\), and \(O(ZL^C)\) for \(G>U\). Summing by the triangle inequality in the norm over the intervals gives
\[
\sum_J\sup_{z\in J}\left|\sum_{T_0<|\Im\rho|\le T}z^\rho/\rho\right|^2
\ll Z(U/T_0)L^C .
\]
Consequently, except on \(O((U/T_0)X^{12/86}L^C)\) intervals, the supremum of the tail is at most \(Z^{1/2}X^{-6/86}\). The uniform integral term and the deterministic prime-power error are smaller than \(Z^{3/2}X^{-6/86}L^C\) since \(6/86<1/8,1/6\). On all remaining intervals,
\[
\sup_{z\in J}|P(z)-P_0(z)|\ll Z^{3/2}X^{-6/86}L^C.
\]

In log coordinates, the derivatives of orders \(0\le j\le2\) of \(z^{-2}(P_0(z)-I(z))\) are \(O(X^{-1/2}T_0^j L^C)\). At order zero use the RH bound at the anchor and \(\theta_0-z=O(\sqrt Z L^C)\). For derivatives use \(P_0'(z)=w(z)\theta_0'(z)\) and the absolute sum over the low zeros differentiated \(j\) times. Put \(S_0(\log x)=x/\sqrt{2P_0^U(x)}\) and \(R_0(\log x)=x/b_*(x)\) with \(T(b_*)-P_0^D(b_*)=P_0^U(x)\), using the upper and lower approximants. In the implicit equation normalized by \(X^2/L\), the derivative in \(\log b_*\) is positive and bounded above and below by fixed constants. Subtracting the equation for \(b_0\) first bounds the order-zero perturbation, and differentiating once and twice bounds the subsequent orders by \(O(X^{-1/2}T_0^j L^C)\) for both \(R_0-R\) and \(S_0-S\). In particular \(A_0\) can be chosen so that \(S_0'\asymp L^{-1/2}\), \(R_0=f_0(S_0)\) and \(-f_0''\asymp L^{-3/2}\). At a point where both cutoffs are in good approximation intervals, the cutoff overshoot and the same implicit derivative bound give \(a_1=S_0+O(\epsilon)\), \(a_2=R_0+O(\epsilon)\).

## Grouping hits and deleting exceptional endpoints

Group starts of consecutive hits by dyadic gaps \([H,2H)\). The starts in a group are \(H\)-separated. Spacing gives \(O(X/W+1)\) starts if \(H>W\). If \(H<H_0\), the rational-slope and mesh argument gives a bound \(L^C(Y'H+H^2+B_{\rm irr}(1+Y'/H))\), where \(Y'\) is the mesh width and \(B_{\rm irr}\) its number of logarithmically irregular cells. For \(H\le X^{0.092}\) take \(Y'=X^{1/2}L^{30}\), pointwise regular under RH. For \(X^{0.092}<H\le X^{1/4}\) take \(Y'=X^{0.32}\) and \(B_{\rm irr}\ll X^{0.36}L^C\), by the maximal estimate. For \(X^{1/4}<H<H_0\) take \(Y'=Y\) and \(B_{\rm irr}\ll (X/Y^2)L^C\). Each cost is \(O(X^{51/86}L^C)\). [Rational-slope proof](../../ThreeWayCurvatureBound.md#short-interval-input-and-choices-away-from-the-critical-scale)

For \(H_0\le H\le W\), use blocks of width \(W\), discarding the last incomplete one for \(O(1+W/H)\) starts. Discard each block whose upper maximal Mangoldt discrepancy exceeds \(\delta_W W\). Each remaining block's upper prime mass rises by \(\asymp XW/L\); removing prime powers and using the size of the log weight gives this estimate. The lower image under \(B\) therefore has width \(\asymp W/\sqrt L\). Indeed its nonprime mass differs by at most \(O(X/\sqrt L)\) from the upper increment, and the even integers give a lower bound for the nonprime mass over any span. The lower images have disjoint interiors. Discard blocks whose lower image fails the corresponding relative \(\delta_W\) discrepancy test. The maximal estimate discards \(O(X/(W^2\delta_W^2)\cdot L^C)\) blocks in total at these tests. The low-zero tail tests at the two cutoffs discard \(O((X/W)T_0^{-1}X^{12/86}L^C)\) further blocks. Each lost block costs \(O(1+W/H)\) starts.

For sharper averages in intervals between kept starts, use auxiliary meshes of widths \(\asymp Y\) and \(\asymp Y/\sqrt L\) on the upper and lower bands. Let \(d_i\) be the cell's maximal discrepancy divided by its own width. On each mesh, \(\sum_i d_i^2\ll (X/Y^2)L^C\). Delete bad cells \(d_i>\delta\), assigning them \(m_i=\lceil d_i/\delta\rceil+1\) units of debt. While debt remains, delete each following good cell and let it pay one unit. The total deletion count is at most \(\sum_{\rm bad}(1+m_i)\ll\sum_i d_i^2/\delta^2\). Between any two kept cells each intervening run paid in full, so \(\sum_{\rm bad} d_i\le\delta\sum_{\rm bad} m_i\), and \(\sum_{\rm bad}m_i\) is exactly the number of deleted good cells in the run. Adding the discrepancies of the good cells and using comparability of widths gives \(O(\delta)\) times the run length. End cells are good and their maximal bound covers partial cells. Thus the discrepancy of every prefix of a segment of length \(u\) between kept-cell endpoints is \(O(\delta(u+Y))\) on the upper band, or \(O(\delta(u+Y/\sqrt L))\) on the lower band. This also covers a prefix ending in a bad cell by charging that cell's maximum to the full segment.

Delete starts in removed upper cells first, at \(O(1)\) per cell since \(H\gg Y\). For two survivors at distance \(u\ge H\), the preceding bound gives \(\Delta P\asymp Xu/L\). The contribution of higher prime powers is \(O((1+u/\sqrt X)L^2)=o(u)\) in the Mangoldt count. The lower cutoffs must then be separated by \(\gg u/\sqrt L\) from the equality of the full masses and the size of the lower summands. The removed lower cells therefore also cost \(O(1)\) upper starts per cell. This proves the deletion cost at both cutoffs without assuming that originally separated upper starts have well-separated lower images.

## Coplanarity and the slope of each normal

In each surviving block, anchor at a hit \(p_0,t_0,B_0\) and let \(k,j\) be the increases of the prime and nonprime ranks from that hit, in the increasing direction. Put \(\rho_U=1/\log p_0\), \(\rho_D=1-1/\log B_0\). For all within-block prefixes in either band, the whole-block tests give counts \(\rho u+O(\delta_W WL^C)\), by freezing the logarithmic weight and removing the \(O(L^C)\) higher prime powers. Partial summation gives the offset mass \(\rho u^2/2+O(\delta_W W^2L^C)\). Estimating \(u\) by the count divided by \(\rho\) in this quadratic gives
\[
\Delta P=p_0 k+k^2/(2\rho_U)+O(\delta_W W^2L^C),\quad
\Delta C=B_0 j+j^2/(2\rho_D)+O(\delta_W W^2L^C).
\]
Write \(v_0=t_0+1/2\), so the triangular increment is \(v_0\Delta t+(\Delta t)^2/2\). In \((\Delta t)^2\) and \(j^2\), substitute the first-order estimates \(\Delta t=a_1(p_0)k+O(W^2L^C/X)\) and \(j=a_2(p_0)k+O(W^2L^C/X)\). After dividing by \(v_0\) and \(B_0\), the resulting errors \(O(W^3L^C/X^2)\) are absorbed by \(O(\delta_W W^2L^C/X)\). The two quadratic coefficients are \(c_1=(\rho_U^{-1}-a_1(p_0)^2)/(2v_0)\) and \(c_2=(\rho_U^{-1}-a_2(p_0)^2/\rho_D)/(2B_0)\), both \(O(L^C/X)\). In the integral determinant of three differences from \(p_0\), subtract \(a_i(p_0)\) times the first column from the other two. These become \(c_i(k_\ell^2)_\ell\) plus error columns bounded by \(O(\delta_W W^2L^C/X)\) entrywise. The product of the two quadratic main columns contributes zero, since they are proportional. Each remaining product contains at least one error column, a second column of size \(O(W^2L^C/X)\), and an entry from the first column of size \(O(W)\). Thus the determinant is \(O(\delta_W W^5L^C/X^2)=o(1)\). The hit tuples \((\pi(p),t,B-\pi(B))\) are coplanar. [Earlier quadratic argument](../contagem/BelowThreeFifths.md#good-blocks-give-a-smaller-determinant)

For three remaining starts \(p_0<p_1<p_2\), write \(k_i,h_i,j_i\) for the successive increments of the prime rank, the triangular index and the nonprime rank. Use the two auxiliary meshes. On each segment of physical length \(u\), prime or nonprime counts for every prefix of length \(z\) are \(\rho z+O(\delta u L^C)\), with \(\rho_U\) or \(\rho_D\) as above. The mesh widths are smaller than the respective segment lengths by a logarithmic factor. The frozen log weight, prime powers and endpoints cost less than the permitted error. Partial summation and division by the full count give the mean summand as the physical midpoint plus \(O(\delta u L^C)\). Hence the successive mean differences are \((k_1+k_2)/(2\rho_U)+O(\delta(k_1+k_2)L^C)\) and \((j_1+j_2)/(2\rho_D)+O(\delta(j_1+j_2)L^C)\).

Write \(\overline p_i,\overline B_i\) for these means and \(v_i=(t_{i-1}+t_i+1)/2\). The exact identities are \(k_i\overline p_i=h_iv_i=j_i\overline B_i\), and \(v_2-v_1=(h_1+h_2)/2\). Subtraction gives the difference between the last and first triangular secants as \((\overline p_2-\overline p_1-(h_1/k_1)(v_2-v_1))/v_2\); use \(\overline B_i,j_i\) in place of \(v_i,h_i\) for the other slope. Divide each by \(k_1+k_2\) and use the first-order bounds \(|h_i/k_i-a_1(p_0)|+|j_i/k_i-a_2(p_0)|\ll WL^C/X\). This gives
\[
\frac{\rho_U^{-1}-a_1(p_0)^2}{2\sqrt{2P(p_0)+1/4}},\qquad
\frac{\rho_U^{-1}-a_2(p_0)^2/\rho_D}{2B_0}
\]
up to \(O(\delta L^C/X)\). The leading terms are \(S_0'(\log p_0)/(2p_0\rho_U)\) and \(R_0'(\log p_0)/(2p_0\rho_U)\) to the same precision. Differentiate the equations for \(S,R\), then use the global \(O(X^{-1/2}L^C)\) rate errors, the additive \(1/2\) in \(T'(b)\), and the \(O(X^{-1/2}T_0L^C)\) derivatives of the approximant's perturbation. All the induced errors are \(O(\delta L^C/X)\).

In particular the first secant difference cannot vanish. A block with three kept starts is noncollinear. For its primitive integral normal \((A,D,E)\), let \(r\le\max(|D|,|E|)<2r\) with \(r\) dyadic. Orthogonality and the two preceding difference estimates give \(|D+Ef_0'(S_0(\log p_0))|/r\ll\delta L^C\). The same bound holds at every start in the block since the logarithmic span is \(O(W/X)\). Blocks with fewer than three kept starts cost \(O(X/W)\).

The first-order rank estimates confine a block to a tube of length \(O(W\sqrt L)\) and radius \(O(W^2L^{3/2}/X)\). Triangulating its planar hull through all its points uses triangles of area at least half the norm of the primitive integral normal. Thus \(r\le K\) and the block contains \(O(1+K/r)\) starts, with \(K=O(W^3L^2/X)=X^{19/86}L^{O(1)}\) chosen as a cap. Orthogonality to a secant at any start gives \(|A+D a_1(p)+E a_2(p)|/r\ll WL^{3/2}/X\) and \(|A|\ll r\sqrt L\). [First-order bounds and planar area argument](../../ThreeWayCurvatureBound.md#the-critical-gaps-and-the-containing-planes)

## Counting the normals on the original smooth curve

Let \(F_n(s)=A+Ds+Ef(s)\) and \(F_{0,n}(s)=A+Ds+Ef_0(s)\). The bound \(|D+E f_0'(S_0)|/r\ll\delta L^C\) implies \(|E|\asymp r\). Orient \(E>0\). The interval \(J=[S(\log(X/2)),S(\log(4X))]\) lies in both domains formed using the larger band \([X/4,8X]\). The order-zero approximation and the inverse of \(S_0\) give \(\sup_J |f_0-f|\ll E_0\). Each \(S_0(\log p)\) for \(p\in[X,2X]\) is at distance \(\gg L^{-1/2}\) from either endpoint of \(J\). The derivative \(f_0'\) changes by \(\gg L^{-2}\) between this point and each endpoint by its curvature bound. The same holds for \(f'\), with \(|f_0'-f'|\ll X^{-1/2}T_0L^C=o(L^{-2})\) on \(J\), by the chain rule. Thus each normal under consideration has a unique interior maximum \(s_{0,*}\) of \(F_{0,n}\) and \(s_*\) of \(F_n\) on \(J\). Comparison of their maximal values gives
\[
 |F_{0,n}(s_{0,*})-F_n(s_*)|\le |E|\sup_J|f_0-f|\ll rE_0.
\]
This comparison uses only the uniform error of the function values.

For every \(z\ge\epsilon\), the number of interested normals in shell \(r\) with \(|F_{0,n}(s_{0,*})|\le rz\) is
\[
                    O(L^C(zr^3+r^{1+\xi}))\tag{1}
\]
for any fixed \(\xi>0\). Apply Huang's Theorem 3 to the Legendre function of \(f\), \(g(u)=us_*+f(s_*)\) with \(u=-f'(s_*)\). Then \(g'=s_*\), \(g''\asymp L^{3/2}\) and \(g'''=O(L^{5/2})\). With integers \(m=\lceil L\rceil\), \(M=\lceil\sqrt L\rceil\), use \(g_0(v)=M g(v/m-1)\) for \(v=m(u+1)\). The range of \(v\) is bounded uniformly. Extend \(g_0\) to a fixed larger interval with quadratics matching its first two derivatives and values at the endpoints. Its curvature bounds and Lipschitz constant of the second derivative are uniform by the rescaling. Hence Huang's implied constant is uniform for this changing family. Its pairs \((a,q)=(m(D+E),E)\) are injective and satisfy \(qg_0(a/q)+MA=MF_n(s_*)\).

Put \(z'=c(z+E_0)\) for a large absolute \(c\). If \(Mrz'\ge1/4\), the elementary bound \(O(r^2(1+rz'))\ll L^C z'r^3\) suffices. Otherwise Huang's denominator cap is \(\lceil2r\rceil\) and its distance parameter is \(2Mrz'<1/2\). There is at most one \(A\) for each pair. Huang's count includes pairs without a coprimality restriction. Its middle term is \(\ll L^C\sqrt{z'}\,r^2\), since \(z'\ge E_0\), and \(\sqrt{z'}\,r^2\le (z'r^3+r)/2\). Finally \(E_0K^2=o(1)\) because \(2(19/86)<1/2\). Thus \(E_0r^3\ll r\), and inflation of \(z\) to \(z'\) does not affect (1). [Huang's uniform Theorem 3 and counting convention](https://arxiv.org/pdf/1403.7388#page=6)

## Summing over the normals

The upper rate mesh of width \(\asymp Y\) gives the same genuine increment control as in the three-fifths proof. For an upper cell, take \(e_i\) to be the sum of the relative Mangoldt errors on the cell and its lower image plus \(X^{-1/4}\). When the upper relative error exceeds \(1/4\), take \(e_i=1\) and omit its lower image from the error calculation. All other lower images have comparable lengths \(\asymp Y/\sqrt L\) and disjoint interiors. The maximal estimate gives \(\sum_i e_i^2\ll (X/Y^2)L^C\). At the two cell endpoints the scaled increments of \(a_1,a_2\), after multiplication by \(x\) divided by the cell width, differ from \(S_0',R_0'\) by \(O(L^C e_i)\). Indeed the weighted prime increments and the implicit lower increment give the estimates with \(S',R'\); the perturbations of these derivatives are \(O(X^{-1/2}T_0 L^C)\), absorbed by the error floor. The scaled prime-power and cutoff-rounding errors are \(O(L^C/Y)\), also absorbed. On a bad upper cell the elementary oscillation bound gives the estimate directly. [Derivation of the signed rate increments](../contagem/ThreeFifths.md#a-mesh-for-the-actual-rate-increments)

For a normal in shell \(r\), put \(\tau=(D+Ef_0'(S_0))/r\), \(G=(A+D a_1+E a_2)/r\). On a region where \(|\tau|\ge\lambda/2\) has fixed sign with \(\lambda\ge\eta\), the smooth contribution to the signed increment is \(\gg Y\lambda/(X\sqrt L)\) per cell step. The magnitude of the scaled error above gives a bound \(b_i=C_1 e_iYL^{C_2}/X\) for the unscaled increment error, independent of the normal. Take the bad-cell threshold \(c\eta/L^C\) so that every good cell has signed increment at least \(s_\lambda=c_1Y\lambda/(X\sqrt L)\) with fixed \(c_1>0\). Every bad cell has signed increment at least \(-b_i\) in the region. Give a bad cell \(m_i=1+\lceil 2b_i/s_\eta\rceil\) units of debt paid by deleting following good cells. A complete discarded run contributes at least \(\sum_{\rm bad}(m_i s_\lambda-b_i)\ge \tfrac12 s_\lambda\sum_{\rm bad}(m_i+1)\), since \(s_\lambda\ge s_\eta\). This is the claimed lower bound per original mesh step. The deletion count is at most \(\sum_{\rm bad}(1+m_i)\ll L^C\eta^{-2}\sum_i e_i^2\), giving \(O((X/(Y^2\eta^2))L^C)\) lost starts. On every cell the oscillation of \(G\) is \(O((Y/X)L^C)\) from the elementary mass bounds, and the oscillation of \(\tau\) is \(O((Y/X)L^C)=o(\eta)\). This permits the use of the monotonicity at the actual hits.

For \(|\tau|<\eta\) at a hit, \(|F_{0,n}(S_0)|/r\ll\epsilon\) by approximation at both cutoffs and \(WL^{3/2}/X\ll\epsilon\). The stationary discrepancy \(|F_{0,n}(s_{0,*})|/r\) is \(O(L^C\eta^2+\epsilon)\) by curvature. At stationary discrepancy \(O(\epsilon)\), the sublevel set has \(s\)-length \(O(L^C\sqrt\epsilon)\). At dyadic discrepancy \(z\gg\epsilon\) its length is \(O(L^C\epsilon/\sqrt z)\) because the derivative has magnitude \(\gg r L^{-C}\sqrt z\). Each set has at most two interval components. Multiplying by (1) and summing the discrepancy scales bounds total length over a shell by \(O(L^C(\epsilon\eta r^3+\sqrt\epsilon\,r^{1+\xi}))\), and the possible normals for rounding by \(O(L^C(\eta^2 r^3+r^{1+\xi}))\). Convert \(s\)-length to prime argument by a factor \(O(X\sqrt L)\). An interval of prime arguments of length \(U\) meets \(O(1+U/W)\) blocks. Summing the block count with area weights \(1+K/r\) over all normal shells gives
\[
 O\!\left(L^C\left[\frac{X}{W}
     (\epsilon\eta K^3+\sqrt\epsilon\,K^{1+\xi})+
         \eta^2 K^3+K^{1+\xi}\right]\right).
\]

For \(\lambda\le|\tau|<2\lambda\), where \(\eta\le\lambda\ll\delta L^C\), the genuine monotonicity and \(|G|\ll (W/X)L^C\) confine the associated starts for a normal to at most two intervals of total length \(O(WL^C/\lambda)\). In fact \(\tau\) is monotone, with one interval for each sign after enlarging the cell-start shell to lower threshold \(\lambda/2\). The stationary discrepancy is \(O(L^C\lambda^2+\epsilon)=O(L^C\lambda^2)\). Apply (1), multiply by the block counts and area weights, and sum the dyadic scales to get \(O(L^C(\delta K^3+K^{1+\xi}/\eta))\).

With \(\xi=1/10\) all counting terms have power at most \(51/86\). The largest powers arise from \(X/W\), \(H_0^2\), the tail deletion \(X^{1-51/172-1/4+12/86}\), the rate deletion \(X/(Y^2\eta^2)\), and \((X/W)\epsilon\eta K^3\). The determinant exponent is \(5(35/86)-2-4/86=-1/86\). The auxiliary deletion exponent is \(1-2(51/172)+14/86=49/86\), and the full-block discrepancy tests cost at most \(X^{1-35/86-51/172+8/86}L^C\). The transverse main exponent is \(57/86-7/86=50/86\). [Exact arithmetic checks for the exponents](check_exponents.py)

Finally sum the \(O(L)\) gap groups and add one hit without a following hit in its octave. Since \(P(p)\asymp X^2/L\) per band, the count in terms of the common value up to \(V\) is \(O(V^{51/172}(\log V)^C)\). This estimate permits a further isolated hit.
