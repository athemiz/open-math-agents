# A subexponential derivative estimate for the actual cutoffs

Let \(Q(X)\) count genuine three-way coincidences with last prime \(p\in[X,2X)\). Write \(L=\log X\) and \(V=L^{3/5}(\log L)^{-1/5}\). The weighted count of the plane normals, sharpened by estimating the increments at the actual cutoffs, gives

\[
 Q(X)\ll X^{2/3}\exp(-0.026 V).
\]

Use \(P(x)=\sum_{p\le x}p\), \(T(t)=t(t+1)/2\), \(C(B)=T(B)-P(B)\) and \(B(x)=\min\{b:C(b)\ge P(x)\}\). Write \(a_1(x)=x/\sqrt{2P(x)+1/4}\), \(a_2(x)=x/B(x)\). Let \(I(x)=\int_2^x y/\log y\,dy\) and \(b_0(x)\) denote the large solution of \(T(b_0)-I(b_0)=I(x)\). For \(w=\log x\) use the smooth rates \(S(w)=x/\sqrt{2I(x)}\) and \(R(w)=x/b_0(x)=f(S(w))\). As in the earlier three-way estimate, on \([X/2,4X]\) one has \(S'\asymp L^{-1/2}\), \(f'=1+O(L^{-1})\), and \(f''\asymp-L^{-3/2}\) in the sense that \(-f''\) is bounded above and below by positive multiples of \(L^{-3/2}\). The Bellotti prime number theorem gives uniformly

\[
a_1(x)=S(\log x)+O(\epsilon),\qquad
a_2(x)=R(\log x)+O(\epsilon),\qquad \epsilon=e^{-0.212V}.
\]

In the partial summation of the error for \(\pi\), split at \(x^{0.999}\), since \(0.212579(0.999)^{3/5}>0.212\). The same holds when the prime-sum argument is comparable to \(X/\sqrt L\), since its \(V\) differs by \(o(1)\). This margin absorbs fixed powers of \(L\) in the ensuing partial summation and inversion. [Earlier three-way estimate](../../ThreeWayCurvatureBound.md) · [Bellotti, prime number theorem following Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3)

## Geometric meshes with subexponential relative error

Put \(Y=X^{0.32}\). Use upper geometric cells of ratio \(1+Y/X\) to cover the main band and lower geometric cells of ratio \(1+(Y/X)e^{-0.030V}\) to cover all lower images, on a fixed multiplicative band of scale \(X/\sqrt L\). For a cell of width \(h\), declare it irregular if the Mangoldt discrepancy exceeds \(h e^{-0.025V}\). In either mesh the number of irregular cells is \(O_\xi(X^{0.58401+\xi})\), for every fixed \(\xi>0\).

For cell ratio \(1+1/\tau\), truncate the explicit formula for the interval \((x,x+x/\tau]\) at a height comparable to \(\tau e^{0.031V}L^3\), chosen away from zeros. Its logarithmic height is \((0.68+o(1))L\) for either mesh. The truncation error is \(o(h e^{-0.025V})\), using the \(O(x(\log x)^2/T)\) bound. A possible endpoint contribution at an integer is \(O(L)\) and fits the same error. Write \(N(1-\nu,T)\) for the zero count with real part at least \(1-\nu\), up to height \(T\) in absolute value. The strict variant of the density estimate gives the same bound for this count by a limiting increase in \(\nu\). For \(0<\nu\le \nu_0=10^{-7}\), Bellotti's estimates give

\[
 N(1-\nu,T) X^{-\nu}
 \ll L^{O(1)}
      \exp\bigl(-(1-57.8875(0.681)\sqrt{\nu_0})\nu L\bigr).
\]

The expression vanishes for \(\nu L < (0.68^{-2/3}/48.0718-o(1))V\) by the asymptotic zero-free region. Bounded-height zeros lie a fixed distance from 1, so are covered as well. The coefficient

\[
(1-57.8875(0.681)\sqrt{\nu_0})\,0.68^{-2/3}/48.0718 > 0.026.
\]

Thus the integration over \(\nu\) in Gafni–Tao, Lemma 2.1, contributes \(o(h e^{-0.025V})\), also on the lower band since there \(\log x=L+O(\log L)\). Away from this fixed edge strip, partition the real parts into the same fixed thin strips used at logarithmic precision. The pointwise power savings in Lemma 2.2 still beat the threshold. The \(L^2\) bound in Lemma 2.3, followed by Markov, loses at most \(X^{o(1)}\) from the new truncation and threshold. The exponent of the exceptional measure remains at most \(0.90401+\xi\), by the \(\theta=0.32\) row of the earlier calculation, with \(\xi\) arbitrarily small. A bad cell-start remains bad at half the threshold after moving by \(c h e^{-0.025V}/L\). The Mangoldt sum changes at each end by at most \(O((1+|\Delta x|)L)\), and the length change is smaller still. The neighborhoods of the starts of different cells are disjoint. Their lengths are \(X^{0.32-o(1)}\), giving the asserted bound for the count of irregular cells. [Gafni–Tao, explicit formula and Lemmata 2.1–2.3](https://arxiv.org/html/2505.24017v1#S2) · [Bellotti, zero-free region](https://arxiv.org/pdf/2306.10680#page=3) · [Bellotti, density estimate, Theorem 1.2](https://arxiv.org/html/2311.05136#S1) · [Kedlaya, endpoint term in Theorem 9.9](https://kskedlaya.org/ant/chap-von-mangoldt.html)

Mark all irregular upper cells and every regular upper cell whose image \([B(x),B(x+h)]\) meets an irregular lower cell. A regular upper cell has \(\Delta P\asymp X Y/L\). With the error \(O(B(x+h))\) from the two endpoint excesses, the increase in \(C\) across its image is comparable to \(XY/L\). The nonprime summands are of order \(X/\sqrt L\) and contain every even integer in the band, so the image width is comparable to \(Y/\sqrt L\). These images have disjoint interiors by monotonicity and are wider than the lower cells. A single irregular lower cell therefore marks only \(O(1)\) regular upper cells. The number of marked upper cells remains \(O_\xi(X^{0.58401+\xi})\).

On an unmarked upper cell \([x,x+h]\) one has, uniformly,

\[
\frac{x}{h}\Delta a_1=S'(\log x)+O(L^{O(1)}e^{-0.025V}),\qquad
\frac{x}{h}\Delta a_2=R'(\log x)+O(L^{O(1)}e^{-0.025V}).       \tag{1}
\]

For the first identity, remove the prime-power terms from the Mangoldt sum and freeze \(y/\log y\) at the left endpoint. The size of the prime-power terms in either mesh is \(X^{o(1)}\), by spacing of powers and \(h\ll X^{0.32}\), while \(h=X^{0.32-o(1)}\). The freezing error is bounded by a fixed negative power of \(X\) in relative size. This gives \(\Delta P=(xh/\log x)(1+O(L^{O(1)}e^{-0.025V}))\). Expand \(a_1\) at the left endpoint of the cell with \(P(x)\) and \(x\) as variables. Its scaled increment equals

\[
 a_1(x)\left(1-\frac{x^2}{(2P(x)+1/4)\log x}\right)
       +O(L^{O(1)}e^{-0.025V}).
\]

The quadratic increment errors and the \(1/4\) contribute power-small terms. Replacing \(P(x)\) by \(I(x)\) now gives \(S'(\log x)\). For the other identity, put \(b=B(x)\), \(d=B(x+h)-B(x)\), and \(C_0(y)=T(y)-I(y)\). Summing over complete lower cells gives

\[
C(b+d)-C(b)=C_0'(b)d(1+O(L^{O(1)}e^{-0.025V})).
\]

The two incomplete lower cells add relative error \(O(e^{-0.030V})\), by bounding the sum of all integers within them and using \(d\asymp Y/\sqrt L\). Each cutoff excess is \(O(b)\), power-small relative to \(\Delta P\). Thus \(x d/(h b)=x^2/(b C_0'(b)\log x)+O(L^{O(1)}e^{-0.025V})\). Expand \(a_2\) and replace \(b\) by \(b_0\) using the cumulative prime number theorem. The resulting main term is \(R'(\log x)\) by implicit differentiation. This proves (1). On all cells the elementary oscillation bound for both rates is \(O(YL^{3/2}/X)\), including for arbitrary interior arguments, by counting all possible upper primes and using the even integers at the lower cutoff. [Previous two-mesh proof at logarithmic accuracy](../../SmallNormalTangencyAtThreeWayHits.md)

## Counting planes using the sharper derivative estimate

Set \(b=0.0261\), \(W=X^{1/3}e^{bV}\), and group starts of consecutive coincidence gaps into dyadic ranges \([H,2H)\). For \(H<X^{1/3}e^{-bV/2}\), the six fixed-power ranges and the \(H^2 L^{O(1)}+O(X^{0.58401+\xi})\) estimate bound each group by \(X^{2/3}e^{-bV}L^{O(1)}\). For \(H>X^{1/3}e^{bV}\), the same upper bound follows from spacing. In the remaining range, partition the octave into blocks of width \(W\). Collinear blocks contribute \(O(X/W+X^{0.58401+\xi}(1+W/H))\) by the previous argument using the logarithmically regular upper cells. All three coordinates \((\pi(p),t,B-\pi(B))\) in a noncollinear block lie on one plane by the existing determinant bound \(O(W^5L^3/X^2)<1\). Write \(n=(A,D,E)\) for a primitive integral normal. Its norm is at most \(R_0=C W^3L^2/X\), since it divides the cross product from a noncollinear integer triangle, whose area is bounded by \(R_0/2\) upon enlarging the absolute constant \(C\). The area obstruction bounds the total number of hits per such block by \(O(1+R_0/|n|)\). For \(r\le\max(|D|,|E|)<2r\) with \(r\) dyadic, every hit in the block obeys

\[
 |A+D a_1(p)+E a_2(p)|\ll rWL^{3/2}/X.                       \tag{2}
\]

Here \(r\ge1\), since a plane with \(D=E=0\) has constant prime rank. [Determinant, area, gap and collinearity estimates](../../ThreeWayCurvatureBound.md)

Take \(\eta=e^{-0.024V}\). On a regular, unmarked cell with
\[
\left|\tau_n(\log x)\right|\ge 2\eta,\qquad
\tau_n(w)=(D+E f'(S(w)))/r,
\]

the increment of \(G_n(x)=(A+D a_1(x)+E a_2(x))/r\), oriented by the sign of \(\tau_n\), is at least \(s=cY\eta/(X\sqrt L)\) by (1). Its absolute increment on all cells is at most \(M s\), where \(M\) can be chosen uniformly as \(L^{O(1)}\eta^{-1}=X^{o(1)}\). Apply the debt construction to the marked cells. At each mark discard the cell and add \(2\lceil M\rceil+1\) units of debt. While debt is positive discard every unmarked cell and pay one unit per discarded unmarked cell. Between two kept starts in a fixed sign interval \(|\tau_n|\ge2\eta\), discarded runs have paid all their debt and their aggregate signed increments are at least \(s/2\) per step. The number of discarded starts is \(O_\xi(X^{0.58401+\xi+o(1)})\), independently of \(n\). These cells contain at most one start of the \(H\)-separated gaps per cell.

For a hit with \(|\tau_n(\log p)|\ge3\eta\), its cell start lies in such a sign interval, since \(|\tau_n'(w)|=O(L^{-2})\) and the mesh step in \(w\) is \(O(Y/X)\). There are at most two sign intervals by strict monotonicity of \(f'\) in \(S\) when \(E\ne 0\), or at most one when \(E=0\). On the kept starts in either interval, (2), the oscillation bound and the lower bound \(s/2\) on signed increments confine the possible hits for this normal to an interval of width \(O(W\eta^{-1}L^{O(1)})\). The \(H\)-separated starts therefore cost \(O(1+(W/H)\eta^{-1}L^{O(1)})\) per normal. There are \(O(R_0^3)=e^{O(V)}\) normals to consider. Summing and adding the discarded cells gives \(O_\xi(X^{0.58401+\xi+o(1)}+e^{O(V)})\) such starts per gap group.

The remaining possibilities have \(|\tau_n(\log p)|<3\eta\), and then \(|E|\asymp r\). Change the sign of \(n\) if needed to take \(E>0\). The function \(F_n(s)=A+D s+E f(s)\) has a unique stationary point \(s_*\) in the fixed enlarged band \(s\in S([\log(X/2),\log(4X)])\). Indeed \(f'(s)\) is strictly monotone, its change from either original endpoint to its enlarged endpoint is \(\gg L^{-2}\), and \(|D+Ef'(S(\log p))|\ll r\eta\). Hence \(|S(\log p)-s_*|\ll L^{3/2}\eta\), and (2) and the approximation to the rates give

\[
 |F_n(S(\log p))|\ll r\epsilon,\qquad
 d_n:=|F_n(s_*)|/r\ll L^{3/2}\eta^2+\epsilon.                 \tag{3}
\]

The factor \(L^{3/2}\) in the second estimate follows by Taylor expansion at \(s_*\) and \(|F_n''|\asymp rL^{-3/2}\).

For \(d_n\le C_1\epsilon\), with \(C_1\) a fixed sufficiently large constant, the set of \(s\) satisfying (3) has length \(O(L^{O(1)}\sqrt\epsilon)\) and at most two components by the fixed sign of \(F_n''\). For \(z\le d_n<2z\) with \(z>C_1\epsilon\), it has length \(O(L^{O(1)}\epsilon/\sqrt z)\) in at most two components. To see the latter, any point in the sublevel satisfies \(|F_n(s)-F_n(s_*)|\gg rz\), hence \(|s-s_*|\gg L^{3/4}\sqrt z\) by the curvature upper bound. On either side of the stationary point the derivative is then bounded below in magnitude by \(\gg rL^{-3/4}\sqrt z\), so the sublevel width follows from the mean-value theorem. Restrictions to the original band and to \(|\tau_n|<3\eta\) can only shrink this cover.

## Counting the normal vectors for each discrepancy scale

On the range of \(u=-f'(s_*)\) in the enlarged band set \(g(u)=u s_*+f(s_*)\). Then \(g'(u)=s_*\), \(g''(u)=-1/f''(s_*)\asymp L^{3/2}\), and \(u+1=O(L^{-1})\). Set \(m=\lceil L^{3/4}\rceil\) and use \(g_0(z)=g(z/m-1)\); its curvature is between fixed positive constants. Its range of arguments is inside \([-2,2]\), so extend \(g_0\) to that fixed domain by quadratics matching its value and first two derivatives at the ends. This is \(C^2\) with the same curvature bounds, and the implied constant of Huang's Theorem 4 is now uniform in \(X\). At \(u=D/E\) the value \(E g(u)+A\) equals \(F_n(s_*)\). The map \((D,E)\mapsto(m(D+E),E)\) is injective, with horizontal argument \(m(D/E+1)\), and denominator \(E\le2r\).

For every \(z>0\), the number of such normals in the shell with \(d_n\le z\) is \(O(L^{O(1)}(zr^3+r^{4/3}))\) when \(z\ge\epsilon\). If \(rz\ge1/4\), count \(O(1+rz)\) choices of \(A\) for each of \(O(r^2)\) pairs \((D,E)\). If \(rz<1/4\), apply Huang with \(\delta=2rz<1/2\) and \(Q=\lceil 2r\rceil\); at most one \(A\) occurs for each pair. The theorem gives

\[
O(zr^3+\sqrt z\,r^2\log(1/(2rz))+r^{4/3}).
\]

The middle term is at most \(L^{O(1)}(zr^3+r^{4/3})\) by the arithmetic-geometric mean inequality and \(z\ge\epsilon\). No coprimality condition on the mapped pair is required. [Huang, Theorem 4](https://arxiv.org/pdf/1403.7388#page=6)

Sum the sublevel lengths over the normals in the shell \(r\) by grouping \(d_n\) dyadically between \(C_1\epsilon\) and \(O(L^{3/2}\eta^2+\epsilon)\). The first group contributes \(O(L^{O(1)}(\epsilon^{3/2}r^3+\sqrt\epsilon\,r^{4/3}))\). A group at \(z\) contributes \(O(L^{O(1)}(\epsilon\sqrt z\,r^3+\epsilon r^{4/3}/\sqrt z))\). Summing the geometric series gives

\[
 O(L^{O(1)}(\epsilon\eta\,r^3+\sqrt\epsilon\,r^{4/3})).
\]

Changing variables from \(s\) to the prime argument costs \(O(X\sqrt L)\) in lengths. Each connected interval of length \(U\) meets at most \(2+U/W\) blocks. Each normal has at most two covering intervals, and there are \(O(r^3 L^{O(1)})\) possible normals in the shell even without the discrepancy estimate since (2) gives \(|A|\ll r\sqrt L\). Weight the total by the number of hits in each block, \(O(1+R_0/r)\). Summing over \(r\le R_0\) gives

\[
 O\left(L^{O(1)}
  \left[\frac{X}{W}\bigl(\epsilon\eta R_0^3+
         \sqrt\epsilon\,R_0^{4/3}\bigr)+R_0^3\right]\right).
\]

All weighted powers of \(r\) grow geometrically so this also bounds the shell sum up to fixed powers of \(L\). Relative to \(X^{2/3}\) the first two terms have exponential coefficients \(8b-0.236=-0.0272\) and \(3b-0.106=-0.0277\). The last term is \(X^{o(1)}\). The other ranges and collinear blocks cost at most \(X^{2/3}e^{-bV}L^{O(1)}\) or a fixed power below \(2/3\). Summing the \(O(\log X)\) gap groups and including the final hit in the octave gives the stated bound.

This improves the subexponential factor at exponent \(2/3\). A fixed power below \(2/3\) would require additional information in the near-tangent range. The explicit formula allows a hypothetical zero of real part \(1-o(1)\) at ordinate comparable to \(X^{1-\theta}\) to contribute to a short-interval increment at relative size \(X^{-o(1)}\). The current zero-free region and an exceptional-set estimate based solely on the second moment do not turn this contribution into a power-small error on most cells.
