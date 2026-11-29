# A stronger unconditional count of the three-way coincidences

Write \(T(t)=t(t+1)/2\), \(P(x)=\sum_{p\le x}p\), where the sum is over primes, and \(C(B)=T(B)-P(B)\). Let \(N(X)\) count the coincidences \(P(p)=T(t)=C(B)\) with \(X\le p<2X\), \(p\) prime, and \(B\) the last nonprime summand. With \(L=\log X\) and \(V=L^{3/5}(\log L)^{-1/5}\), one has

\[
                 N(X)\ll X^{2/3}e^{-0.023 V}.
\]

This applies to all exact coincidences. The earlier bound was \(X^{2/3}e^{-0.001V}\). The new estimate uses the scarcity of integral planes whose smooth normal expression takes a value close to zero at a stationary point. [Earlier bound and its gap estimates](../../ThreeWayCurvatureBound.md)

## Reduction to integral normals

Count starts of consecutive coincidence gaps \(H\le p'-p<2H\), with \(H\) dyadic. Such starts are \(H\)-separated. Take

\[
 b=0.0235,\qquad W=X^{1/3}e^{bV},\qquad
 X^{1/3}e^{-bV/2}\le H\le X^{1/3}e^{bV}.
\tag{1}
\]

Outside this range the earlier estimates give a bound \(X^{2/3}e^{-bV}L^{O(1)}\). For the smaller \(H\), use the fixed power margins for \(H<X^{0.32}\) and the bound \(H^2 L^{O(1)}+O(X^{0.58401+\eta})\) above that scale, with \(\eta>0\) small and fixed. For the larger \(H\), use the spacing bound \(O(X/H+1)\). Adding the last hit in the octave costs at most one. [Gap table and spacing proof](../../ThreeWayCurvatureBound.md)

Divide the prime argument into blocks of width \(W\). In a block, associate the lattice vectors \((k,t,j)\) to all its hits, where \(k=\pi(p)\) and \(j=B-\pi(B)\). The determinant and area estimates of the earlier proof apply to this width, since \(W^5L^3/X^2=o(1)\). A difference with prime-rank increment \(\ell\) is within \(O(W^2L^{3/2}/X)\) of \(\ell(1,a_1(p),a_2(p))\), with

\[
 a_1(p)=\frac{p}{\sqrt{2P(p)+1/4}},\qquad a_2(p)=\frac pB .
\]

This follows by dividing the common increment of the three exact sums by the means of their added terms. The determinant of any three differences is an integer of size \(O(W^5L^3/X^2)\), so the vectors are coplanar. In the plane, the tube about the indicated line has width \(O(W^2L^{3/2}/X)\) and length \(O(W\sqrt L)\). Its area is \(O(W^3L^2/X)\).

For a block with a noncollinear triple, let \(n=(A,D,E)\) be a primitive integral normal. Choose a sufficiently large absolute constant \(c_0\) and set \(R=c_0W^3L^2/X\). An integer triangle has area at least \(|n|/2\), so \(|n|\le R\). Triangulating the convex hull using all the hits gives \(O(1+R/|n|)\) hits in the block. The proportional secant estimate from the same mean-of-terms argument gives, at each hit in the block,

\[
 |A+D a_1(p)+E a_2(p)|
       \ll \max(|D|,|E|)\,WL^{3/2}/X.
\tag{2}
\]

Indeed, dividing the difference by \(\ell>0\), with the earlier hit as anchor, leaves an error \(O(WL^{3/2}/X)\) in each transverse coordinate. Anchoring at the later hit gives the same estimate by the same mean identities. The hits have distinct \(k\), so \((D,E)\ne(0,0)\).

The collinear blocks contribute \(O(X/W+X^{0.58401+\eta}(1+W/H))\). The earlier short-interval argument uses the upper mesh of width \(X^{0.32}\), which is \(o(H/L^a)\) for all fixed \(a>0\) in (1). In an unmarked collinear block, three \(H\)-separated starts would force a common squared \((k,t)\)-slope to be both \(\log x+o(1)\), from the mean of the actual intervening primes, and \(\log x-1/2+o(1)\), from \(p^2/(2P(p)+1/4)\). The count of marked blocks remains \(O(X^{0.58401+\eta})\). [Secants, planar area and collinear blocks](../../ThreeWayCurvatureBound.md)

## Smooth reduction

Put \(I(x)=\int_2^x y/\log y\,dy\). Let \(b_0(x)\) be the large solution of \(T(b_0)-I(b_0)=I(x)\), and set \(S(w)=e^w/\sqrt{2I(e^w)}\) and \(F(w)=e^w/b_0(e^w)\). On the band \(\log(X/2)\le w\le\log(4X)\), write \(F=f(S)\). The smooth estimates in the earlier proof give

\[
 S'(w)\asymp L^{-1/2},\qquad
 f'(S)=1+O(L^{-1}),\qquad -f''(S)\asymp L^{-3/2}.
\tag{3}
\]

Let \(J_0\) and \(J_1\) be the images under \(S\) of the octave and the wider band, respectively. The two endpoint separations between \(J_0\) and \(J_1\) are \(\asymp L^{-1/2}\).

Use the tolerance \(\epsilon=e^{-0.212V}\). Bellotti gives \(\pi(y)-\operatorname{li}(y)\ll y\exp(-0.212579V(\log y))\). Partial summation gives \(P(y)-I(y)=O(y^2e^{-0.2124V})\) on the two scales \(y\asymp X\) and \(y\asymp X/\sqrt L\). Split the integral at \(y^{0.999}\). The contribution below that point is \(O(y^{1.998})\), and \(0.212579(0.999)^{3/5}>0.2124\) gives the required decay above it. On both scales \(V(\log y)=V+o(1)\). Inverting \(T-I\) and taking the square root of \(2P(p)+1/4\) costs at most fixed powers of \(L\) in the normalized ratios. Since \(B\) is an exact cut, \(T(B)-P(B)=P(p)\). Thus \(a_1(p)=S(\log p)+O(\epsilon)\) and \(a_2(p)=F(\log p)+O(\epsilon)\). The error in (2) is \(o(\epsilon)\) after division by \(\max(|D|,|E|)\). Every hit in a noncollinear block therefore belongs to the set

\[
 \mathcal I_{A,D,E}
 =\{s\in J_0:\ |A+D s+E f(s)|\le c_1 \epsilon\max(|D|,|E|)\}
\tag{4}
\]

in the coordinate \(s=S(\log p)\), for an absolute \(c_1\). [Smooth differentiation](../../ThreeWayCurvatureBound.md) · [Bellotti, following Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3)

## Summing the sublevel lengths

Fix a dyadic \(1\le r\le R\) and consider \((D,E)\) with \(r\le \max(|D|,|E|)<2r\). Write \(G(s)=Ds+Ef(s)\). Each set in (4) has at most two interval components by (3). For each pair, at most \(O(r\sqrt L)\) choices of \(A\) give a nonempty set, since \(|s|,|f(s)|\ll\sqrt L\).

If \(|D|>2|E|\), then \(|G'|\gg r\) on \(J_0\). If \(|D|\le2|E|\) and \(G'\) has no zero in \(J_1\), then \(|E|\asymp r\). By (3), \(|G''|\asymp rL^{-3/2}\), and the buffer from \(J_0\) to the ends of \(J_1\) gives \(|G'|\gg r L^{-2}\) on \(J_0\). In either case the sum of the lengths for this pair is \(O(\epsilon r L^{O(1)})\).

For the remaining pairs there is a unique stationary point \(s_*\in J_1\). Write \(v=G(s_*)\) and \(d=|A+v|\). Taylor's theorem with (3) gives \(|G(s)-v|\asymp rL^{-3/2}|s-s_*|^2\) and \(|G'(s)|\asymp rL^{-3/2}|s-s_*|\). Whenever \(d>4c_1 r\epsilon\), the length in (4) is at most

\[
                     \epsilon \sqrt{r/d}\, L^{O(1)} .
\tag{5}
\]

For all \(d\), the bound \(\sqrt\epsilon\,L^{O(1)}\) follows by the second-derivative bound on each monotone side. For a fixed pair, every integer \(A\) except one nearest to \(-v\) has \(d\ge1/2\). Summing (5) over these \(A\) gives \(O(\epsilon r L^{O(1)})\), by the bound for the sum of \(i^{-1/2}\) for \(i\le O(r\sqrt L)\). For the nearest \(A\) with \(d\ge r^{-2/3}\), (5) gives \(O(\epsilon r^{5/6} L^{O(1)})\). These uses of (5) are valid because \(r^{5/3}\epsilon=o(1)\) uniformly for \(r\le R\), using \(5b<0.212\). As there are \(O(r^2)\) pairs, the total of these contributions is \(O(\epsilon r^3 L^{O(1)})\).

It remains to count pairs with \(\|v\|<r^{-2/3}\), writing \(\|v\|\) for distance to the nearest integer. Reverse both signs if necessary so that \(E>0\). Put \(u=D/E\) and define \(h(u)=u s_*+f(s_*)\) on \(-f'(J_1)\), where \(u+f'(s_*)=0\). Then

\[
 v=E h(D/E),\qquad h'(u)=s_*,\qquad h''(u)=-1/f''(s_*)\asymp L^{3/2}.
\]

To apply a rational-point count uniformly as \(X\) varies, let \(m=\lceil L^{3/4}\rceil\) and define \(h_0(z)=h(-1+z/m)\) on the transformed interval \(z=m(u+1)\). This interval is contained in \([-2,2]\) for sufficiently large \(X\), since \(u+1=O(L^{-1})\). The second derivative of \(h_0\) is bounded above and below by positive absolute constants. Extend \(h_0\) to \([-2,2]\) at each end using the quadratic that matches its value, first derivative and second derivative at that endpoint. The extended function is \(C^2\) with the same uniform bounds.

Each pair maps injectively to \((a,q)=(m(D+E),E)\) and \(q\le2r\). The test is \(\|q h_0(a/q)\|<r^{-2/3}\). Huang's Theorem 4 applies to this \(C^2\) family on the fixed interval. Its constant depends only on the interval and the two curvature bounds, and it counts pairs without a coprimality condition. At \(Q=2r,\ \delta=r^{-2/3}\), it gives \(O(r^{4/3})\) pairs, since the three terms are \(O(r^{4/3})\), \(O(r^{7/6}\log r)\) and \(O(r^{4/3})\). Bounded \(r\) are covered using the trivial count. Multiplying by the universal length for each remaining nearest level proves

\[
 \sum_{\substack{r\le \max(|D|,|E|)<2r \\ A\in\mathbb Z}}
         |\mathcal I_{A,D,E}|
        \ll L^{O(1)}\left(\epsilon r^3+\sqrt\epsilon\,r^{4/3}\right).
\tag{6}
\]

[Huang, Theorem 4 and the definition of its counting function](https://arxiv.org/pdf/1403.7388#page=6)

## Counting blocks

Changing \(s\) back to \(p\) multiplies length by at most \(O(X\sqrt L)\), by (3). Each interval component then meets at most its length divided by \(W\), plus two blocks. A shell \(r\) has \(O(r^3\sqrt L)\) nonempty sets with at most two components each. A block with a normal in this shell has \(O(1+R/r)\) hits. From (6) the shell contribution is at most

\[
 L^{O(1)}(1+R/r)\left[
 \frac XW\left(\epsilon r^3+\sqrt\epsilon\,r^{4/3}\right)+r^3
 \right].
\]

Since \(1\le r\le R\), the dyadic sums of \((1+R/r)r^\alpha\) are \(O(R^\alpha)\) for the two powers \(\alpha=3,4/3\). The total noncollinear cost per gap group is

\[
 L^{O(1)}
 \left[\frac XW\left(\epsilon R^3+\sqrt\epsilon\,R^{4/3}\right)+R^3\right].
\]

The first two terms relative to \(X^{2/3}\), before fixed powers of \(L\), have exponents \((8b-0.212)V=-0.024V\) and \((3b-0.106)V=-0.0355V\). The standalone \(R^3=X^{o(1)}\) is negligible. The unmarked collinear contribution and the contributions outside (1) have exponent at most \(-bV=-0.0235V\), and the marked contribution has a fixed power margin. Absorb the logarithmic factors and the \(O(L)\) gap groups in the margin above \(0.023\). This proves the asserted bound.

The bound grows with \(X\). A single additional coincidence far beyond the verified range is compatible with it.
