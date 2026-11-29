# The remaining plane normals in the three-way count

Let \(X\le p<2X\) be the last prime at an exact coincidence \(P(p)=T(t)=C(B)\), let \(L=\log X\) and \(V=L^{3/5}(\log L)^{-1/5}\). The argument below saves a fixed power on all but the near-tangent small-normal configurations of the existing proof. It makes no claim to improve the unrestricted exponent \(2/3\). [Existing bound and notation](ThreeWayCurvatureBound.md)

## A power saving for the transverse configurations

Fix \(\delta=1/200\), \(W=X^{1/3+\delta}\) and \(N=X^{3\delta}\). Classify starts of consecutive exact-hit gaps into dyadic ranges \([H,2H)\). Up to an immaterial adjustment at the endpoints, it suffices to consider

\[
 X^{1/3-\delta/4}\le H\le X^{1/3+\delta/4}. \tag{1}
\]

Outside (1) the spacing bound, the fixed margins in the six rows of the gap table, and its bound \(H^2L^{O(1)}+O(X^{0.58401+\varepsilon})\) give a fixed power below \(2/3\). Starts in each group are \(H\)-separated. Use blocks of length \(W\). Since \(W^5L^3/X^2=o(1)\), all the hit vectors \((\pi(p),t,B-\pi(B))\) within a block are coplanar, by the first-order determinant bound. Collinear blocks contribute at most two starts after removing the blocks meeting irregular upper cells at scale \(X^{0.32}\). Their total cost is \(O(X/W+X^{0.58401+\varepsilon}(1+W/H))\). Blocks having a primitive normal of size at least \(N\) contribute \(O(X/W+W^2L^2/N)\), by the convex-hull area bound. Both estimates have a fixed power margin.

In a remaining block choose its primitive normal \(n=(A,D,E)\), with \(0<|n|<N\), and put \(M=\max(|D|,|E|)>0\). Let \(a_1(x)=x/\sqrt{2P(x)+1/4}\) and \(a_2(x)=x/B(x)\), where \(B(x)\) is the first nonprime cutoff reaching \(P(x)\). The actual secants give, at every hit of this block,

\[
 |G_n(p)|\ll WL^{3/2}/X,qquad
 G_n(x)=\frac{A+D a_1(x)+E a_2(x)}M. \tag{2}
\]

Let \(I(x)=\int_2^x y/\log y\,dy\), \(w=\log x\), and define the smooth ratios \(S(w)=x/\sqrt{2I(x)}\), \(R(w)=x/b_0(x)\), where \(T(b_0)-I(b_0)=I(x)\). Use \(R=f(S)\). The derivative estimates in the existing proof give \(S'\asymp L^{-1/2}\), \(f'=1+O(L^{-1})\), and \(f''=-S^{-3}+O((\log S)S^{-5})\). In particular \(f'\), composed with \(S\), is strictly monotone on the octave. For any fixed \(K>0\) define

\[
 \tau_n(w)=\frac{D+E f'(S(w))}{M}.
\]

**Claim.** All but \(O_K(X^{2/3-10^{-5}})\) exact hits in the octave are starts from (1) lying in blocks with a normal as above and satisfying \(|\tau_n(\log p)|<3L^{-K}\). The implied constant can depend on \(K\).

Use the joint upper and lower mesh with exponent \(\theta=0.32\), as in the proof of the prime-block theorem. The main cells have length \(Y\asymp X^{0.32}\), and the lower cells have length \(Y/(\sqrt L L^J)\), where \(J\) can be any sufficiently large fixed parameter. Impose a regularity threshold of width divided by \(L^D\) for the Mangoldt sum, with \(D\) fixed and sufficiently large in terms of \(K\). The zero-density proof leaves the same exponent \(0.90401\) for the bad measure after such changes. Logarithmic factors can be absorbed in \(X^\varepsilon\). Mark the irregular upper cells and the regular upper cells whose lower images meet an irregular lower cell. Regular upper images have disjoint interiors and widths \(\asymp Y/\sqrt L\), so each lower cell marks \(O(1)\) of them. The number of marks is \(O(X^{0.58401+\varepsilon})\). [The double mesh and the marking argument](PolynomialPrimeBlocks.md) · [Gafni and Tao, Lemmas 2.1–2.3](https://arxiv.org/html/2505.24017v1)

On each unmarked cell \([x,x+h]\), for any predetermined \(K\), the true increments satisfy

\[
 \frac{x}{h}\bigl(a_1(x+h)-a_1(x)\bigr)=S'(\log x)+O_K(L^{-K-2}),
 \qquad
 \frac{x}{h}\bigl(a_2(x+h)-a_2(x)\bigr)=R'(\log x)+O_K(L^{-K-2}). \tag{3}
\]

For the first identity, write \(v_1=\sqrt{2P(x)+1/4}\). The regularity and partial summation replace the prime-sum increment by \(xh/\log x\) with relative error \(O_K(L^{-K-10})\) after taking \(D\) sufficiently large. Expanding the ratio at the left endpoint gives \(a_1(x)[1-x^2/(v_1^2\log x)]\) on the right of (3), up to that error times a fixed power of \(L\) and errors \(O(hL^C/X)\). Replacing \(P\) by \(I\) in this expression is valid at all fixed inverse powers of \(L\), even though the cumulative bound has only a subexponential saving. The resulting expression is exactly \(S'(\log x)\).

For the second identity, write \(b=B(x)\), \(d=B(x+h)-B(x)\), and \(C_0(y)=T(y)-I(y)\). The regular complete lower cells give \(C(b+d)-C(b)=C_0'(b)d(1+O_K(L^{-K-10}))\) after increasing \(D,J\). The two incomplete lower cells are negligible because their widths are \(O(L^{-J})\) times \(d\). The difference of the two cutoff excesses is \(O(b)\), negligible relative to \(xh/\log x\) at all fixed log powers. Consequently \((x/h)(d/b)=x^2/(b C_0'(b)\log x)+O_K(L^{-K-8})\). The first-order expansion of \(a_2\) and the subexponentially close replacement \(b\mapsto b_0(x)\) give \(R'(\log x)\) by implicit differentiation. The term \(1/2\) in \(C_0'\) can be retained exactly and the errors from quadratic increments are power small. This proves (3) using only the existing analytic input.

For each \(n\), the set \(|\tau_n|\ge2L^{-K}\) consists of at most two intervals of fixed sign. If \(E=0\), the sign is fixed on the full band. Formula (3) implies, in a good cell lying between two mesh starts in the same such interval, that the signed increment in \(G_n\) is at least \(s=cY/(XL^{K+1/2})\). On all cells its absolute increment is at most \(M_0s\) for a factor \(M_0=L^{O_K(1)}\), uniformly in the normal, by the elementary bound on cutoff oscillation.

Apply the existing debt procedure with this factor. It removes \(O_K(X^{0.58401+\varepsilon})\) cells independently of \(n\). For two kept starts in one sign interval, every cell between them lies in the same interval, and each removed run between them has paid its debt fully. The signed change is at least \(s/2\) per mesh step. Each removed cell contributes at most one of the \(H\)-separated starts, since \(Y<H\). If a candidate prime in a kept cell satisfies \(|\tau_n(\log p)|\ge3L^{-K}\), its cell start lies in the same sign interval, because \(\tau_n'\) is bounded and a cell has log width \(O(Y/X)\). The within-cell oscillation only enlarges the tolerance in (2) by \(O(YL^{3/2}/X)\). It follows that for one \(n\) the surviving starts with (2) lie in at most two intervals of total width \(O_K(W L^{K+2})\). Counting starts there costs \(O_K(1+(W/H)L^{K+2})\).

There are \(O(N^3)\) normals below the cut. Their transverse contribution per gap group is at most \(O_K(N^3(1+W/H)L^{K+2})=X^{(41/4)\delta+o(1)}\). The other power margins above absorb the \(O(\log X)\) gap groups. This proves the claim.

The remaining configurations satisfy two simultaneous conditions on the smooth model,

\[
 |A+D S+E f(S)|\ll M e^{-0.20V},\qquad
 |D+E f'(S)|< 3M L^{-K}. \tag{4}
\]

Here \(E\ne0\) and \(|E|\asymp M\). They lie near the dual tangent curve \(A/E=S f'(S)-f(S)\), \(D/E=-f'(S)\). The first condition in (4) is much weaker than the corresponding condition (2) on the genuine ratios. A normal with polynomially large \(|E|\) can approximate both coefficients of that dual curve at every point by rounding to integers, so (4) alone does not give a power saving.

## Why the available first-derivative information leaves this case open

There is a concrete obstruction to upgrading the sublevel-length proof using only the uniform errors in the values and the estimates of first derivatives through all fixed log orders. Let \(w_0=L+\log(3/2)\), fix \(E\asymp X^\delta\), and round \(D=-E f'(S(w_0))\), \(A=E(S(w_0)f'(S(w_0))-f(S(w_0)))\) to integers. Divide out a common divisor if needed. The normalized function \(g(w)=(A+D S(w)+E R(w))/M\) and its first derivative have size \(O(\sqrt L/X^\delta)\) at \(w_0\). Set \(\epsilon=e^{-\kappa V}\) for any fixed \(\kappa>0\), and \(d=\epsilon^{1/2}/L^5\). A smooth cutoff \(\chi\) supported on \(|w-w_0|\le2d\) and equal to 1 on \(|w-w_0|\le d\) gives the modified rate

\[
 \widetilde R(w)=R(w)-\chi(w)g(w)/(E/M).
\]

The bounds on the smooth derivatives give \(\widetilde R-R=O(\epsilon)\) and \(\widetilde R'-R'=O(\epsilon^{1/2}L^{O(1)})\). The latter is smaller than every fixed inverse power of \(L\). Yet the plane expression with \(\widetilde R\) vanishes identically on the inner interval, which corresponds to prime arguments of total width \(X^{1-o(1)}\).

This modification can preserve the identity between the two smooth cutoffs using a single cumulative weighted sum. Leave \(I(x)\) unchanged on the upper band, put \(\widetilde b(x)=x/\widetilde R(\log x)\), and prescribe \(\widetilde P(\widetilde b(x))=T(\widetilde b(x))-I(x)\) on the disjoint lower band. The map \(\widetilde b\) is increasing, because \(\widetilde R\asymp\sqrt L\) and \(\widetilde R'=O(L^{-1/2})\). It agrees with the original near the edges, so \(\widetilde P\) attaches to \(I\). By the derivative bounds and the chain rule, its cumulative error relative to \(y^2\) is \(O(\epsilon L^{O(1)})\) and its derivative error relative to \(y/\log y\) is \(O(\epsilon^{1/2}L^{O(1)})\). This construction concerns smooth rate models. It does not assert the existence of any extra coincidences for genuine primes. It shows that a proof bounding the width of near-orthogonality from those value and first-derivative estimates needs an additional input.

## Two possible extra inputs and their scales

Appending the actual endpoint \(B\), the ordinal \(\pi(B)\), or the upper endpoint \(p\) to the lattice vector would be useful only if the new axis had a sufficiently accurate affine expansion on blocks of power width \(W>X^{1/3}\). With the old errors \(O(W^2L^C/X)\) in the two transverse directions, a three-row minor using the additional column with affine error \(E_4\) is bounded by \(O(W^3 L^C E_4/X)\). Estimates for prime counts in short intervals with only fixed log precision give \(E_4=O(W/L^A)\), which produces the threshold \(W<X^{1/4}\) up to logs. Rounding a prescribed smooth fourth coordinate gives \(E_4=O(1)\), which reaches only \(X^{1/3}\) up to logs. To get rank at most two in four coordinates beyond that scale by this direct method would require \(E_4\ll X^{-3\delta}L^{-C}\) at \(W=X^{1/3+\delta}\), or an extra exact cancellation or divisibility in the minors. A vanishing four-row determinant alone gives rank at most three and leaves the original two-dimensional planar configurations possible.

For the joint phase filter, a box with both normalized phase widths \(\eta\) has expected mass \(X\eta^2\) up to logarithmic factors. To bound the total number of exact hits by \(X^{2/3-\xi}\) from this inclusion alone requires widths \(\eta\lesssim X^{-1/6-\xi/2}\) up to log powers and a counting error of the same order or smaller. The known joint discrepancy yields subexponential widths and error. It also does not bound the phase distribution within the particular near-tangent blocks left by (4). [Actual two-phase recurrence and discrepancy](determinant241_bilateral.md)
