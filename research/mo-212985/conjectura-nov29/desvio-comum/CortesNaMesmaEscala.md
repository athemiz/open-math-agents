# Comparing the actual prime-sum errors at the two cutoffs

Let \(P(x)\) be the sum of primes through \(x\), \(T(y)=y(y+1)/2\), \(C(B)=T(B)-P(B)\), and \(I(y)=\int_2^y t/\log t\,dt\). Define a real number \(s(y)\) for each sufficiently large real \(y\) by the equation
\[
       P(y)+1/8=e^{-2s(y)}\big(I(e^{s(y)}y)+1/8\big),\qquad |s(y)|<1.
       \tag{1}
\]
This number measures the change of argument of the smooth prime sum required to fit the genuine sum at \(y\). For a prime \(p\) put \(B=\min\{m\ge1:C(m)\ge P(p)\}\). The cutoff \(B\) is a nonprime. All logarithms are natural.

1. For **all** such primes, the signed displacement of the pair of genuine ratios from the smooth curve, measured at the genuine upper ratio, is
   \[
        c(p)\big(s(B)-s(p)\big)+O(\log p/p),\qquad
        c(p)\sim\frac{1}{2(\log p)^{3/2}}.                         \tag{2}
   \]
   The two prime-sum errors in this difference belong to the same prime sequence.
2. A fixed power saving for this displacement at **every sufficiently large terminal prime** is equivalent to \(P(x)=I(x)+O(x^{2-\eta})\) for some \(\eta>0\), allowing a change of exponent. In particular, it would imply a fixed zero-free strip to the left of \(\Re s=1\) for the Riemann zeta function.
3. For any fixed \(\alpha>0\), the number of genuine triples in \(X\le p<2X\) satisfying \(|s(B)-s(p)|\le p^{-\alpha}\) is \(O_\alpha(X^{2/3-\delta_\alpha})\), where one may take \(\delta_\alpha=\min(\alpha/100,1/1000)/16\). This uses no zero-free-strip assumption. A sufficient input for a power saving on the **unrestricted** count would be the comparison at the actual triples alone. Even an unrestricted improvement in the counting exponent would still allow an isolated coincidence. [Earlier unconditional count](../../ThreeWayCurvatureBound.md) · [Original problem](https://mathoverflow.net/questions/212985)

The verified Riemann hypothesis gives the prime-sum error at every cutoff with every exponent strictly below the square-root saving. Thus (2) holds with \(|Q(p)|\ll_\delta p^{-\delta}\) for every fixed \(0<\delta<1/2\). The stronger counts below use information from short prime intervals in addition to this comparison. [Independent verification of the Riemann hypothesis](https://math.mit.edu/~drew/grh/) · [Count for exact coincidences](../contagem/ThreeFifths.md) · [Count for simultaneous near coincidences](NearTriples.md)

## Exact change of argument

Put \(F_y(a)=e^{-2a}(I(e^a y)+1/8)-1/8\) and \(D(v)=2I(v)+1/4-vI'(v)\). Integration by parts gives \(D(v)\sim v^2/(2\log^2v)\). Thus
\[
  \partial_a F_y(a)=-e^{-2a}D(e^a y)\sim-y^2/(2\log^2y)
\]
uniformly on \(|a|\le1\). The classical prime-sum error \(P(y)-I(y)=O(y^2 e^{-c\sqrt{\log y}})\) gives existence and uniqueness in (1) by monotonicity and shows \(s(y)\to0\). Uniformly for large \(y\), \(|s(y)|\asymp |P(y)-I(y)|\log^2y/y^2\), with both sides zero when the two sums agree. [Axler, equation (1.3)](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf#page=2)

Define \(G(v)=T(v)-I(v)\) and take the unique large positive \(b_0(x)\) satisfying \(G(b_0(x))=I(x)\). Write \(z=e^{s(p)}\) and \(E=C(B)-P(p)\), so \(0\le E<B\). Equation (1) identifies \(zp/\sqrt{2I(zp)+1/4}\) exactly with \(p/\sqrt{2P(p)+1/4}\). At this same genuine upper ratio the signed difference in the lower ratio is
\[
  Q(p)=\frac pB-\frac{zp}{b_0(zp)}
      =-\frac{p}{B\,b_0(zp)G'(\xi)}\,[G(zB)-I(zp)] ,             \tag{3}
\]
where \(\xi\) lies between \(zB\) and \(b_0(zp)\). Direct substitution in (1) gives the identity
\[
  G(zB)-I(zp)
    =z^2 E+z^2\big(F_B(s(B))-F_B(s(p))\big)
        +(z-z^2)B/2+(1-z^2)/4.                                  \tag{4}
\]
In particular the term \(z^2E\) vanishes at a triple. The prime number theorem gives \(B\sim p/\sqrt{\log p}\), \(b_0(zp)\sim B\), and \(G'(\xi)\sim B\). Apply the mean-value theorem to the difference of the two \(F_B\) values in (4). The coefficient of \(s(B)-s(p)\) in (3) is positive and asymptotic to \(p/(2B\log^2 B)\); the other terms in (4) are \(O(B)\). This proves (2), with \(Q(p)\) the signed displacement. [Numerical check on actual upper and lower prime sums](check_shift.py)

## Recovering the global prime-sum error

If \(P(x)=I(x)+O(x^{2-\eta})\), equation (1), \(B\sim p/\sqrt{\log p}\) and (2) give \(Q(p)=O(p^{-\delta})\) at all large primes for some \(\delta>0\). For the converse suppose this last bound holds. Then (2) implies \(|s(B)-s(p)|\ll p^{-\beta}\) for some \(0<\beta<\min(\delta,1)\).

Start from any sufficiently large real \(y\). Choose the first prime \(p\) with \(P(p)\ge C(\lfloor y\rfloor)\). Since the overshoot is less than \(p\), one has \(p\sim y\sqrt{\log y}\). Its lower cutoff \(B\) satisfies
\[
                         |B-y|\ll 1+\sqrt{\log y}.                 \tag{5}
\]
Indeed if the upper overshoot is zero, the smallest lower cutoff is the last nonprime at or before \(\lfloor y\rfloor\); a plateau above 3 has length at most one. Otherwise \(B>\lfloor y\rfloor\). The next \(O(1+p/y)\) integers contain enough even integers to add at least \(p\) to the nonprime sum, which proves (5).

For \(|v-y|\ll1+\sqrt{\log y}\), trivial summation gives \(|P(v)-P(y)|\ll y(1+|v-y|)\), and \(|F_v(a)-F_y(a)|\ll y|v-y|\) uniformly in \(|a|\le1\). The derivative bound for \(F\) gives \(|s(v)-s(y)|\ll(1+|v-y|)\log^2y/y\). Thus \(|s(y)-s(p)|\ll y^{-\beta}\) after decreasing \(\beta\) if necessary. Iterate from \(y\) to this prime and repeat. Each new argument is at least twice its predecessor at sufficiently large height. Since \(s\) tends to zero along the sequence, the geometric sum yields \(|s(y)|\ll y^{-\beta}\) for all large real \(y\). Equation (1) now gives the global power estimate.

For completeness, partial summation of \(P(x)\) first against \(1/x\), then of \(\pi(x)\) against \(\log x\), yields \(\vartheta(x)=x+O(x^{1-\eta'} )\) for every \(0<\eta'<\min(\eta,1)\). Prime powers contribute \(O(\sqrt x\log^2 x)\), so \(\psi(x)=x+O(x^{1-\eta''})\) for \(0<\eta''<\min(\eta',1/2)\). The integral formula \( -\zeta'(w)/\zeta(w)=w/(w-1)+w\int_1^\infty(\psi(x)-x)x^{-w-1}\,dx\), initially in \(\Re w>1\), excludes zeros in \(\Re w>1-\eta''\). The transfer in (5) uses comparisons at primes selected from **arbitrary** \(y\); it gives no such implication for a bound stated only at triple coincidences.

In fact it suffices to test a subset \(\mathcal G\) of upper primes. Suppose that for every sufficiently large prime \(r\) there is \(q\in\mathcal G\) with \(|q-r|\le r^{1-\kappa}\) for a fixed \(0<\kappa<1\). A bound \(|Q(q)|\ll q^{-\delta}\) on \(\mathcal G\) alone again gives a fixed zero-free strip. To see this, choose \(r\) as the first upper prime in the construction of (5). The chosen \(q\) has \(|P(q)-P(r)|\ll r(1+|q-r|)\). Both canonical lower cutoffs are asymptotic to \(y\). On the interval between them, even summands give
\[
 |B(q)-y|\ll 1+\sqrt{\log y} +\frac{r(1+|q-r|)}{y}
                   \ll y^{1-\kappa}(\log y)^{O(1)}.
\]
Here the two endpoint overshoots of \(C\) cost \(O(y)\). The same modulus bound for \(s\) holds on this larger but still \(o(y)\) interval: the proof by trivial summation and the mean-value theorem is unchanged. It follows that \(|s(q)-s(y)|\ll y^{-\beta}\) for some positive \(\beta<\min(\delta,\kappa,1)\). The iteration works with \(q\sim y\sqrt{\log y}\). Consequently, in the absence of a fixed zero-free strip, for every such \(\kappa\) and every \(\delta>0\) there would be arbitrarily large prime centers \(r\) for which **every** prime \(q\) within \(r^{1-\kappa}\) has \(|Q(q)|>q^{-\delta}\). This conditional consequence requires no assertion about how widely spaced the true triple coincidences are.

## Transferring the estimate to the actual ratio

Write \(L=\log X\), \(d=\min(\alpha/100,1/1000)\), \(W=X^{1/3+d}\), \(N=X^{3d}\), and \(\gamma=\min(\alpha,1/4)\). Apply the gap grouping and containing-plane argument to the subset of triples in assertion 3. Only equality at the endpoints is used in forming and counting its consecutive gaps. For prime gap span between \(H\) and \(2H\), the starts in each group are \(H\)-separated. Outside \(X^{1/3-d/4}\le H\le X^{1/3+d/4}\), the gap table, bound (5) of the counting proof and spacing give the required saving. Within that range the collinear and large-normal blocks cost
\[
 O_\epsilon\left(X/W+W^2L^2/N+X^{0.58401+\epsilon}(1+W/H)\right).
\]
All three terms have the desired margin. Here \(W^5L^3/X^2=o(1)\), as required by the containing-plane argument. [Gap table, area bounds and collinear case](../../ThreeWayCurvatureBound.md)

For the remaining blocks, write \((A,D_1,D_2)\) for the primitive normal of size below \(N\), \(M=\max(|D_1|,|D_2|)>0\). At a hit, the ratio \(u=p/\sqrt{2P(p)+1/4}\) is the genuine one. Let \(S(x)=x/\sqrt{2I(x)+1/4}\), \(f(S(x))=x/b_0(x)\) on the enlarged band. The exact matching above gives \(f(u)=zp/b_0(zp)\). The secant estimate and (2) yield
\[
               |A+D_1u+D_2 f(u)|/M\ll X^{-\gamma} .
\]
The shift \(1/4\) in the smooth definition changes the previously used \(S\), and its first two log derivatives, by \(O(X^{-2}L^{O(1)})\). Thus the established bounds \(f'=1+O(1/L)\), \(f''\asymp -L^{-3/2}\) in magnitude and sign persist. By the first derivative if \(|D_1|>2|D_2|\), and otherwise by the one-sign second derivative, the possible \(u\) for a given normal belong to at most two intervals of total length \(O(L^{O(1)}X^{-\gamma/2})\). [Smooth curve and sublevel bounds](../../ThreeWayCurvatureBound.md)

To transfer those intervals to \(p\), one must use the actual ratio \(u\), since \(p\mapsto e^{s(p)}p\) need not preserve spacings on its own. Use the existing mesh of width \(Y\asymp X^{0.32}\) for \(u\). Discard \(O_\epsilon(X^{0.58401+\epsilon})\) cells once, independently of the normal. Between kept cell starts \(u\) increases by at least \(cY/(XL^2)\) per intervening mesh step, and its oscillation inside a cell is \(O(YL^{3/2}/X)\). For one normal the \(H\)-separated starts in the two intervals therefore number
\[
  O\!\left(1+L^{O(1)}(Y+X^{1-\gamma/2})/H\right).
\]
Each discarded cell has at most one start in the group. Summing over \(O(N^3)\) normals, the term involving \(X^{1-\gamma/2}\) has exponent at most \(2/3+9.25d-\gamma/2+o(1)\), with \(\gamma\ge100d\). The other terms and the \(O(\log X)\) gap groups give \(O_\alpha(X^{2/3-d/16})\) as asserted. [Kept-cell monotonicity for the actual prime sum](../../ThreeWayCurvatureBound.md) · [Related bounds for nearly tangent planes](../../SmallNormalTangencyAtThreeWayHits.md)
