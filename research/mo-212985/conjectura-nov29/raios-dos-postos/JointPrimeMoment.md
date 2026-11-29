# A joint prime moment excludes the two remaining directions with \(n\le 10\)

For a coincidence \(T(t)=P(p)=C(B)>28\), let \(p\) be the terminal prime and \(B\) the terminal nonprime. Here \(P(x)=\sum_{q\le x,\ q\text{ prime}}q\), \(T(t)=t(t+1)/2\), and \(C(B)=T(B)-P(B)\). Use \(g=\gcd(\pi(p)-5,t-7,B-\pi(B)-5)\) and write
\[
 t=7+wg,\qquad \pi(p)=5+kg,\qquad B-\pi(B)=5+(w-n)g.
\]
The two primitive directions still admitted by the existing enclosure for \(31\le\log B\le120\) are \((7,85,544)\) and \((10,179,1650)\). The joint prime moment excludes both on their full closed intervals. Together the two certificates prove **\(n\ge 11\) whenever \(31\le\log B\le120\)**, both for the displayed ranks measured from 28 and for the ranks measured from the empty prefixes. In the second case the definitions are \(g=\gcd(\pi(p),t,B-\pi(B))\), \(t=wg\), \(\pi(p)=kg\), and \(B-\pi(B)=(w-n)g\). [Original enclosure](../direcoes-do-encontro/LogarithmicBands.md), [list of directions](../direcoes-do-encontro/first-ten.json)

## Exact expressions at the two cuts

Set \(\rho=n/w\), \(\kappa=k/w\), \(\alpha=t/B\), \(u=t/p\). Introduce the integrated prime-counting function normalized by \(x^2\),
\[
 H(x)=\frac{1}{x^2}\int_0^x\pi(y)\,dy=\frac{\pi(x)}{x}-\frac{P(x)}{x^2}.
\]
Since \(P(B)=T(B)-T(t)\), \(P(p)=T(t)\), and the ranks have the expressions above, exact subtraction gives
\[
\begin{aligned}
 H(B)&=\frac{(1-\alpha)^2}{2}+\rho\alpha
        +\frac{3/2+\alpha/2-7\rho}{B},\\
 H(p)&=\kappa u-\frac{u^2}{2}+\frac{5-7\kappa-u/2}{p}.
\end{aligned}
\]
The two quadratic expressions are enclosed as
\(\rho-\rho^2/2+\tfrac12(\alpha-(1-\rho))^2\) and
\(\kappa^2/2-\tfrac12(u-\kappa)^2\), respectively. In the two ranges under consideration, \(0<t<B<p\) and \(0<\rho,\kappa<1\), so the final terms have absolute values below \(10/B\) and \(13/p\). For ranks measured from the empty prefixes, the quadratic terms stay the same and the final terms are \((\alpha-1)/(2B)\) and \(-u/(2p)\). The same intervals therefore test both conventions.

## Effective enclosure with the common term canceled

For \(L=\log x\), put
\[
 U(L)=\sum_{m=1}^{12}\frac{(m-1)!}{L^m},\qquad
 M(L)=\sum_{m=1}^{12}\frac{(m-1)!}{2^mL^m}.
\]
Let \(A=2\cdot10^{12}\), \(c=0.024334\), and \(R(y)=\vartheta(y)-y\). For all \(y\ge A\) we have \(|R(y)|<cy/\log^3y\). The derivatives of \(xU(\log x)\) and \(x^2M(\log x)\) are \(1/L-12!/L^{13}\) and \(x/L-(12!/2^{12})x/L^{13}\). Partial summation on \((A,x]\) gives
\[
\begin{aligned}
 \frac{\pi(x)}{x}-U(L)
   &=\frac{R(x)}{xL}+\frac{b_\pi}{x}
     +\frac{1}{x}\int_A^x\frac{R(y)}{y\log^2y}\,dy
     +\frac{12!}{x}\int_A^x\frac{dy}{\log^{13}y},\\
 \frac{P(x)}{x^2}-M(L)
   &=\frac{R(x)}{xL}+\frac{b_P}{x^2}
     -\frac{1}{x^2}\int_A^x\frac{\log y-1}{\log^2y}R(y)\,dy
     +\frac{12!}{2^{12}x^2}\int_A^x\frac{y\,dy}{\log^{13}y},
\end{aligned}
\]
where \(b_\pi=\pi(A)-A U(\log A)-R(A)/\log A\) and \(b_P=P(A)-A^2 M(\log A)-A R(A)/\log A\). Thus the endpoint contribution \(R(x)/(xL)\) cancels in \(H(x)\). The rational anchor calculation checks \(|b_\pi|/A<10^{-6}\) from the reciprocal prime-count bounds and \(|b_P|/A^2<10^{-6}\) from the prime-sum bounds. For the latter, writing \(v=1/\log A\), the bounds for \(P(A)/A^2\) are \(v/2+v^2/4+v^3/4+av^4\) with \(a=3/20\) below and \(a=53/80\) above. [Axler, Chebyshev Proposition 1.1 and counting Theorems 1.3–1.4](https://arxiv.org/pdf/2203.05917#page=1), [Axler, prime-sum Theorems 1.1–1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

For the integral terms, differentiate \(y^\nu/\log^h y\). Since \(\log A>28\), whenever \(\nu>h/28\) this gives
\[
 \int_A^x\frac{y^{\nu-1}}{\log^h y}\,dy
 \le \frac{x^\nu}{(\nu-h/28)L^h}.
\]
When \(L\ge40\), both \((A/x)L^4\) and \((A/x)^2L^4\) decrease as functions of \(L\). Also \(A/e^{40}<10^{-5}\), as follows from \(e>2.718\). Hence the absolute errors in the two expansions after omitting \(R(x)/(xL)\) are bounded by
\[
\begin{aligned}
 E_\pi(L)&=10^{-11}(40/L)^4+\frac{c}{(1-5/28)L^5}
                  +\frac{12!}{(1-13/28)L^{13}},\\
 E_P(L)&=10^{-16}(40/L)^4+\frac{c}{(2-4/28)L^4}
                  +\frac{12!}{2^{12}(2-13/28)L^{13}}.
\end{aligned}
\]
This proves \(|H(x)-(U(L)-M(L))|<E_\pi(L)+E_P(L)\) and \(|P(x)/x^2-M(L)|<c/L^4+E_P(L)\) on the entire half-line \(L\ge40\).

## Rational certificate

Each enclosure uses monotonicity of the positive-coefficient polynomials \(U-M\) and \(M\) in \(1/L\), as well as decreasing error bounds. For the interval on \(\alpha\) it uses
\[
 (\alpha+1/(2B))^2=1+1/B-2P(B)/B^2+1/(4B^2).
\]
For the upper cut it uses \(q=p/B\), with \(1<q<10\) on both archived intervals from the mass inequalities \(P(B)<C(B)<P(10B)\). With \(\log p=L+\log q\), eight interval substitutions in
\[
 q^2\,\frac{2P(p)}{p^2}=1+1/B-\frac{2P(B)}{B^2}
\]
enclose \(q\) and then \(u\) through \((u+1/(2p))^2=2P(p)/p^2+1/(4p^2)\). The computations use \(1/p<1/B<10^{-17}\), integer square roots and rational bounds for the logarithm from its positive series and geometric tail. Comparing the interval for \(H\) from the exact rank identities with the analytic interval gives the following lower bounds on their positive separation. [Rational verifier](check_joint_moment.py), [logarithm bounds](../intervalos-entre-triplas/check_unit_increment.py), [certificate](joint-moment.json)

| \((n,k,w)\) | Closed interval for \(\log B\) | Excluding cut | Separation at least |
|---|---|---|---:|
| \((7,85,544)\) | \([40.6420995,40.6421505]\) | \(B\) | \(4.45687482\cdot 10^{-9}\) |
| \((7,85,544)\) | \([40.6421505,40.6422015]\) | \(p\) | \(3.10094942\cdot 10^{-9}\) |
| \((10,179,1650)\) | \([84.2661762,84.2661912]\) | \(B\) | \(3.909857\cdot 10^{-11}\) |

From the repository root, `python -B work/conjectura-nov29/raios-dos-postos/check_joint_moment.py` recalculates the enclosures and compares them with the saved certificate. Pass `--write` to regenerate it.
