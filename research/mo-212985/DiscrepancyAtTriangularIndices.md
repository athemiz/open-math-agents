# Approximating both prefix sums at triangular indices

Order the positive primes and the positive nonprimes increasingly. In each sequence, linearly interpolate its partial sums in the number of terms, with sum zero at count zero. Write \(V(t)\) and \(U(t)\) for the real counts at which the prime and nonprime sums, respectively, reach \(T(t)=t(t+1)/2\).

Fix \(0<c_1<c_2\). For integral \(c_1X\le t<c_2 X\), the discrepancy of \((\{U(t)\},\{V(t)\})\) in axis-parallel rectangles of the unit square is \(O_A((\log X)^{-A})\) for every fixed \(A>0\). Here discrepancy is the largest absolute difference between the observed proportion of indices and the area of a rectangle.

## Smooth estimates for the steps

Put \(I(x)=\int_2^x y/\log y\,dy\). The prime number theorem with its classical remainder, followed by partial summation, gives \(P(x)=I(x)+O_K(x^2/(\log x)^K)\) for every fixed \(K\). The stronger estimates for prime counting from explicit zero-free regions also suffice. [Mossinghoff, Trudgian and Yang](https://doi.org/10.1007/s40993-023-00498-y)

Write \(w=\log t\). Choose the large positive solutions \(b_0,p_0\) of \(b_0^2-2I(b_0)=t^2\) and \(2I(p_0)=t^2\). Put \(u(w)=t/b_0\), \(v(w)=t/p_0\). Then almost everywhere on the given interval,

\[
 U'(t)=u(\log t)+O_K((\log X)^{-K}),\qquad
 V'(t)=v(\log t)+O_K((\log X)^{-K}).
\]

Indeed, on each segment the true derivatives are \((t+1/2)/b\) and \((t+1/2)/p\), where \(b,p\) are the last integer terms at the upper ends of the respective segments. The bracket inequalities give \(b^2-2P(b)=t^2+O(t+b)\) and \(2P(p)=t^2+O(t+p)\). Here \(b\sim t\) and \(p\sim t\sqrt{\log t}\). The mean value theorem for the smooth defining equations, using \(I'(x)=x/\log x\), loses at most a fixed power of the logarithm, absorbed by taking a stronger prime-sum estimate.

The smooth rates satisfy

\[
 u'\sim (2w^2)^{-1},\quad u''\sim-w^{-3},\quad
 v'\sim-(2w^{3/2})^{-1},\quad v''\sim3/(4w^{5/2}),\quad
 (u'/v')'\sim 1/(2w^{3/2}).
\]

For details set \(J(y)=2e^{-2y}I(e^y)\). Integration by parts to any fixed order gives the expansion starting \(1/y+1/(2y^2)+1/(2y^3)+3/(4y^4)\). The exact identity \(J'=2/y-2J\) gives \(J'\sim-1/y^2\) and \(J''\sim2/y^3\). For \(u\), substitute \(w=y+\log(1-J)/2\), \(u=\sqrt{1-J}\). For \(v\), substitute \(w=y+\log J/2\), \(v=\sqrt J\). Differentiation gives the displayed estimates.

## Exponential sums

Put \(L=\log X\). For integers \(d,e\), not both zero and of absolute value at most \(H\), let \(f(w)=d u(w)+e v(w)\). For \(0<\delta<L^{-4}\), the set where \(f\) is within \(\delta\) of an integer lies in \(O(H+1)\) intervals of total length \(O((L^3+H)\sqrt\delta)\) in the given \(w\)-range. When \(d\ne0\), the interval where \(|e+d u'/v'|\le L^{3/2}\sqrt\delta\) has length \(O(L^3\sqrt\delta)\) by the lower bound on \((u'/v')'\). On either side \(f\) is monotone with \(|f'|\gg\sqrt\delta\) and meets only \(O(H+1)\) candidate integers. When \(d=0\), the bound follows from \(|f'|\gg L^{-3/2}\).

Divide the indices into blocks of \(N\) consecutive terms. On the block starting at \(t_0\), after subtracting the initial phase, \(dU(t)+eV(t)\) differs from an arithmetic progression of step \(f(\log t_0)\) by \(O_K(HN L^{-K}+HN^2/X)\), by integrating the derivative estimates. In a block whose step has distance greater than \(\delta\) from an integer, the geometric series of the linearized phase has modulus \(O(1/\delta)\). The other blocks cover \(O(X(L^3+H)\sqrt\delta+(H+1)N)\) terms. Consequently the exponential sum averaged over the interval has modulus

\[
 O_K\!\left(HN L^{-K}+HN^2/X+(N\delta)^{-1}
                +(L^3+H)\sqrt\delta+(H+1)N/X\right).
\]

Given any fixed desired saving \(L^{-A}\), first take \(H\) a sufficiently large fixed power of \(L\). Then take \(\delta\) a sufficiently small negative power of \(L\), \(N\) a sufficiently large power of \(L\), and finally \(K\) sufficiently large. The two-dimensional Erdős–Turán–Koksma inequality gives the discrepancy bound since its truncation costs \(O(1/H)\) and the sum of its frequency weights is \(O((1+\log H)^2)\).

## Primes with two small positive excesses

Let \(H_0\) grow, write \(L_0=\log H_0\), \(X=H_0/\sqrt{L_0}\), and take any fixed \(M>0\) and \(\eta=L_0^{-M}\). Use \(1.1X\le t<1.7X\). Select the rectangle

\[
 \eta/8<\{U(t)\}<\eta/4,\qquad
 \eta/(2\sqrt{L_0})<\{V(t)\}<3\eta/(4\sqrt{L_0}).
\]

Its area is \(\eta^2/(32\sqrt{L_0})\). The discrepancy bound at a sufficiently high fixed power gives \(\gg_M H_0\eta^2/L_0\) such indices. The lower integer prime and nonprime counts give sums \(P(q)\) and \(C(b)\). Their respective distances below \(T(t)\) are the fractional counts times the next terms, which are uniformly asymptotic to \(t\sqrt{L_0}\) and \(t\). Thus \(P(q)<C(b)<T(t)\), with both differences from \(P(q)\) positive and at most \(\eta t\) for all sufficiently large \(H_0\). Both are smaller than the respective last terms \(b,t\), so \(b,t\) are the first cutoffs reaching \(P(q)\). Distinct \(t\)'s give distinct \(q\)'s. All these primes lie in \([H_0,2H_0)\), since \(q\sim t\sqrt{L_0}\) uniformly. [Application to the first-power window](FirstPowerWindow.md)
