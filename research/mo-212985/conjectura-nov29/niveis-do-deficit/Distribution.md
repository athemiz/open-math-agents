# Fractional ranks at the integer deficit levels

Let \(x_k\) be the unique real triangular index where \(x_k-U(x_k)=k\), and put \(W_k=V(x_k)\). At these levels the fractional triangular and nonprime ranks already agree exactly. Take all integer \(k\) with \(X\le x_k<2X\), and write \(L=\log X,\ Z=L^{3/5}(\log L)^{-1/5}\). On this sample the two-dimensional discrepancy of
\[
                        (\{x_k\},\{W_k\})
\]
is \(O(\exp(-c Z))\) for an absolute \(c>0\). Thus in squares of side \(\exp(-cZ/4)\) the frequencies are asymptotic to the areas, uniformly in their location. The points at the exact corner \((0,0)\) are the triples. Near that corner there are many strictly nonintegral points even after selecting only integer deficit levels. [Exact meaning of the two coordinates](IntegerLevels.md)

## Smooth rates on the selected levels

For \(x=e^w\) let \(I(z)=\int_2^z u\,du/\log u\), and take the large solutions \(b_0^2-2I(b_0)=x^2,\ 2I(p_0)=x^2\). Write \(u=x/b_0,\ v=x/p_0\). The genuine rank derivatives are \((x+1/2)/B(x)\) and \((x+1/2)/p(x)\) off the discrete interpolation vertices. Uniformly for \(X/2<x<3X\), they differ from \(u(w),v(w)\), respectively, by \(O(e^{-c_0Z})\). Indeed partial summation of the prime number theorem with remainder gives \(P(y)=I(y)+O(y^2 e^{-c_1Z})\) on the relevant bands \(y\asymp X\) and \(y\asymp X\sqrt L\). In the two inverse equations the loss from dividing by the smooth derivatives \(2y(1-1/\log y)\) and \(2y/\log y\) is at most logarithmic; the single-summand ambiguity at the true cutoffs also fits the bound. The constants can be decreased at each step. [Bellotti, estimate following Theorem 1.3](https://arxiv.org/html/2306.10680) · [Rank derivative formulas](../../DiscrepancyAtTriangularIndices.md)

Extend \(x_k=D^{-1}(k)\) and \(W_k=V(x_k)\) to real \(k\). Since \(1-u\sim1/(2w)\), their derivatives differ by \(O(e^{-c_2Z})\) from
\[
 F(w)=1/(1-u(w)),\qquad G(w)=v(w)/(1-u(w)).
\]
For these smooth functions,
\[
 F=2w+c_3+O(w^{-1}),\quad F'=2+O(w^{-2}),\quad F''=O(w^{-3}),\qquad
 G^{(r)}=(2\sqrt w)^{(r)}+O((\log w)w^{-1/2-r}) \quad(0\le r\le2).
\]
To obtain the expansions set \(J(y)=2e^{-2y}I(e^y)\). Integration by parts gives \(J=y^{-1}+(2y^2)^{-1}+(2y^3)^{-1}+O(y^{-4})\) and the expansion to any fixed order. The identity \(J'=2/y-2J\) gives the differentiated expansions by taking extra terms first. For the lower equation use \(w=y+\tfrac12\log(1-J(y)),\ u=\sqrt{1-J(y)}\), so \(y=w+O(1/w)\) and inverse differentiation preserves the error orders. For the upper equation use \(w=y+\tfrac12\log J(y),\ v=\sqrt{J(y)}\), where \(y=w+\tfrac12\log w+O(\log w/w)\). The bounds follow by implicit differentiation with these identities. In particular \(G'\asymp L^{-1/2}\) and \((F'/G')'\asymp L^{-1/2}\), uniformly and with positive sign on the band.

## Averaging the exponential sums

Take integers \(d,e\) with \(0<\max(|d|,|e|)\le H\). A geometric progression will approximate the phase \(d x_k+eW_k\) with step \(f(w)=dF(w)+eG(w)\). On \(w\in[\log X,\log(2X)]\), the set \(\|f(w)\|\le\delta\) is contained in \(O(H+1)\) intervals of total length \(O((L+H)\sqrt\delta)\) for sufficiently small \(0<\delta<L^{-4}\). For \(d\ne0\), the portion where \(|e+dF'/G'|\le\sqrt{\delta L}\) is one interval of length \(O(L\sqrt\delta)\). Elsewhere \(f\) is monotone on each of at most two intervals and \(|f'|\gg\sqrt\delta\). Its range has length \(O(H)\), by the bounds on \(F',G'\). Summing the lengths over the integers in that range proves the estimate. For \(d=0\), it follows directly from \(G'\asymp L^{-1/2}\).

There are \(\asymp X/L\) levels on the band, and \(dk/dw=e^wD'(e^w)\asymp X/L\). Split the levels into consecutive blocks of \(N\) terms. On a block starting at \(k_0\), the variation of \(w=\log x_k\) is \(O(NL/X)\). Thus the phase change differs from \((k-k_0)f(\log x_{k_0})\) by \(O(HN e^{-c_2Z}+HN^2L/X)\). In a block starting outside the exceptional set the approximating exponential sum has absolute value \(O(1/\delta)\). The exceptional blocks have relative size \(O((L+H)\sqrt\delta+(H+1)NL/X)\), by the interval count and the change from \(w\) to \(k\). Consequently the normalized exponential sums have absolute value at most a constant times
\[
 HN e^{-c_2 Z}+HN^2L/X+1/(N\delta)+(L+H)\sqrt\delta+(H+1)NL/X .
\]
Choose \(H=\lfloor e^{aZ}\rfloor,\ \delta=e^{-8aZ},\ N=\lceil e^{12aZ}\rceil\) with \(0<a<c_2/16\). Each term is \(O(e^{-2aZ})\). The two-dimensional Erdős–Turán–Koksma inequality adds \(O(1/H)\) and a factor \(O((1+\log H)^2)\) on the sums. Decreasing the absolute constant in the exponent proves the stated discrepancy bound. This precision gives no upper bound below one for the number of exact corner points.
