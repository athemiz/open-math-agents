# A power saving for directions with bounded denominators

For a triangular nonprime prefix and its first upper prime crossing, use \(r,s\) as in the [four-index argument](SidonWindows.md). For any fixed height bound \(H\), the number of distinct observed pairs with \(r\le R\) and both reduced denominators at most \(H\) satisfies
\[
 O_H\!\left((\log R)^{9/10}(\log\log R)^{1/10}\right).
\]
With the prime cutoff \(p\le X\), replace \(\log R\) by \(\log\log X\). Repetitions of an identical pair are counted once.

The estimate admits a version with absolute constants. In a shell \(L\le\log r\le2L\), with \(L\) sufficiently large and integer \(1\le H\le L^{1/5}\), the number of pairs with both reduced denominators at most \(H\) is
\[
 O\!\left(H^5 L^{9/10}(\log L)^{1/10}\right).
\]
Thus a bound of \(L^\delta\) on each denominator for any fixed \(0\le\delta<1/50\) still allows only \(o(L)\) distinct directions in the shell.

## Four indices on the same rational grid

Fix reduced denominators \(q,h\le H\) for \(r,s\), respectively. Put \(D=\operatorname{lcm}(q^2,h)\le H^3\) and \(k=D(r^2-s)\). This is an integer. Set \(x_k=\exp(k/D-3/4)\), \(z_k=qr\), \(A=7/16\). The same expansion as before gives
\[
 z_k=q\left(x_k+A/x_k+O((1+\log x_k)/x_k^3)\right).
\]
The implied constant is absolute. On this shell \(x_k\asymp r\), and \(q\le L^{1/5}\), so every occupied \(k\) determines \(z_k\) uniquely and hence determines \(r,s\). All the \(k\)'s are in an interval of length \(O(DL)\).

Put \(W=\lfloor c(L/\log L)^{1/5}\rfloor\), with \(c>0\) a sufficiently small absolute constant to be chosen. Suppose four indices \(k,k+i,k+j,k+i+j\) are occupied within a single interval of \(W\) integers in this shell, where \(i,j>0\) and \(i=j\) is allowed. For \(u=e^{i/D},v=e^{j/D}\) the integer \(M=z_kz_{k+i+j}-z_{k+i}z_{k+j}\) would satisfy
\[
 |M-Aq^2(u-u^{-1})(v-v^{-1})|
 \ll q^2 e^{2W/D}(1+L+W)e^{-2L}.
\tag{1}
\]
Indeed the arguments of the four expansions are \(x_k,ux_k,vx_k,uvx_k\); each remainder inside parentheses is \(O((1+L+W)/x_k^3)\) and the largest leading argument is at most \(e^{2W/D}x_k\). In the product of the two-term models both the quadratic and reciprocal quadratic terms cancel exactly. In particular \(|M|\ll q^2e^{2W/D}+1\).

## Quantitative separation from an integer

Multiply the expression inside the absolute value in (1) by \(16 e^{-(i+j)/D}\). Up to an overall sign, the result is a linear form
\[
 \mathcal L=\sum_{\nu=0}^{t-1} c_\nu e^{b_\nu/D}.
\]
Here \(t\le5\), the distinct \(b_\nu\in[-4W,0]\) are integers, \(b_0=0,\ c_0=7q^2\). Combining equal exponents and removing zero coefficients leaves the pivot intact. All the \(c_\nu\) are integers with \(\log(2+\max|c_\nu|)\ll W+\log L\).

Choose a prime \(\ell\) between \(C_0(W+1)^5\) and \(2\lceil C_0(W+1)^5\rceil+2\) by Bertrand's postulate, with \(C_0\) a large absolute constant. For sufficiently large \(L\), this has \(\ell>D,7q^2,4W\); indeed \(D\le L^{3/5}\), while \(c\) is fixed and positive. Define
\[
 f(y)=\frac{(Dy)^{\ell-1}\prod_{\nu>0}(Dy-b_\nu)^\ell}{(\ell-1)!},
 \qquad F(y)=\sum_{n=0}^{t\ell-1}f^{(n)}(y).
\]
At each \(b_\nu/D\) expand the numerator in the increment in \(y\). All coefficients are integers, and the order of vanishing is at least \(\ell-1\). Derivatives of order \(n\ge\ell\) introduce the integer factor \(n!/(\ell-1)!\), divisible by \(\ell\). Thus \(F(b_\nu/D)\) is an integer divisible by \(\ell\) at every nonpivot node. At the pivot it is congruent to \(D^{\ell-1}\prod_{\nu>0}(-b_\nu)^\ell\) modulo \(\ell\). In particular \(\sum c_\nu F(b_\nu/D)\) is a nonzero integer.

Since \(F-F'=f\), for \(v_0=b_\nu/D\) one has
\[
 e^{v_0}F(0)-F(v_0)=\int_0^{v_0} e^{v_0-y}f(y)\,dy.
\]
In absolute value the integral is at most \((4W)^{t\ell}/(\ell-1)!\), using the negative segment, \(D\ge1\) and \(|Dy-b_\nu|\le4W\) there. Stirling's bound gives
\[
 \frac{(4W)^{t\ell}}{(\ell-1)!}
 \le \ell\left(\frac{e(4W)^5}{\ell}\right)^\ell .
\]
Choosing \(C_0\) large makes the sum of these errors weighted by \(|c_\nu|\) less than \(1/2\) for large \(L\), since \(W+\log L=o(\ell)\). Also
\[
 |F(0)|\le\frac{(t\ell-1)!}{(\ell-1)!}(D+4W)^{t\ell-1}
 \le \exp(C(W+1)^5\log L).
\]
The first bound follows by summing absolute coefficients of the numerator and using \(n!\le(t\ell-1)!\). Its integral separation from the nonzero integer now gives \(|F(0)\mathcal L|\ge1/2\). As \(16e^{-(i+j)/D}\le16\), the gap on the left of (1) is at least \(\exp(-C'(W+1)^5\log L)\), with an absolute constant. These constants are independent of \(c\le1\); only the starting shell may depend on its fixed choice.

Choose \(c\) small enough that this lower bound exceeds \(e^{-L}\) throughout large shells. The right side of (1) is \(e^{-2L+o(L)}\). This rules out all the proposed patterns in those windows.

## Counting the remaining directions

In a window of \(W\) consecutive indices every positive difference occurs at most once among the occupied pairs of indices, by the four-index argument. Hence each window contains \(O(\sqrt W)\) occupied indices, including a final partial window. For the fixed \(q,h\) this gives \(O(DL/\sqrt W+\sqrt W)=O(DL/\sqrt W)\) pairs. Summing \(D\le q^2h\) over \(q,h\le H\) gives \(O(H^5L/\sqrt W)\), as asserted. For fixed \(H\), add the estimates on dyadic shells in \(\log r\), absorbing the bounded beginning. Finally \(r^2\sim\log p\) at the first crossings. [Cutoff expansion](FullExpansion.md) · [Finite arithmetic checks of the Hermite construction](check_hermite_windows.py)
