# The span needed for three noncollinear triangular nonprime sums

Let \(B_0<B_1<B_2\) be positive nonprimes, let \(C(B_i)=T(t_i)\) with nonnegative integral \(t_i\), and put \(j_i=B_i-\pi(B_i)\). Write \(H=B_2-B_0\), \(J=j_2-j_0\), \(d=\gcd(J,t_2-t_0)\), and \(L=\log B_0\). For any fixed \(\epsilon>0\) and all sufficiently large \(B_0\), the condition
\[
 H^3\le (8/5-\epsilon)\,d B_0 L                                      \tag{1}
\]
forces the three points \((j_i,t_i)\) to be collinear. This conclusion holds simultaneously at every triangular nonprime sum between the outer cuts. In (1), any intermediate triangular sum therefore requires the prime-density bounds
\[
 \frac{1/2-o(1)}{L}\le\frac{\pi(B_2)-\pi(B_0)}{H}
 \le\frac{2+o(1)}{\sqrt{L\log L}}.
\]
The constant in (1) is a sufficient threshold from the argument. Its optimal value is unknown. [Exact interpolation, determinant test and density bounds](PrimeCountsBetweenUnrestrictedHits.md)

## A bound uniform in the total number of primes

Use the notation of the exact interpolation: \(M\) is the sum of the two normalized, weighted outer prime-distance expressions, \(Q=\pi(B_2)-\pi(B_0)\), and \(D=(t_2-t_0)^2-J^2\). For \(H\to\infty\), uniformly in the cut locations and intermediate split,
\[
 0\le M\le (2+o(1))\frac{H^2}{\log H}.                              \tag{2}
\]
Indeed \(y=Q\log H/H\le2\) by Brun–Titchmarsh, and \(J/H=1+o(1)\). If \(y\to0\), use \(M\le2JQ\). On any subsequence on which \(y\) tends to a positive limit, \(\log Q/\log H\to1\). The lower bound for the inward prime distances in the complementary identity gives
\[
 M\le 2JQ-\tfrac12 Q^2(\log Q+\log\log Q-O(1))
   \le \bigl(2y-y^2/2+o(1)\bigr)H^2/\log H.
\]
The quadratic has maximum 2 on \([0,2]\). Compactness of the interval gives (2) for all sequences, including those on which \(Q\) is bounded. [Prime-distance lower bound](PrimeCountsBetweenUnrestrictedHits.md) · [Montgomery and Vaughan, The large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

## Applying integrality

Put \(x_i=j_i-j_{i-1}\) and \(h=x_1(t_2-t_0)-J(t_1-t_0)\). The determinant is divisible by \(d\). Exact interpolation and the difference of two triangles give
\[
 4(2t_0+1)|h|\le J|M-D|.                                             \tag{3}
\]
Here \(x_1 x_2\le J^2/4\), and both the interpolated index and the true intermediate index are at least \(t_0\). The bound (1) implies \(H^2=O(B_0 L)\) because \(d\le J\le H\). Throughout this range the error \(O(H/B_0)\) in the ratio of the outer means is \(o(L^{-2})\), so the ratio yields \(D=(1/L+O(1/L^2))J^2\) and \(t_0\sim B_0\).

For bounded \(H\), (3), \(M\le2JQ\) and \(d\ge1\) give \(h=0\) directly. For unbounded \(H<B_0^{1/3}\), (2) implies \(J|M-D|=O(H^3/\log H+H^3/L)=o(B_0)\), so again \(h=0\). For \(H\ge B_0^{1/3}\), \(\log H\ge L/3\), (2) gives \(M\le(6+o(1))H^2/L\), and \(D=(1+o(1))H^2/L\) since \(J/H\to1\). Thus \(|M-D|\le(5+o(1))H^2/L\). If \(h\ne0\), (3) requires
\[
 (8-o(1))dB_0\le (5+o(1))H^3/L,
\]
contradicting (1). With \(h=0\), the bilateral distance estimates apply directly and give the asserted density band. This proof uses only the three triangular nonprime sums. [Lean proof of the finite determinant bound](DeterminanteDoIndiceInferior.lean)

## The sign at widely separated cuts

For large \(X\), there is an absolute \(c>0\) with the following property. Let \(X\le B_0<B_1<B_2\le 2X\) be nonprime cutoffs and set \(E=(\log X)^{3/5}/(\log\log X)^{1/5}\). Whenever
\[
 (B_1-B_0)(B_2-B_1)\ge X^2 e^{-cE},
\]
the real index \(\rho(B_1)=T^{-1}(C(B_1))\) lies strictly **above** the chord of the two outer real indices in the nonprime count. Integrality is unnecessary. In particular the signed determinant of three integral triangular nonprime sums has negative sign in this regime.

For a proof take \(\eta(x)=1-1/\log x\), \(u(x)=\int_3^x\eta(v)\,dv\), \(V(x)=\int_3^x v\eta(v)\,dv\), and define the smooth curve by \(f(u(x))=T^{-1}(V(x))\). Write \(z=f(u(x))+1/2\). Direct differentiation gives
\[
 f'(u(x))=x/z,\qquad
 f''(u(x))=\frac{z^2-x^2\eta(x)}{\eta(x)z^3}
          =-\frac{1+o(1)}{2x(\log x)^2}.
\]
Indeed \(z^2=2V(x)+1/4\), and integration by parts gives \(z^2-x^2\eta(x)=O(1)-\int_3^x v/(\log v)^2\,dv\sim-x^2/(2\log^2 x)\). For \(x\) comparable to \(X\), \(f'\) is bounded and \(-f''\gg1/(X\log^2 X)\).

The unconditional prime number theorem with the Vinogradov–Korobov remainder gives \(j(B)-u(B)=O(Xe^{-c_0E})\). Partial summation gives \(C(B)-V(B)=O(X^2e^{-c_0E})\) for a possibly smaller \(c_0>0\), absorbing the linear term of \(T(B)\). Hence \(\rho(B)=f(j(B))+O(Xe^{-c_0E})\), uniformly on the dyadic block. For example, the partial-summation error for cutoffs below \(\sqrt X\) is negligible, and on \([\sqrt X,2X]\) the error exponent is comparable with \(E\). The preimages of the \(j(B)\) under \(u\) are comparable to \(X\). [Axler, equations (1.2) and (1.9)](https://math.colgate.edu/~integers/s52/s52.pdf)

Strong concavity places the smooth midpoint value above the chord by at least a constant times \((j_1-j_0)(j_2-j_1)/(X\log^2 X)\). This follows by subtracting a quadratic with constant second derivative before applying concavity. Each nonprime-index increment is at least one third of its cutoff span, by the even integers and the nonprime terminal cutoff. The stated product condition with \(0<c<c_0\) makes this positive difference larger than the three endpoint errors.

## A power bound uniform over all interior cuts

In fact, for fixed \(\delta>0\) and sufficiently large \(X\), **an outer span \(H\ge X^{17/30+\delta}\) in \([X,2X]\) ensures that every interior nonprime cutoff is strictly above the chord**. One piece may consist of a single nonprime step. For integral anchors this and (1) confine any *positive* determinant to the intervening scales.

Write \(L_X=\log X\) and, reducing \(\delta\) if necessary, assume \(\delta<1/10\). Anchor the smooth model to the actual left endpoint:
\[
 U(x)=j_0+\int_{B_0}^x\eta(v)\,dv,\qquad
 V_0(x)=C(B_0)+\int_{B_0}^x v\eta(v)\,dv,\qquad
 f_0(U(x))=T^{-1}(V_0(x)).
\]
Uniformly in all initial pieces ending at \(x\in[B_0,B_2]\), for each fixed \(A>0\),
\[
 |j(x)-U(x)|=o(H/L_X^A),\qquad |C(x)-V_0(x)|=o(XH/L_X^A).
\]
Here the cutoffs in the sums are integers, or use the last integer before a real argument. To prove the first estimate, partition into complete cells of integer length \(Y=\lfloor X^{17/30+\delta/2}\rfloor\) and one final remainder. The count of primes in a complete cell starting at \(x'\) is \(Y/\log x'+O_\delta(Y\exp(-cL_X^{1/4}))\), by Corollary 1.3 with exponent margin \(\delta/3\). Replacing its main term by the integral of \(1/\log v\) costs \(O(Y^2/(XL_X^2))\) per cell. The error from the final remainder is \(O(Y)\). Each contribution after summation is \(o(H/L_X^A)\). The second estimate follows by partial summation of this anchored count bound with weight \(v\). [Guth and Maynard, Corollary 1.3](https://arxiv.org/html/2405.20552v2#S1)

Let \(b_i\) be the \(i\)-th nonprime and \(\rho_i=T^{-1}(C(b_i))\). Consecutive nonprimes at these heights are at most two apart and \(\rho_i\asymp X\). The single step in the triangular inverse satisfies
\[
 \sigma_i=\rho_i-\rho_{i-1}=\frac{2b_i}{\rho_i+\rho_{i-1}+1}
          = f_0'(i)+o\bigl(H/(XL_X^2)\bigr)
\]
uniformly for \(j_0<i\le j_2\). Indeed \(\sigma_i=O(1)\), \(U^{-1}(i)=b_i+o(H/L_X^A)\), and \(\rho_i-f_0(i)=o(H/L_X^A)\) from the anchored estimates, the bounded derivative of \(f_0\), and \(\rho_i\asymp X\). Insert these in the displayed fraction and use \(f_0'(i)=U^{-1}(i)/(f_0(i)+1/2)\).

For \(z_0^2=2V_0(x)+1/4\), the initial curvature numerator is
\[
 z_0(B_0)^2-B_0^2\eta(B_0)=-(1/2+o(1))B_0^2/(\log B_0)^2
\]
by the two-term prime-sum expansion. Its change from \(B_0\) to \(x\) is \(-\int_{B_0}^x v/(\log v)^2\,dv\). Thus \(-f_0''\gg1/(XL_X^2)\) across the relevant indices; the model may be continued slightly beyond \(2X\) for the inversion. In the first and second segments the mean **integer positions** of the slopes differ by exactly \(J/2\), irrespective of the split. Averaging the curvature inequality over all cross-segment pairs shows that the first mean of \(f_0'\) exceeds the second by \(\gg J/(XL_X^2)\). The approximation of the individual slopes preserves the sign because \(J\gg H\). The two means of the true slopes are the left and right secant slopes. This proves strict concavity in the stated chord comparison.

## All recorded integral cutoffs

The continuous search through 36 trillion lower cutoffs contains 21 positive triangular nonprime sums. Across **all 1,330 triples**, the signed determinant \(h=x_1(t_2-t_0)-J(t_1-t_0)\) was negative. The smallest nonzero \(|h|/d\) was 10 at cutoffs 1, 9 and 34. All triples satisfied (3) and the exact interpolation identity. All 1,140 triples with first cutoff at least four also satisfied the bilateral wheel bound. None of the recorded outer pairs with first cutoff at least four met the sufficient finite collinearity test. These observations check the signs and constants on actual integral inputs. The sign at all possible triples outside the large-span theorem remains unknown. [Exact verifier](check_triangular_cut_determinants.py) · [Computed counts and witness](triangular_cut_determinants.json) · [Recorded cutoffs](cobertura_36t.json) · [Independent prime counts](alturas_lineares_dos_prefixos.json)
