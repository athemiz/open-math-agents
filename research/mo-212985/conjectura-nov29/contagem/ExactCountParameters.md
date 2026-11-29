# An exponent of 77/129 for exact coincidences

Let \(N(X)\) count primes \(p\in[X,2X)\) whose prime prefix sum is both triangular and a positive nonprime prefix sum. The argument with low zeta zeros gives
\[
                         N(X)\ll X^{77/129}(\log X)^C .
\]
This is a change of parameters in the proof for exact coincidences. The theorem about discrepancies as large as \(X^{3/5}\) retains exponent \(3/5\). [Proof using low zeros](BelowThreeFifths.md) · [Near-coincidence theorem](../desvio-comum/NearTriples.md)

Write \(L=\log X\). Use powers with common denominator 258:
\[
 W=X^{104/258},\quad H_0=X^{77/258},\quad
 Y=H_0 L^{-50},\quad \eta=X^{-25/258},\quad \delta=X^{-0.035},
 \quad T_0=X^{43/258}L^{-B},\quad \epsilon=X^{-137/258}L^{C_2}.
\]
Here \(B\) is a sufficiently large fixed constant. The third-derivative perturbation is bounded by \(X^{-1/2}T_0^3\) times a fixed power of \(L\). Choosing \(B\) after that power is known preserves the uniform curvature and Lipschitz bounds. The logarithmic losses in the tail estimate are then absorbed in a fixed \(C_2\).

For smaller gaps use the pointwise regular mesh through \(H=X^{0.096}\); its largest power is \(0.596\). Use the mesh of width \(X^{0.32}\) from there through \(X^{0.25}\). Its bound has exponent at most \(\max(0.32+0.25,\,0.36+0.32-0.096)=0.584\). The last mesh through \(H_0\) has width \(Y\). Its terms \(YH,H^2\) cost at most \(X^{154/258}\), and its irregular cells cost at most \(X^{1-2(77/258)}(1+X^{77/258-0.25})L^C\), of strictly smaller power.

The following checks give the largest powers on the critical range. Discarding low-zero tail exceptions at the two cutoffs costs \(X^{(258-77-43+16)/258}L^C\) since the pointwise improvement is \(X^{-8/258}\) and the estimate uses its square. The integral tail error has a larger saving \(T_0^{-1/2}\). Weighted deletion costs \(X^{(258-154+50)/258}L^C\). Marking the auxiliary irregular blocks costs \(X^{1+(104-231)/258+0.070}L^C\), whose exponent is below \(0.578\). The determinant is \(O(X^{5(104/258)-2-0.035}L^C)=o(1)\). The first-derivative perturbation of the approximant is \(O(X^{-1/3}L^C)\), absorbed by the mesh error floor \(X^{-1/4}\).

The normal cap is \(K=X^{54/258}L^{O(1)}\). Spacing costs \(X^{154/258}L^C\). The near-tangent main term has numerator \(154-137-25+162=154\); its second term has numerator \(154-137/2+54(1+\xi)<154\) for any fixed \(0<\xi<29/108\). Rounding contributes \((\eta^2 K^3+K^{1+\xi})L^C\). The largest transverse term is \(\delta K^3 L^C\), of exponent \(162/258-0.035<0.593\); the other term has exponent \((54(1+\xi)+25)/258\). This accounts for all terms in the original summation. The dyadic gap groups add a logarithm.

In the scale of the common value \(y\), the number of hits up to \(V\ge3\) is consequently \(O(V^{77/258}(\log V)^{C'})\). Indeed \(P(p)\asymp p^2/\log p\) bounds the contributing primes by \(O(\sqrt{V\log V})\), and the prime-band bounds form a geometric sum. In particular \(\sum_y y^{-s}\) converges for every real \(s>77/258\). A single further common value is compatible with both conclusions.
