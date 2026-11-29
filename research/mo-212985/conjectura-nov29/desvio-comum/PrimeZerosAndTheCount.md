# A fixed power for all three-way coincidences

Let \(N(X)\) count primes \(X\le p<2X\) for which \(P(p)\) is both triangular and a positive nonprime prefix sum. The following argument gives
\[
                  N(X)\ll X^{11/18}(\log X)^C
\]
with some absolute constant \(C\). It counts **all** such primes. The argument combines the Riemann hypothesis with a count of rational points near a plane curve. Its prime-number input is Alpöge's theorem for Mathlib's statement of the Riemann hypothesis. The Lean FRO and the Mathlib Initiative verified that theorem; the deductions for this intersection below are mathematical arguments given here. [Lean FRO and Mathlib Initiative, 21 November 2026](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Andrew Sutherland's independent verification records](https://math.mit.edu/~drew/grh/)

Write \(L=\log X\), \(I(x)=\int_2^x y/\log y\,dy\), \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\ \mathrm{prime}}q\), and \(C(B)=T(B)-P(B)\). When there is a hit, \(t\), the upper prime \(p\), and the last nonprime \(B\) are unique for its value. Define, on a slightly enlarged octave, the smooth rates \(S(w)=x/\sqrt{2I(x)}\), \(f(S(w))=x/b_0(x)\), where \(w=\log x\), with \(T(b_0)-I(b_0)=I(x)\). The derivative bounds are \(dS/d\log x\asymp L^{-1/2}\), \(f'=1+O(1/L)\) and \(-f''\asymp L^{-3/2}\). [Proof of the smooth derivative bounds](../../ThreeWayCurvatureBound.md)

## Prime sums and short intervals

By the truncated explicit formula with height comparable to \(x\), the Riemann hypothesis implies \(\psi(x)=x+O(\sqrt{x}\log^2 x)\): each zero has real part \(1/2\) and \(\sum_{|\Im\rho|\le x}|\rho|^{-1}\ll\log^2x\) by the Riemann–von Mangoldt zero count. The endpoint convention costs \(O(\log x)\). Removing prime powers and applying partial summation to \(\vartheta(x)\) gives \(P(x)=I(x)+O(x^{3/2}\log^C x)\). In particular the two true rates \(p/\sqrt{2P(p)+1/4},p/B\) are within \(\epsilon=X^{-1/2}L^C\) of \(S,f(S)\) at any exact hit. [Kedlaya, von Mangoldt's formula](https://kskedlaya.org/18.785/von-mangoldt.pdf) · [Verification of the zero statement](https://math.mit.edu/~drew/grh/)

We also need ordinary prime density on most cells of a geometric mesh of width \(Y\asymp X^{1/4}\). A cell is bad if its Mangoldt sum differs from its length by more than its length times \(L^{-12}\). One can choose an offset of the mesh for which there are \(O((X/Y^2)L^C)\) bad cells. Here is a proof of the measure bound behind this choice. For the interval from \(x\) to \(x(1+1/\tau)\) put \(\tau\asymp X/Y\). Subtract the two truncated explicit formulas at height \(T_0\asymp\tau L^{20}\), away from zeros. The deterministic errors are \(O(YL^{-16}+\log X)\) uniformly in the octave. The remaining discrepancy divided by \(\sqrt x\) is a sum of \(c_\rho x^{i\Im\rho}\) with \(|c_\rho|\ll\min(\tau^{-1},|\rho|^{-1})\). The zero count in a unit interval at height \(t\) is \(O(\log(2+|t|))\). Majorize the log-interval by a smooth nonnegative bump, integrate the square, and use \(2|ab|\le|a|^2+|b|^2\) with the bound \(O((1+|u|)^{-2})\) on its Fourier transform. The integral in \(d\log x\) is
\[
  \ll \log(2T_0)\sum_{|\Im\rho|\le T_0}|c_\rho|^2\ll L^2/\tau.
\]
Consequently the measure of bad starts in \(dx\) is \(O((X/Y)L^C)\). Averaging an offset in one log-cell divides this bound by \(\asymp Y\) when counting mesh starts. A fixed enlargement accommodates cells crossing the octave boundaries.

## Small gaps

Group consecutive hits in the octave by \(H\le p'-p<2H\) with dyadic \(H\). The starts of each group are \(H\)-separated. For any two hits in this range let \(k=\pi(p')-\pi(p)\), \(h=t'-t\), and \(a=j'-j\), where \(j=B-\pi(B)\). The exact secant estimates give
\[
 |h/k-S(\log p)|+|a/k-f(S(\log p))|
             \ll (X^{-1/2}+H/X)L^C .                              \tag{1}
\]
Here and below \(S(\log p)\) denotes the rate evaluated at argument \(p\). The secant identities follow by summing the \(k\) intervening primes and dividing the same increment by the mean triangular and nonprime summands. In particular \(1\le k\le 2H\). [Exact secants at genuine coincidences](../../ThreeWayCurvatureBound.md)

For \(H\le X^{11/36}\), (1) also bounds \(|a/k-f(h/k)|\) by \(X^{-1/2}L^C\). To use Huang's Theorem 4 uniformly, center the horizontal coordinate of \(h/k\) by subtracting the integer \(\lfloor S(\log X)\rfloor\), and multiply \(f\) by the integer \(\lceil L^{3/2}\rceil\), with a sign change if desired. Its curvature is then bounded above and below in magnitude by fixed positive constants. Extend the function to a fixed interval containing the translated octave by endpoint-matched quadratics. The rational numerator remains integral after the vertical scaling. Apply Huang with denominator bound \(2H\) and tolerance \(HX^{-1/2}L^C\), which is less than \(1/2\) for large \(X\). The count of possible \((h,k)\) is
\[
 \ll L^C\left(H^3 X^{-1/2}+H^{4/3}\right).
\]
The middle error term in Huang is bounded by \(L^C\) times the geometric mean of \(H^3X^{-1/2}L^C\) and \(H\). The finitely small denominator ranges also satisfy the displayed bound. For each rational \(h/k\), (1) and monotonicity confine the possible \(p\)'s to a single interval of length \(O(X^{1/2}L^C)\). Their spacing therefore gives at most \(O(L^C(H^2+X^{1/2}H^{1/3}))\) starts in the group. At \(H\le X^{11/36}\) both powers are at most \(X^{11/18}\). [Huang, Theorem 4](https://arxiv.org/pdf/1403.7388#page=6)

## Intermediate and large gaps

At \(H\ge W=X^{7/18}\), the spacing alone gives \(O(1+X/W)\). In the remaining range \(X^{11/36}\le H\le W\), take blocks of width \(W\). Since \(W^5L^3/X^2=o(1)\), the integer triples of prime rank, triangular rank and nonprime rank in each block lie in one plane. Collinear blocks contribute \(O(X/W+(X/Y^2)(1+W/H)L^C)\): any block meeting a bad cell is charged to that cell, and in each other block there are at most two \(H\)-separated starts. Indeed \(Y/H\) is smaller than every negative fixed power of \(L\); the regular cells give the prime averages to relative precision \(O(L^{-4})\) in every gap of span at least \(H\). Three collinear starts would force the square of their common slope to be simultaneously \(\log p+o(1)\) and \(\log p-1/2+o(1)\). The marked term has exponent at most \(1/2+7/18-11/36=7/12<11/18\). [Collinear argument](../../ThreeWayCurvatureBound.md)

For noncollinear blocks set \(R\asymp W^3L^2/X=X^{1/6}L^{O(1)}\). The integral-plane area bound and Huang's estimate for near-stationary normals yield the following total per gap group:
\[
 \ll L^C\left\{\frac{X}{W}
    \left(\epsilon R^3+\sqrt{\epsilon}\,R^{4/3}\right)+R^3\right\}.
\]
The proof of the normal estimate requires \(R^{5/3}\epsilon=o(1)\), which holds here since \(5/18<1/2\). Its secant error \(WL^{3/2}/X\) is absorbed in \(\epsilon=X^{-1/2}L^C\). At our width \(\epsilon R^3=L^{O(1)}\), \(\sqrt\epsilon\,R^{4/3}=X^{-1/36}L^{O(1)}\), and \(R^3=X^{1/2}L^{O(1)}\). This gives the claimed estimate on summing \(O(\log X)\) gap groups. [Proof of the weighted plane count](../somas-reais/StationaryNormals.md)

Since \(P(p)\asymp X^2/\log X\) on this octave, the argument also gives convergence of the sum of \(Y^{-\sigma}\) over the common values \(Y\) for every \(\sigma>11/36\). Neither the count nor its convergence consequence excludes an isolated second hit.
