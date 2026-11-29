# Coefficients required for algebraic relations at either endpoint

Let \(P(n)\) be the sum of primes up to \(n\), \(C(n)=T(n)-P(n)\), and \(T(t)=t(t+1)/2\). There are absolute constants \(C_0,n_0>0\) with the following property. Let \(G\in\mathbb Z[X,Y,Z]\) be nonzero, of total degree \(d\ge1\), with largest coefficient in absolute value \(H\).

* If \(C(B)=T(t)\), \(j=B-\pi(B)\), \(B\ge n_0\), and \(G(B,t,j)=0\), then
  \[
  H\ \ge\ (\log B)\exp[-C_0d^2\log(2d)] .
  \]
* If \(P(p)=T(t)\), \(k=\pi(p)\), \(p\ge n_0\), and \(G(p,t,k)=0\), then
  \[
  H\ \ge\ \sqrt{\log p}\exp[-C_0d^2\log(2d)] .
  \]

These are simultaneous necessary conditions on a single triple coincidence. For each fixed degree the constants multiplying \(\log B\) and \(\sqrt{\log p}\) are positive. If \(d^2\log(2d)=o(\log\log B)\), the lower bound at the lower endpoint is \((\log B)^{1-o(1)}\). No assumption on any greatest common divisor or on the existence of a second nearby coincidence is needed. The conjecture itself imposes no additional polynomial \(G\) known to contradict these bounds.

At the upper endpoint the factor \(\sqrt{\log p}\) improves to \(\log p\) if the powers of the triangular index \(t\) in the top homogeneous part all have the same parity. This includes homogeneous relations that use \(t\) only through its square.

## Control of the order for a square root

Use the formal series \(A,V\) and their prime-sum approximations from the companion proof. Write \(w=\log n\). At the lower endpoint, the smooth coordinates for \((t/B,j/B)\) have formal expansions \((\sqrt{1-V},1-A)\) in \(z=1/w\). The positive branch is chosen. Let \(R(X,Y)\) be a nonzero integer polynomial of total degree \(\le d\). The product
\[
 R(T,1-A)R(-T,1-A)
\]
as a polynomial in independent indeterminates \(T,A\) is nonzero and even in \(T\). Replacing \(T^2\) by \(1-V\) gives a nonzero polynomial in \(A,V\) with degrees at most \(2d,d\), respectively. Remove its content and apply the modular order bound with bidegree \(2d\). Each of the two factors after formal substitution has nonnegative order, so the series \(R(\sqrt{1-V},1-A)\) has finite order \(m\le16d^2\). [Modular order bound and approximation estimates](ModularMultiplicityAtTheCutoff.md)

Its first nonzero coefficient has absolute value at least \(4^{-m}\). Indeed the coefficient of degree \(i\) in \(V^h\) has denominator dividing \(2^{i-h}\) for \(h\ge1\). The binomial coefficient \(\binom{1/2}{h}\) has denominator dividing \(2^{2h-1}\), by its expression up to sign as the \((h-1)\)-st Catalan number divided by \(2^{2h-1}\). Thus the coefficient of degree \(i\) in \(\sqrt{1-V}\) has denominator dividing \(4^i\). Products preserve this bound and \(1-A\) is integral.

Set \(M=\max(1,m)\) and truncate \(A,V\) through \(M\). On \(|z|\le1/[8(M+1)]\), the factorial coefficient bound gives \(|A_M|,|V_M|<1/4\). Both \(1-A_M\) and the analytic branch \(\sqrt{1-V_M}\) are bounded there by 2 in modulus. Cauchy's coefficient bound on \(R(\sqrt{1-V_M},1-A_M)\) bounds its tail after the leading term at \(z=1/w\) by
\[
 H\exp(C_1d^2\log(2d))w^{-m-1}
\]
for \(w\ge16(M+1)\). Replacing the truncated coordinates by the true ones incurs a further error of at most this size plus \(H\exp(C_1d^2\log(2d))e^{-c\sqrt w}\). For this, use the truncation estimate in the companion proof, the bounded derivative of the square root near 1, and the bound \(d(d+1)^2 2^{2d}H\) on each partial derivative of \(R\) for arguments of modulus at most 2. The identity \(2P(B)=B(B+1)-t(t+1)\) makes \(1-(t/B)^2\) differ from \(2P(B)/B^2\) by at most \(1/B\).

If \(H\exp(C_2d^2\log(2d))<w\) with \(C_2\) sufficiently large, all these errors total less than \(\tfrac12\,4^{-m}w^{-m}\). The factor \(4^m\) is absorbed in the difference of the constants. For the exponential term, \(m\log w=O((\log w)^2)\) is negligible compared to \(\sqrt w\). It follows that
\[
 |R(t/B,j/B)|\ge\tfrac12\,4^{-m}w^{-m}.
\]
Apply this to the top homogeneous part of \(G\) evaluated at \((1,t/B,j/B)\). It is nonzero as a polynomial in the last two coordinates, because the first exponent is determined by the other two at a fixed total degree. The remaining terms of \(B^{-d}G(B,t,j)\) sum in absolute value to \(O((d+1)^3H/B)\). This is smaller than the last lower bound after increasing \(n_0\), so \(G(B,t,j)\ne0\). The contrapositive proves the first assertion.

## The upper prime prefix

At \(n=p\), set \(\alpha=k/p,\ \beta=(t/p)^2\). These differ from the two normalized prime quantities by at most \(1/p\). Let \(R\) now be the top part \(G(1,X,Y)\) taken in total degree \(d\). Form the nonzero polynomial in \(\alpha,\beta\) given by
\[
 Q(\alpha,T^2)=R(T,\alpha)R(-T,\alpha).
\]
Its bidegrees are at most \(2d,d\) and its height is \(O((d+1)^4H^2)\). The analytic comparison for the raw factorial series in the companion proof applies to this \(Q\) of arbitrary height: its first nonzero coefficient has modulus at least \(2^{-m}\) for \(m\le16d^2\), and the error after its leading term is bounded by
\[
 H^2\exp(C_3d^2\log(2d))\bigl(w^{-m-1}+e^{-c\sqrt w}\bigr).
\]
These estimates follow directly by the same Cauchy and derivative bounds, using \(Q\)'s actual height. Under \(H^2\exp(C_4d^2\log(2d))<w\) this gives \(|Q(\alpha,\beta)|\ge 2^{-m-1}w^{-m}\). If \(G(p,t,k)=0\), its lower-degree terms give \(|R(t/p,k/p)|=O((d+1)^3H/p)\). The second factor \(R(-t/p,k/p)\) is \(O((d+1)^2H)\), since \(t,k\le p\). Their product violates the lower bound for sufficiently large \(p\), proving the second assertion. Enlarging \(C_0\) covers all degrees for which the displayed height bounds are at most 1.

Under the parity condition write \(R(T,A)=T^\epsilon R_1(A,T^2)\) for \(\epsilon\in\{0,1\}\). The polynomial \(R_1\) is nonzero and has height at most \(H\). Apply the raw-series comparison directly to \(R_1(\alpha,\beta)\). Now \(H\exp(C_5d^2\log(2d))<w\) suffices, and \(t/p\sim1/\sqrt w\) absorbs the possible factor \(T^\epsilon\) when comparing the top part with the exponentially smaller lower-degree contribution.
