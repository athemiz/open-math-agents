# If the two preceding discriminants have the same squarefree part

At a putative coincidence let \(Y=P(p)=T(t)=C(B)\), \(U=P(B)\), \(a=2t+1\), \(c=2B+1\), and \(L=\log p\). The discriminants before the last prime step are \(a^2-8p\) and \(c^2-8p\). At every possible new solution \(a<c<p\), \(Y>2p\), and \(Y/U>29\), by the existing finite coverage and explicit estimates. Their positive squarefree parts are each greater than one: a square \(x^2-8p=y^2\) with these odd roots would give two positive factors \((x-y)/2,(x+y)/2\) of \(2p\), both smaller than \(p\). [Endpoint bounds](PrimitiveCofactor.md)

If those two classes are different they are independent in \(\mathbf Q^\times/\mathbf Q^{\times2}\). If they agree, write
\[
 a^2-8p=d u^2,\qquad c^2-8p=d v^2,\qquad 0<u<v .
\]
Here \(a,c,u,v,d\) are odd and \(d\equiv1\bmod8\). Define \(g=\gcd(a,c)\gcd(u,v)\). Then, uniformly at such coincidences as \(p\) grows,
\[
 g\sqrt d\ \le (2+o(1))\frac{p\log\log p}{(\log p)^2}.
\]
The product factors and their near equality give further restrictions on the actual lower prime sum. In particular \(U_0=U/g^2\) is an integer. For **every** prime \(\ell\), the part \(C_\ell=U_0/\ell^{v_\ell(U_0)}\) satisfies \(C_\ell\ge(1/16+o(1))\log p/\log\log p\).

## Why the last prime chooses one of the two signs

Set \(F=av+cu,\ G=av-cu\). Then \(FG=8p(v^2-u^2)=64pU/d>0\). Also
\[
 F=\frac{ac}{\sqrt d}\left(\sqrt{1-8p/a^2}+\sqrt{1-8p/c^2}\right).
\]
In particular \(F>ac/\sqrt d\) since \(Y>2p\). Hence \(0<G/p < 8U/(Y\sqrt d)<1\). As \(p\) is prime, \(p\mid F\). Put
\[
 K=\frac{av+cu}{2p},\qquad e=\frac{av-cu}{2}.
\]
Both are positive integers and \(dKe=16U\). The odd factors \(a,u\) are coprime because a common prime would have its square dividing \(8p\); the same holds for \(c,v\). Thus \(\gcd(av,cu)=g\) by prime valuations. Since \(av=pK+e,\ cu=pK-e\) are odd, \(K,e\) have opposite parity. As \(0<2e<p\), \(\gcd(K,e)=g\). This also shows \(g^2\mid U\).

Let \(z_x=T(x)/P(x)\). Substituting the exact expression for \(F\) in \(K/e=d F^2/(64p^2U)\) gives
\[
 \frac Ke=2(1+1/p)\frac{z_B}{z_p}(1+O(p/Y)),\qquad
 e=\frac{32pU}{dF}\sim \frac{2p}{\sqrt d\,L}.
\]
Indeed \(a^2=8Y+1,\ c^2=8(Y+U)+1\) and \(Y+U=T(B)\). The prime-sum estimates give \(z_x=\log x-1/2+O(1/\log x)\) and \(p/B\sim\sqrt L\). Consequently \(2-K/e\sim\log L/L>0\). The positive integer \(2e-K\) is a multiple of \(g\). This proves the bound on \(g\sqrt d\), and the reduced denominator \(e/g\) is at least \((1+o(1))L/\log L\). [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

For the cofactor bound, cancel \(g\) from \(K,e\). Write the resulting coprime numerator and denominator as \(\ell^i k_0,\ell^j e_0\) with \(\ell\nmid k_0e_0\). Their product divides \(16U_0\), so \(k_0e_0\le16 C_\ell\). If \(i\ge j\), the reduced denominator is at most \(e_0\). If \(i<j\), then \(K/e>1\) gives \(e_0\ell^{j-i}<k_0\). Either way the reduced denominator is at most \(16C_\ell\).

## An exclusion through all heights when the lower prime sum is a prime power

At any three-way coincidence with \(U\) a prime power, the two preceding classes are independent. At 28 they are 137 and 273. To cover the whole remaining range, write \(w=\log B>29\). The explicit inequalities \(w-0.52<z_B<w-0.50\) and \(L-0.52<z_p<L-0.50\), together with \(p>5B\), give \(z_p-z_B>\log5-0.02\). Also \(p<B^2\) and \(p(p+1)/(B(B+1))=z_p(1-1/z_B)\), hence \(p/B<2\sqrt w\) and \(L<9w/8\). In that range \(Y>100p\), since \(Y=p(p+1)/(2z_p)\), \(z_p<L\), and \(p>5\cdot 36\cdot10^{12}\).

The exact formula for \(K/e\) differs from \(2z_B/z_p\) by the multiplier
\[
 (1+1/p)(1+1/(8Y))(1+1/(8(Y+U)))
 \left(\frac{\sqrt{1-8p/a^2}+\sqrt{1-8p/c^2}}{2}\right)^2 .
\]
It is greater than \(1-p/Y\). It is less than one since \(c<p\) and the multiplier is bounded above by \((1+1/p)^3(1-8/p)\). Using \(z_B>0.98w\) gives \(3/2<K/e<2\) at every possible new solution, without an unspecified starting height.

Since \(d(v^2-u^2)=8U\), the odd squarefree \(d>1\) divides \(U\). If the latter is a prime power, \(d=\ell\) for an odd prime \(\ell\equiv1\bmod8\). Opposite parity of \(K,e\) and \(dKe=16U\) force \(K/e=\ell^j/16\) or \(16/\ell^j\) for an integer \(j\). The first option in the required interval would need \(24<\ell^j<32\), while the second needs \(8<\ell^j<32/3\). Neither interval contains a power of a prime \(1\bmod8\). This excludes the equal-class branch for that entire subfamily.

## At most three possible traces for a fixed class in each dyadic band

We also have
\[
 J=\frac{ac+duv}{2p}\in\mathbf Z,\qquad J^2-dK^2=16,\qquad J\sim4p/L .
\]
Indeed \(av\equiv-cu\bmod p\) and \(a^2\equiv d u^2\bmod p\), with \(u,c\) units, give \(ac+duv\equiv0\bmod p\). The norm identity follows by multiplying \(a^2-du^2=c^2-dv^2=8p\). It also gives the exact integer identity \(32U+16-J^2=dK(2e-K)\).

The totally positive algebraic integer \(\gamma=(J+K\sqrt d)/2\) has norm four; its coordinates have the same parity by the norm equation. There are at most three ideals of norm four since 2 splits. Two positive generators of one such ideal differ by a totally positive unit of norm one. A unit greater than 1 has integral trace at least three, so the ratio between consecutive generators is at least \((3+\sqrt5)/2\). In a band \([Z,2Z]\) the largest to smallest possible \(\gamma=J(1+O(J^{-2}))\) has ratio at most \(2+o(1)\), uniformly in \(d\). Thus **at most three traces \(J\) per \(d\)** can occur throughout any sufficiently large band. If the narrow class of a prime over 2 has order greater than two, only the ideal \((2)\) of the three is narrowly principal, and at most one trace can occur. Several endpoints can still have the same trace.

Each trace also localizes the terminal prime. Put \(I(x)=\operatorname{li}(x^2)\) for large \(x\), let \(B_0(x)\) solve \(T(B_0)-I(B_0)=I(x)\) on the increasing large-argument branch, and set \(A_0=\sqrt{8I(x)+1},\ C_0=2B_0+1\). Define
\[
 J_0(x)=\frac{A_0 C_0+\sqrt{(A_0^2-8x)(C_0^2-8x)}}{2x}.
\]
For \(L_Z=\log Z,\ H=L_Z^{3/5}(\log L_Z)^{-1/5}\), the prime-sum error used in the [location proof](PrimeWindowsForGrowingSquareclasses.md) gives \(J=J_0(p)+O(Z\exp(-0.211H))\) throughout the band. To see the error transfer, \(B_0\asymp Z/\sqrt{L_Z}\) and the derivative of \(T-I\) there is asymptotic to \(B_0\). Errors of size \(O(Z^2\exp(-aH))\) in the two prime sums, with \(0.211<a<0.2125\), give relative errors bounded by a fixed power of \(L_Z\) times \(\exp(-aH)\) in all four roots. The prime sum and its logarithmic integral may differ by an additive constant, which is absorbed.

Now \(B_0'(x)\sim1/\sqrt{\log x}\), by implicit differentiation. Both \(A_0,C_0\sim2x/\sqrt{\log x}\), and their logarithmic derivatives are \((1+o(1))/x\), using \(I'(x)=x/\log x\). Removing \(8x\) from their squares does not change these logarithmic derivative asymptotics. Differentiating the two products and dividing by \(2x\) therefore gives \(J_0'(x)\sim4/\log x\). A single trace confines \(p\) in the band to an interval of length \(O(Z\exp(-0.21H))\). Consequently at most \(3D\) such intervals cover all equal-class coincidences with \(d\le D\) in that band, simultaneously for all \(D\). The new parameter here uses the **preceding prime sum**, whereas the linked earlier location bound uses the four terms formed from \(Y,U\).

These restrictions apply to the branch of the problem where the preceding squareclasses agree. At 28 the preceding squarefree parts are 137 and 273, so the independent-class alternative actually occurs.
