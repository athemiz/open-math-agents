# Four ratios at the consecutive prime prefixes of a triple

Let \(T(t)=t(t+1)/2\), \(P(x)=\sum_{r\le x,\ r\text{ prime}}r\), and \(C(B)=T(B)-P(B)\). At a triple \(Y=P(p)=C(B)=T(t)\), let \(q\) be the last prime below the nonprime cutoff \(B\). Write

\[
U=P(B)=P(q),\qquad V=P(q-1)=U-q,\qquad W=P(p-1)=Y-p.
\]

**At any second triple, at most one of \(W/U,Y/U,W/V,Y/V\) has reduced denominator at most 138,983.** The result uses the four actual prefixes. It applies to an isolated triple and imposes no condition on the factorization of \(U\) or on the shape of the least nonnegative remainder of \(Y\) modulo \(U\). [Original question](https://mathoverflow.net/questions/212985) · [Lean arithmetic and genuine predecessor substitutions](AdjacentPrefixRatios.lean)

## Interlacing and denominator products

At every prospective second hit the existing computation forces \(B>B_0=46{,}000{,}250{,}000{,}000\). Put \(L=\log B\). The prime-sum estimates used previously yield

\[
U>\frac{B^2}{2L},\qquad \frac YU>L-1.52,\qquad p<\frac{21}{20}B\sqrt L .
\]

Bertrand's postulate at \(\lfloor B/2\rfloor\) gives \(q>B/2\). For \(L>31\), \(L-1.52>0.9L>2.1\sqrt L\), so \(Yq>pU\). Hence all four ratios are distinct, in the order

\[
              W/U<Y/U<W/V<Y/V .
\]

The separation in the middle is exactly \((Yq-pU)/(UV)\). The total width is exactly

\[
\frac YV-\frac WU=\frac{Yq}{UV}+\frac pU .
\]

Since \(q/U<2L/B<1/1000\), we have \(V>(999/1000)U\). Using \(Y<T(B)<(1001/2000)B^2\), \(q\le B\), and \(\sqrt L>11/2\) bounds the width by

\[
\left(\frac{2002}{999}+\frac{21}{55}\right)\frac{L^2}{B}
<\frac{12L^2}{5B}.
\]

Distinct rationals of denominators \(d,e\) have distance at least \(1/(de)\). Therefore every pair of denominators has product greater than \(5B/(12L^2)\), which exceeds \(138983^2\) using monotonicity of \(B/(\log B)^2\) and \(\log B_0<31.5\). Asymptotically the width is \((2+o(1))L^2/B\) from \(q\sim B\), \(p\sim B\sqrt L\), \(Y\sim B^2/2\), and \(U\sim B^2/(2L)\). Thus for fixed \(c<1/\sqrt2\), at most one denominator is at most \(c\sqrt B/L\) at each sufficiently large hit. [Continuous search](../novo-fronte/README.md) · [Effective prime-sum estimates](../../AnteriorCofactors.md) · [Exact numerical bounds](check_adjacent_prefixes.py)

Some pairs have stronger bounds. Given a ratio \(x/u\), write \(d(x,u)=u/\gcd(x,u)\). Since \(p>B+1>t+1\) at a second hit and \(2Y=t(t+1)\), \(\gcd(Y,W)=\gcd(Y,p)=1\). The last lower prime avoids \(U\) at genuine triangular nonprime prefixes, so \(\gcd(U,V)=1\) as well. Therefore

\[
\begin{aligned}
d(W,u)d(Y,u)&\ge u &&(u\in\{U,V\}),\\
d(x,U)d(x,V)&\ge UV/x &&(x\in\{W,Y\}),\\
d(Y,U)d(W,V)&\ge UV/(Yq-pU),\\
d(W,U)d(Y,V)&\ge UV/(Yq+pV).
\end{aligned}
\]

For the first line \(\gcd(W,u)\gcd(Y,u)\mid u\); for the second line \(\gcd(x,U)\gcd(x,V)\mid x\). The last two lines follow from the determinants of the diagonal pairs. For either diagonal, the reduced denominators are also coprime because they divide \(U,V\), respectively. For example the numerator of the positive middle separation in lowest terms is exactly \((Yq-pU)/(\gcd(Y,U)\gcd(W,V))\). These restrictions still permit all four denominators to be large. [The last lower prime](../../LastPrimeOfATriangularNonprimeSum.md)

The ordering persists for growing blocks of consecutive primes. Take \(K=\lfloor L\rfloor\) preceding lower prime prefixes \(U_1,\ldots,U_K\), with \(U_0=U\). Take \(M=\lfloor\sqrt L/2\rfloor\) preceding upper prefixes \(Y_1,\ldots,Y_M\), with \(Y_0=Y\). Every lower prime \(q_i=U_i-U_{i+1}\) in this block satisfies \(q_i\sim B\) uniformly by the prime number theorem, since every fixed relative interval below \(B\) contains more than \(K+1\) primes. Also \(Y-Y_M\le Mp\). Thus

\[
(Y-Y_M)U_i\le MpU < Y q_i \qquad(0\le i<K)
\]

at every sufficiently large hit, since \(MpU/(Yq_i)\to1/2\) uniformly. The row for \(U_i\) consists of \(Y_M/U_i<\cdots<Y_0/U_i\), and its last term is strictly below the first term in the row for \(U_{i+1}\). The combined width is

\[
\frac{Y(U-U_K)}{U U_K}+\frac{Y-Y_M}{U}
=(2+o(1))\frac{L^3}{B},
\]

because \(U-U_K=(1+o(1))KB\), \(U_K\sim U\), and the second term is \(O(L^2/B)\). Hence for each fixed \(c<1/\sqrt2\), at most one of these \((K+1)(M+1)\sim L^{3/2}/2\) distinct ratios has reduced denominator at most \(c\sqrt B/L^{3/2}\).

## What the semiprime residue classes say about actual upper prefixes

Assume instead that we have a genuine lower coincidence \(Y=C(B)=T(t)\) with \(U=aq\) an odd semiprime, where in this paragraph \(a<q\) are its prime factors. At sufficiently large cutoffs the two known indices have \(h=B-t\), \(J=B+t+1\), with \((h,J)=(a,2q)\) or \((2a,q)\), and \(q/a\to\infty\). This follows from \(2U=hJ\), \(h/B\sim1/(2\log B)\) and \(J\sim2B\). A pair \(T(s)-T(r)=U\), \(0\le r<s\), requires the opposite-parity factor pair \((s-r,s+r+1)\) of \(2U\), the first factor smaller than the second. The possibilities are exactly

\[
                (1,2U),\ (2,U),\ (a,2q),\ (2a,q).
\]

The first two give \(r\asymp U\gg t\); of the last two, the one other than \((h,J)\) gives \(r/t\to1/2\) or \(2\), according to the branch. Thus the only such pair with \(r/t\in[2/3,3/2]\) at large cutoffs is \((r,s)=(t,B)\). [Four classes in the residue of the genuine triangular pair](../resto-minimo/LeastTriangle.md)

For any integer mass \(X\in[Y/2,2Y]\), let \(r,s\) be nearest triangular indices to \(X,X+U\), choosing the smaller index at a tie. Then \(r/t\in[2/3,3/2]\) for large cutoffs. Both errors are \(O(B)\) since consecutive triangular values differ by their larger index and both indices are \(O(B)\). Consequently \(T(s)-T(r)=U+O(B)\), with the error strictly smaller than \(U\). A test of whether the two nearest triangles are in the same residue class modulo \(U\) is therefore equivalent to \(T(s)-T(r)=U\), or to \((r,s)=(t,B)\). In terms of \(X\), the latter holds exactly for \(Y-\lfloor(t-1)/2\rfloor\le X\le Y+\lfloor(t+1)/2\rfloor\), since the rounding cell at \(t\) is contained in the cell at \(B\) shifted by \(-U\).

At a true triple the genuine neighboring upper prefixes differ from the center by at least \(p\), which exceeds the width of this cell. Thus in the whole band \([Y/2,2Y]\), the only actual upper prime prefix whose two nearest triangles share a class modulo \(U\) is the genuine \(P(p)=Y\). No previous upper prefix can be promoted to a smaller triangular representative by this rounding criterion. At a mere lower coincidence an upper overshoot inside the cell still passes it. For instance at \(B=34,t=29\) the actual next prime prefix \(P(59)=440\) sits five above \(Y=435\), and the rounded triangles are still \(T(29),T(34)\). Here \(U=160\) is composite and the same false pass illustrates the distinction between nearest representatives and exact equality. [Exact controls](controls.json)

## A single factor can already exclude an intervening triangular prefix

Suppose \(J=Q=\ell^e\), or \(J=2Q\) with \(Q=\ell^e\) odd, where \(\ell\) is prime and \(\ell\nmid h\). Let \(m=Q\) for odd \(\ell\), and \(m=Q/2\) for \(\ell=2\). Assume \(h<Q\), \(Y\ge U\), and \(t>1\). Then the **only triangular values in \([U,T(t+Q))\) congruent to \(Y\) modulo \(m\)** are \(Y\) and \(T(B)=Y+U\). In particular the result holds throughout \([U,3Y]\), since \(Q>t\). These assumptions on \(h,Y\) hold at every sufficiently large genuine lower coincidence of this factor shape. They allow arbitrarily many prime factors in \(h\).

In the odd case \(T(r)\equiv T(t)\pmod m\) requires \(Q\mid(r-t)(r+t+1)\). At most one factor is divisible by \(\ell\), because their difference is \(2t+1=J-h\). In the dyadic case the same requirement follows on doubling the difference, and the two factors have opposite parity. Thus the complete list of index residues is \(r\equiv t,-t-1\pmod Q\). When \(J=Q\), the first two nonnegative representatives occur at \(t,B\), followed by \(t+Q\). When \(J=2Q\), the first is \(B-Q=(h-1)/2\), then \(t,B,t+Q\). The additional small index has triangular value \((h^2-1)/8<U=hQ\). This proves the claim. If a true earlier upper prime prefix in \((U,Y)\) shares the residue class modulo this single factor, the result forces that earlier prefix to be nontriangular. For instance at \(B=34\) the controlling modulus is only \(32\) out of \(U=160\), and at \(B=989\) it is \(1,901\) out of \(U=74,139\). [Exact periods and actual prefix controls](controls.json)

## The two distances at the actual preceding upper prefix

At every sufficiently large triple write \(d(X)=\min_{i\ge0}|X-T(i)|\). For either actual lower prefix \(U'\in\{U,V\}\), the predecessor \(W=P(p)-p\) satisfies

\[
\max\{d(W),d(W+U')\}\ \ge\ (1-o(1))\frac B{4\sqrt{\log B}} .
\]

To see this, let \(r=t-a\) be the nearest triangular index to \(W\). The standard scales \(p\sim B\sqrt L\), \(t\sim B\) show that \(a\sim\sqrt L\). For \(U'=U\), write \(s=B-a\) and let \(\varepsilon=W-T(t-a)\). Then \(W+U-T(s)=\varepsilon+a h\). For \(U'=V\), instead compare to \(s=B-1-a\). Since \(W+V=T(B-1)-p+(B-q)\), the new residual is \(\varepsilon+a(h-1)+(B-q)\). In both cases the positive change in the signed residual is at least \((1-o(1))B/(2\sqrt L)\), and is \(o(B)\), using \(q\sim B\). If \(|\varepsilon|\) is already at least half the proposed separation, there is nothing to prove. Otherwise the new residual is \(o(B)\), so \(s\) is the unique nearest triangular index since both neighboring spacings are \((1+o(1))B\). The difference of signed residuals gives the bound. The identity for two equal triangular-index shifts is independently verified in Lean. [Related exact two-index displacement identity](../../TwoIndexTriangularWindow.md)

## Reproduction

Compile `AdjacentPrefixRatios.lean` with Lean 4.33.1 and the existing Mathlib and `BaseDaProva.olean` on `LEAN_PATH`. All five theorems use only the standard axioms. The asymptotic and explicit size estimates above use the already documented analytic bounds and numerical frontier outside Lean. [Shared definitions](../../BaseDaProva.lean)

Run `python3 -B check_adjacent_prefixes.py --out replay.json` from this directory. The script checks the numerical comparisons using rational arithmetic, regenerates eleven sets of genuine cutoffs and prime sums by a sieve, and tests every interval of constant nearest indices in 2,022 synthetic semiprime controls. None of those eleven genuine cutoffs has an intervening prime prefix strictly between \(U\) and \(Y\) congruent to \(Y\) modulo \(U\). [Verifier](check_adjacent_prefixes.py) · [Saved results](controls.json)
