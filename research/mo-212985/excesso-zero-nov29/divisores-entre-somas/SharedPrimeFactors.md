# Shared prime factors at the two genuine prime cutoffs

Write \(P(x)\) for the sum of the primes through \(x\), \(T(t)=t(t+1)/2\), and \(C(B)=T(B)-P(B)\). Take \(B\) to be the last positive nonprime summand. At a positive triple \(Y=P(p)=C(B)=T(t)\), put \(U=P(B)\), \(h=B-t\), \(J=B+t+1\), \(g=\gcd(h,J)\), and \(D=\gcd(U,P(p))\). The formulas below that use only \(Y=C(B)=T(t)\) apply at every genuine lower coincidence as well. [Original question](https://mathoverflow.net/questions/212985)

**A second triple for which \(P(B)\) divides \(P(p)\) requires at least four distinct odd prime factors of \(P(B)\).** More generally, write \(Y=kU+A\). If \(|A|\le5{,}000\), or if \(2|A|\le k\), any second triple has \(g^2=8A+1\) and
\[
 \omega_{\mathrm{odd}}(U/g^2)\ge \omega(2k+1)+3.
\]
Here \(\omega\) counts distinct prime factors and \(\omega_{\mathrm{odd}}\) counts distinct odd prime factors. These exclusions hold at every height. The case \(Y=28\) has \(U=17\), so it belongs to some signed classes, including \(A=28\), and lies outside \(U\mid P(p)\). [Continuous range](../cobertura/ThroughTenTo27.md)

## Exact structure of the common factors

The coprimality of each pair of consecutive integers gives the exact identity
\[
 2D=\gcd(B,t)\gcd(B,t+1)\gcd(B+1,t)\gcd(B+1,t+1). \tag{1}
\]
Indeed \(\gcd(U,Y)=\gcd(T(B),T(t))\), and each prime power in \(\gcd(B(B+1),t(t+1))\) belongs to exactly one of the four displayed factors. In particular those factors are pairwise coprime. Two of them divide \(h\), and the other two divide \(h-1\) and \(h+1\), respectively. Since \(h\ge2\) at every triple, this gives
\[
  2D\mid h(h-1)(h+1),\qquad
  q^a\le h+1\quad\text{for every prime power }q^a\mid 2D. \tag{2}
\]
The second bound includes the full dyadic power of \(2D\). Also \(g^2\mid U\) and \(\gcd(g,D)=1\), since \(g\mid J-h=2t+1\) and \(g\) is odd.

The known triple has \(h=2\), \(J=17\), and \(D=1\). At any second triple, the cutoff exceeds \(B_*=36{,}200{,}000{,}000{,}000\). With \(w=\log B\), the explicit prime-sum estimates give \(w>31.2\), \(U>B^2/(2w)\) and
\[
 w-0.52<z:=T(B)/U<w-0.50 . \tag{3}
\]
The identity \(hJ=2U\) and the inequalities \(B<J\le2B\) give \(B/(2w)<h<(B+1)/30\). In particular \(h>2\), \(J/2>h+1\), and \(t/2>h+1\). [Continuous coverage](../../ContinuousCoverage36200.md) · [Reciprocal prime-sum bounds](../restos-finitos/RestosAteMil.md) · [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

If \(U\) is semiprime, the opposite-parity factors \(h,J>2\) of \(2U\) are a prime and twice a prime. Their prime factors are distinct because \(J/2>h+1\). The larger prime belongs to \(J\) and exceeds \(h+1\), so (2) shows it does not divide \(P(p)\). Thus \(D\) is 1 or the smaller prime. In particular, there is no triple at any height for which \(P(B)\) is semiprime and every prime divisor of \(P(B)\) divides \(P(p)\). Conversely, if \(P(p)\) is semiprime at a triple, then \(t,t+1\) are a prime and twice a prime. Both primes are at least \(t/2>h+1\), so \(D=1\). The witness at 28 satisfies neither semiprime hypothesis.

## The four odd prime factors in the signed divisibility classes

Assume \(B>B_*\) and \(|A|\le5{,}000\) or \(2|A|\le k\). The corresponding signed-remainder results give \(g^2=8A+1\). Put \(n=4k+2\). In the bounded case, \(U>B/2\), hence \(|A|/U<1/1000\). In the other case, \(A\ge0\) by the square identity, and \(Y/U\le k(1+1/(2U))\). In both cases (3) gives \(k\ge30\) and \(n\ge122\). As \(z=k+1+A/U\), it also gives \(w>n/4+0.999\). We have \(g\le199\) in the bounded case and \(g^2\le 4k+1<n\) in the other case. [Bounded signed classes](../restos-finitos/RestosAteMil.md) · [Relative signed classes](../saltos-vieta/SignedRemainders.md)

The equation for the normalized factors is
\[
 (h/g)^2+(J/g)^2-1=n(h/g)(J/g),\qquad \gcd(h/g,J/g)=1.
\]
For coprime \(1<x<y\) satisfying this equation, \(nx-y=(x^2-1)/y\) lies strictly between zero and \(x\). The replacement \((x,y)\mapsto(nx-y,x)\) therefore descends to \((1,n)\). Undoing the steps gives
\[
 (h,J)=g(F_m,F_{m+1}),\qquad F_0=0,\quad F_1=1,\quad F_{i+1}=nF_i-F_{i-1}.
\]
Since \(F_i\le n^{i-1}\) for \(i\ge1\), we get \(B<gn^m\). The inequalities \(5\log n+\log199<n/4+0.999\) and \((11/2)\log n<n/4+0.999\) hold for \(n\ge122\), by checking at 122 using \(\log122<5\), \(\log199<6\), then differentiating the two differences. Thus \(m\ge6\). Define \(j=2^e s\) to be the even index among \(m,m+1\), with \(s\) odd, and \(r\) to be the odd index. We will prove the sharper inequality
\[
 \omega_{\mathrm{odd}}(U/g^2)\ge
 \omega(2k+1)+e-1+\omega(s)+\omega(r)+\mathbf{1}_{s>1}. \tag{4}
\]

Let \(\alpha=(n+\sqrt{n^2-4})/2\) and \(L_i=\alpha^i+\alpha^{-i}\). The companion terms satisfy \(L_0=2\), \(L_1=n\), \(L_{i+1}=nL_i-L_{i-1}\), so all are \(2\pmod4\). The closed form \(F_i=(\alpha^i-\alpha^{-i})/(\alpha-\alpha^{-1})\) gives
\[
 F_{2i}=F_iL_i,\qquad L_i^2-(n^2-4)F_i^2=4.
\]
Consequently \(F_s,L_s,L_{2s},\ldots,L_{2^{e-1}s}\) are pairwise coprime at odd primes and multiply to \(F_j\). Each companion \(L_{2^a s}\) with \(a\ge1\) is greater than 2 and supplies an odd prime. The neighboring \(F_r\) is coprime to \(F_j\). Also \(F_s\) and \(F_r\) supply at least \(\omega(s)\) and \(\omega(r)\) odd primes, respectively. For this, the recurrence gives \(F_{a+b}=F_aF_{b+1}-F_{a-1}F_b\). Consecutive terms are coprime, so the Euclidean algorithm gives \(\gcd(F_a,F_b)=F_{\gcd(a,b)}\). For each prime dividing an odd index, the corresponding odd prime-index term is an odd divisor greater than 1, and distinct prime indices give coprime divisors.

For odd \(s\), \(n\mid L_s\) by the recurrence reduced modulo \(n\). We claim that for every odd prime \(q\mid n\),
\[
 v_q(L_s)=v_q(n)+v_q(s). \tag{5}
\]
Work in the free quadratic ring \(\mathbb Z[\alpha]\) and set \(z_0=-\alpha^2\). Then \(z_0-1=-n\alpha\) and \(z_0^s-1=-\alpha^s L_s\). Here \(\alpha\) is a unit, and division by \(q^a\) for an ordinary integer in this ring is equivalent to integer divisibility because \(1,\alpha\) form an integral basis of the ring as a free \(\mathbb Z\)-module. The binomial expansion of \((1+q^a u)^b\), with \(a\ge1\) and \(u\) a unit modulo \(q\), preserves the exponent \(a\) if \(q\nmid b\), and increases it to \(a+1\) if \(b=q\), with a unit quotient modulo \(q\) in both cases. This proves (5) by writing \(s=q^{v_q(s)}b\).

For \(s>1\), the odd integer \(L_s/n\) has a prime factor outside the primes of \(n\). Otherwise, (5) would give \(L_s/n\le s\), contrary to \(L_s>(n-1)^s>ns\) for \(n\ge122\) and \(s\ge3\). It follows that \(L_s\) contributes at least \(\omega(n/2)+\mathbf{1}_{s>1}\) distinct odd primes. Counting these primes and those from the pairwise odd-coprime factors proves (4), since \(U/g^2=F_jF_r/2\). When \(s=1\), \(j\ge6\) implies \(e\ge3\). When \(s>1\), both \(\omega(s)\) and \(\omega(r)\) are positive. Thus (4) implies the claimed bound \(\omega(n/2)+3\) in both cases.

The same recurrence makes the sharing with the quotient explicit. As \(n\equiv2\pmod{2k}\), it gives \(F_i\equiv i\pmod{2k}\), hence
\[
 \gcd\bigl(k,U/g^2\bigr)=\gcd\bigl(k,T(m)\bigr),\qquad 2k+1\mid U/g^2. \tag{6}
\]
The second divisibility follows from \(n\mid L_s\mid F_j\) for odd \(s\). In particular, if \(A=0\) and some prime divisor of \(k\) exceeds \(m+1\), that divisor belongs to the genuine upper sum \(P(p)\) and is absent from the genuine lower sum \(P(B)\).

The factor bound uses the true lower prime mass through (3) and the range exclusions. The unrestricted problem still requires a constraint on \(\gcd(P(B),P(p))\) or on the two exact masses that holds without a signed-divisibility or factor-count hypothesis. [Genuine lower-cutoff checks](check_shared_factors.py)
