# Integral restrictions on repetition of a rational direction

Let \(T(t)=t(t+1)/2\), let \(P(u)\) sum the primes through \(u\), and put \(C(u)=T(u)-P(u)\). Consider two genuine lower hits \(T(t_i)=C(B_i)\) with nonprime cutoffs \(4\le B_1<B_2\). Their lower direction repeats when the centered pairs \((2t_i+1,2B_i+1)\) are proportional over the positive rationals. Write \(H_B=B_2-B_1\).

An unconditional lower bound for a repeated lower direction, as \(B_1\to\infty\), is
\[
H_B\ge (16-o(1))(\log B_1)^2.
\]
If the first prime cutoffs \(p_i\) reaching \(T(t_i)\) also have the same upper direction \((2p_i+1)/(2t_i+1)\), then the constant increases to 32. If the two upper excesses \(P(p_i)-T(t_i)\) are equal, the constant increases to 64. This last case includes two genuine triple intersections. The estimates complement earlier *upper* bounds on the spacing of a repeated direction. A single isolated intersection satisfies no repetition hypothesis. [Earlier confinement of repeated lower directions](../RationalScalingOfTriangularNonprimePrefixes.md)

## The lower count

Use coprime odd integers \(x<v\) and odd scales \(g_{B,1}<g_{B,2}\) such that
\[
(2t_i+1,2B_i+1)=g_{B,i}(x,v),\qquad
m_B=(g_{B,1}+g_{B,2})/2,\quad d_B=(g_{B,2}-g_{B,1})/2.
\]
Then \(H_B=v d_B\). Write \(E=v^2-x^2\), \(q_B=E/v^2\), and let \(Q\) be the number of actual primes in \((B_1,B_2]\). Their sum \(S_B\) and their mean \(\mu_B\) satisfy
\[
8P(B_i)=Eg_{B,i}^2,\qquad
S_B=E m_Bd_B/2,
\qquad 2Q(\mu_B-vm_B/2)=m_B(Ed_B-vQ).                    \tag{1}
\]
Here \(Q>0\) since the prescribed increase \(S_B\) is positive. Since \(E\) is divisible by eight and all the new primes are odd, \(Q\) is even. Thus the last integer coefficient in (1) is even. The reference mean in (1) is \(vm_B/2=(B_1+B_2+1)/2\).

Each added prime lies between \(B_1+1\) and \(B_2-1\), because \(B_2\) is nonprime. Its contribution to twice the signed mean difference from that reference has absolute value at most \(H_B-1\). If the coefficient in (1) is nonzero, then
\[
Q(H_B-1)\ge 2m_B,\qquad Q\le \frac{Em_Bd_B}{2(B_1+1)},\qquad
H_B(H_B-1)\ge\frac{4v(B_1+1)}{E}.                        \tag{2}
\]
Using \(v\le H_B\), this gives \(H_B^2(H_B-1)\ge4(B_1+1)/q_B\). If the coefficient is zero, then \(Q=Ed_B/v\) and \(\gcd(E,v)=1\), so \(v\mid d_B\) and \(H_B\ge v^2\). If \(d_B\) is even, these implications strengthen to \(H_B^2(H_B-1)\ge8(B_1+1)/q_B\) in the nonzero case and \(H_B\ge2v^2\) in the zero case.

The prime number theorem and partial summation give \(q_B=8P(B_1)/(2B_1+1)^2\sim1/\log B_1\). As \(v-x\) is a positive even integer, \(q_B=(v-x)(v+x)/v^2\), and \(x/v\to1\), we have \(v\ge(4-o(1))\log B_1\). Substitution into the two exact alternatives proves the 16 and 32 bounds, provided in the latter case that \(d_B\) is even. [Prime-sum asymptotic, Axler equation (1.3)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=2)

## The upper count and its parity

Write a repeated upper direction as \((2t_i+1,2p_i+1)=g_{p,i}(y,z)\), with \(y,z\) coprime and odd. Suppose \(p_i>2\), so \(zg_{p,i}\equiv3\pmod4\), and put
\[
m_p=(g_{p,1}+g_{p,2})/2,\quad d_p=(g_{p,2}-g_{p,1})/2,\quad H_p=p_2-p_1=zd_p.
\]
Then \(m_p\) is odd and \(d_p\) is even. If both directions repeat, the scale differences satisfy \(x d_B=y d_p=t_2-t_1\). Both multipliers \(x,y\) are odd, so \(d_B,d_p\) have the same exponent of 2. This proves the parity required for the 32 bound, regardless of the upper excesses.

Let \(J\) count the primes in \((p_1,p_2]\), let \(S_p\) be their sum, and let \(\delta\) be the upper excess at \(p_2\) minus the upper excess at \(p_1\). Then
\[
S_p=y^2m_pd_p/2+\delta,\qquad
2J(\mu_p-zm_p/2)=m_p(y^2d_p-zJ)+2\delta,\qquad
J\equiv d_p/2+\delta\pmod2.                              \tag{3}
\]
Assume now \(\delta=0\). Each upper summand lies between \(p_1+2\) and \(p_2\). Its contribution to twice the signed difference from \(zm_p/2=(p_1+p_2+1)/2\) has absolute value at most \(H_p-1\). If the coefficient of \(m_p\) in (3) is nonzero, then
\[
J(H_p-1)\ge m_p,\qquad J\le\frac{y^2m_pd_p}{2(p_1+2)},\qquad
H_p(H_p-1)\ge\frac{2z(p_1+2)}{y^2}.
\]
Since \(z\le H_p/2\), we obtain \(H_p^2(H_p-1)\ge4(p_1+2)/q_p\), with \(q_p=y^2/z^2\). If the coefficient is zero, then \(J=y^2d_p/z\), so \(z\mid d_p\) and \(J\) is even. The last congruence in (3) forces \(4\mid d_p\); hence \(4z\mid d_p\) and \(H_p\ge4z^2\).

When both directions repeat and \(\delta=0\), if the lower and upper centered coefficients both vanish, \(4\mid d_p\) gives \(4\mid d_B\), so \(H_B\ge4v^2\). If the lower coefficient is nonzero, (2) gives \(H_B^2(H_B-1)\ge8(B_1+1)/q_B\). If the upper coefficient is nonzero, use \(H_B/H_p=(2B_1+1)/(2p_1+1)\). At the first upper crossing, \(0\le P(p_1)-T(t_1)<p_1\); the prime number theorem therefore gives \(q_p\sim1/\log B_1\) and \(p_1\sim B_1\sqrt{\log B_1}\). The upper nonzero alternative implies \(H_B\gg B_1^{1/3}\). Both nonzero alternatives dominate the squared logarithm, proving the 64 bound. All constants in the displayed integer criteria are explicit once the two centers are specified.

In particular, in a sequence of such repeats with \(H_B=o(B_1^{1/3})\), both genuine means equal exactly their ordinary midpoints plus one half. There is a joint divisibility restriction on the primitive triple in this case. Write \((2t_i+1,2B_i+1,2p_i+1)=g_i(a,c,w)\) with \(\gcd(a,c,w)=1\), and put \(d=(g_2-g_1)/2\). Then \(a=\operatorname{lcm}(x,y)\): both reduced pair denominators divide \(a\), and scaling the two directions by that least common multiple already gives a primitive triple. Since \(4\mid d\), \(v\mid d_B=(a/x)d\), and \(z\mid d_p=(a/y)d\), the odd numbers \(v,z\) divide \((a/x)(d/4)\) and \((a/y)(d/4)\), respectively. Multiplying the resulting inequalities gives
\[
 d\ge 4\gcd(x,y)\sqrt{(v/x)(z/y)}.
\]

## The ordinary midpoint gives different divisibility conditions

At the ordinary upper midpoint \(M_p=(p_1+p_2)/2=(zm_p-1)/2\), assume again \(\delta=0\). If \(\mu_p=M_p\), equation (3) gives \(m_p\mid J\), and the exact sum gives \(M_p\mid y^2m_p(d_p/2)\). We have \(\gcd(M_p,m_p)=1\) since \(2M_p=zm_p-1\). Also \(\gcd(M_p,d_p/2)=1\) since a common divisor would divide the two distinct primes \(M_p\pm z(d_p/2)\). Hence
\[
\boxed{M_p\mid y^2.}
\]
In particular \(M_p\) is odd, so \(d_p/2\) is even because \(p_1=M_p-z(d_p/2)\) is odd. Therefore \(H_p\ge4z\ge4(z/y)\sqrt{M_p}\). The exact ordinary midpoint is impossible when \(y^2<M_p\), including every sufficiently large first-crossing pair with \(y\) bounded by a fixed power of \(\log p_1\). For arbitrary \(\mu_p\), the same coprimalities give \(\gcd(M_p,S_p-JM_p-\delta)=\gcd(M_p,y^2)\).

At the ordinary lower midpoint, even without upper data, \(\mu_B=(B_1+B_2)/2\) implies
\[
Q(vm_B-1)=Em_Bd_B,\qquad m_B\mid Q,\qquad vm_B-1\mid Ed_B.
\]
If \(d_B\) is even then \(m_B\) is odd, so \(Q\ge2m_B\). When both directions repeat, let \((a,c,w)\) be the primitive odd triple of centers, and write the two triple scales as \(g_1,g_2\). Put \(m=(g_1+g_2)/2\), \(d=(g_2-g_1)/2\), and let \(G=\gcd(a,c)\). Thus \((a,c)=G(x,v)\), \(m_B=Gm\), \(d_B=Gd\). Since \(vm_B-1\) is coprime to \(G\), ordinary lower midpoint equality requires \(c m-1\mid Ed\). Write \(v-x=2k\); then \(E/v=2k(1+x/v)<4k\). We get
\[
\frac d m\ge\frac{c-1/m}{E}\ >\ \frac{G-1/(vm)}{4k}.
\]
In particular \(G<4k\), because \(d<m\), \(G\) is odd, and \(v m>1\). Furthermore, the first upper crossings on the same upper direction satisfy \(\log p_i=U((z/y)^2)+O(e^{-\gamma z/y})\) for the same smooth function \(U\) and some absolute \(\gamma>0\). Thus \(d/m\ll e^{-\gamma z/y}\), so the ordinary lower midpoint is impossible in a repeat with \(k\) bounded by any fixed power of \(z/y\) at sufficiently large height. The lower conclusion uses the equality of the upper *directions* and the first-crossing condition. The upper excesses may differ. [Smooth approximation at genuine first crossings](../centro-comum-nov29/FullExpansion.md)

## Exact checks of the boundaries

The checker enumerates actual primes independently in the named intervals. The upper interval \((3463,3499]\) has four primes and mean \((3463+3499+1)/2\). Its sum equals the triangular increment in repeated upper direction \((y,z)=(1,3)\) at the endpoint scales \(2309,2333\). It attains \(H_p=4z^2\). The lower interval \((52352,54201]\) has 168 primes and mean \((52352+54201+1)/2\). Its sum equals the repeated lower-direction increment for \((x,v)=(41,43)\) at scales \(2435,2521\). It attains \(H_B=v^2\). These are genuine **interval** sums. The original prefix sums at the ends do not give the required coincidences. In particular the upper example preserves a common excess algebraically, but that excess is outside the first prime jump.

There are also two actual first prime crossings with the same upper direction and the same positive excess. At \(t_1=4386,t_2=4422\) the first prime cutoffs are \(13159,13267\), the common upper direction is 3, and both excesses equal \(11855\). The twelve primes between them have mean \((13159+13267+1)/2\). The canonical lower excesses are positive, \(1670\) and \(3193\). Thus the centered upper mean is compatible with the *first-crossing* condition and genuine upper sums.

Run `python -B check_integral.py` from the directory containing this note.
