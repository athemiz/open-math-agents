# An all-order expansion at the common center

Write $T(n)=n(n+1)/2$, let $P(n)$ sum the primes through $n$, and set $C(n)=T(n)-P(n)$. Suppose $Y=C(B)=T(t)$ at a genuine nonprime cutoff $B$. Let $p$ be the first prime with $P(p)\ge Y$. Define

\[
a=2t+1,\qquad c=2B+1,\qquad w=2p+1,\qquad D=c-a,
\qquad r=\frac{w}{a},\qquad F=\frac{a}{2D}.
\]

In terms of the reduced parameters, $F=x/(4k)$ and $r=z/y$. Here $x=a/\gcd(a,c)$, $k=(B-t)/\gcd(a,c)$, $y=a/\gcd(a,w)$ and $z=w/\gcd(a,w)$. The bounds below hold uniformly as $B$ grows. They apply to every genuine lower hit and its first upper crossing, including a three-way hit. [Earlier explicit second-order estimate](CentroComum.md)

There are polynomials $P_n^*(s)\in\mathbb Q[s]$, with $\deg P_n^*\le n-1$, such that for each integer $m\ge0$,

\[
F=r^2-\log r-\frac34+\sum_{n=1}^{m}\frac{P_n^*(\log r)}{r^{2n}}
 +O_m\!\left(\frac{(1+\log r)^m}{r^{2m+2}}\right).
\tag{1}
\]

The first two polynomials are $P_1^*(s)=7/16$ and $P_2^*(s)=3s/16+7/32$. For every fixed $M>0$, taking $m=\lceil M/2\rceil$ gives $O_M(Z^{-M})$ in $Z\le r\le2Z$.

## A smooth function with exponentially small pointwise error

For large positive arguments define

\[
S(v)=\frac{e^{2v}}{2\,\operatorname{li}(e^{2v})},\quad U=S^{-1},\quad
A(v)=v+\frac34+\frac{1}{4(4v+1)},\quad
\ell(v)=\log\!\left(1+\frac{1}{2v}\right),
\]
\[
K(v)=U(A(v))-\ell(v),\qquad V=K^{-1},\qquad f(r)=V\bigl(U(r^2)-\log r\bigr).
\tag{2}
\]

All inverses here refer to their increasing branches at large arguments. The reciprocal-variable proof below shows $S(v)\sim v$, $K(v)\sim v$, and $S'(v),K'(v)\to1$, so these branches are defined on an interval extending to infinity and their inverse derivatives tend to 1.

Let $L=\log p$ and $W=\log B$. The prime-sum estimate
$P(n)=\operatorname{li}(n^2)+O(n^2e^{-c_0\sqrt{\log n}})$ for an absolute $c_0>0$ implies

\[
\frac{T(n)}{P(n)}=S(\log n)+O\bigl(e^{-c_1\sqrt{\log n}}\bigr)
\tag{3}
\]

for some absolute $c_1>0$. Indeed $P(n)$ and $\operatorname{li}(n^2)$ are both of order $n^2/\log n$. Taking reciprocals costs at most a factor of order $(\log n)^2$, which can be absorbed by reducing the exponential constant. The linear term in $T(n)$ gives an additional $O((\log n)/n)$. [Axler, equation (1.3)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=2)

Since $T(B)/P(B)\to\infty$, the equality $Y=T(B)-P(B)$ implies $p>B$ at large $B$. Let $\Delta=P(p)-Y$. The first crossing gives $0\le\Delta<p$. With $Z_p=T(p)/P(p)$, the exact upper relation is

\[
r^2=Z_p+\frac{8Z_p\Delta+1-Z_p}{8Y+1}.
\]

Here $Z_p\asymp L$ and $Y=P(p)-\Delta\asymp p^2/L$. Consequently $r^2=S(L)+O(e^{-c_2\sqrt L})$, because the last fraction is $O(L^2/p)$. In particular $r^2\sim L$. The bounded derivative of $U$ and the mean-value theorem give $L=U(r^2)+O(e^{-c_3r})$.

The exact lower relation and the ratio of the cuts are

\[
\frac{T(B)}{P(B)}= A(F)-\frac{D^{-2}}{4F+1},\qquad
W=L-\log r+\ell(F)-\eta,\qquad
\eta=\log\!\left(1+\frac1{2B}\right)-\log\!\left(1+\frac1{2p}\right).
\tag{4}
\]

For the first identity, divide $(c^2-1)/(c^2-a^2)$ by $D^2$ and use $a=2FD$. For the second use $w/c=r/(1+1/(2F))$. We have $0<\eta<1/(2B)$. As $D\ge2$ and $F>0$, the first identity and (3) give $F\sim W$ and thus $D=c/(2F+1)\asymp B/W$. The second identity now gives $W\sim L\sim r^2$. Applying (3) and using the size of $D$ gives $A(F)=S(W)+O(e^{-c_4r})$. Apply $U$ to this relation and subtract $\ell(F)$ to get

\[
K(F)=W-\ell(F)+O(e^{-c_5r})=L-\log r+O(e^{-c_6r}).
\]

The bounded derivative of $V$ now gives, for an absolute $c>0$,

\[
F=f(r)+O(e^{-cr}).
\tag{5}
\]

All error comparisons in this section are pointwise at the actual cutoffs. The derivative estimates used to transfer them concern the smooth functions in (2).

## Smooth inversion at the reciprocal origin

For $s>0$ small put

\[
q(s)=\frac{2}{s}e^{-2/s}\operatorname{li}(e^{2/s}).
\]

This function extends smoothly across $s=0$, with Taylor coefficients $q^{(j)}(0)/j!=j!/2^j$. To verify the assertion with derivatives, use $\operatorname{li}(e^h)=C_0+\int_1^h e^\xi/\xi\,d\xi$ for $h>1$. Then

\[
q(s)=\frac{2C_0}{s}e^{-2/s}
       +\int_0^{2/s-1}\frac{e^{-u}}{1-su/2}\,du .
\]

Choose a smooth compactly supported function $b(v)$ which equals $(1-v)^{-1}$ on $[0,1/2]$ and on a neighborhood of 0, and vanishes for $v\ge3/4$. The function $\widetilde q(s)=\int_0^\infty e^{-u}b(su/2)\,du$ is smooth for signed $s$ by dominated differentiation. Its $j$-th derivative at 0 is $(j!)^2/2^j$. For $0<s<1/2$, the difference $q-\widetilde q$ consists of the exponentially small constant term and an integral supported on $1/s\le u\le 2/s-1$. In this integral, $1-su/2\ge s/2$. At each fixed derivative order the integrand derivatives and the terms from the endpoints are bounded by a fixed power of $1/s$ times $e^{-u}$ evaluated at the relevant $u$. Thus every derivative of the difference is $O_j(s^{-C_j}e^{-1/s})$ for some $C_j$. Extending the difference by zero at and below 0 gives the claimed smooth extension.

We have $S(v)=v/q(1/v)$. More generally, for any $H(v)=v\,h(1/v)$ with $h$ smooth near 0 and $h(0)=1$, the map $s\mapsto 1/H(1/s)=s/h(s)$ has derivative 1 at 0. Its local smooth inverse has the form $s\,j(s)$ with $j$ smooth and $j(0)=1$, by the inverse function theorem and division by the simple zero at 0. Thus the large-argument inverse of $H$ is $H^{-1}(v)=v/j(1/v)$. The operation preserves rational Taylor coefficients of the reciprocal factor by formal inversion with leading coefficient 1. Composition preserves the same form because the reciprocal argument of the inner function is $s/h(s)$. The functions $A(v)$ and $K(v)$ have this form as well. For $K$, the subtraction in (2) changes its reciprocal factor by $-s\log(1+s/2)$.

These operations show that $U,V$ have expansions with rational coefficients to every order and that all such expansions come from smooth functions of the reciprocal variable. The rational Laurent series used to compute them starts at

\[
\widehat S(v)=
\frac{v}{\sum_{j\ge0} j!(2v)^{-j}}
=v-\frac12-\frac{1}{4v}-\frac{3}{8v^2}+O(v^{-3}).
\]

The first coefficients obtained by substituting the inverses back into (2) are

\[
\begin{aligned}
U(v)&=v+\frac12+\frac{1}{4v}+\frac{1}{4v^2}+O(v^{-3}),\\
K(v)&=v+\frac54-\frac{3}{16v}+\frac{11}{64v^2}+O(v^{-3}),\\
V(v)&=v-\frac54+\frac{3}{16v}+\frac{1}{16v^2}+O(v^{-3}).
\end{aligned}
\]

Substituting $v=U(r^2)-\log r$ in the last row gives the coefficients in (1).

## Uniform derivatives in the normalized variable

Write $U(v)=v+1/2+v^{-1}U_1(1/v)$ and $V(v)=v-5/4+v^{-1}V_1(1/v)$ with $U_1,V_1$ smooth near 0. Put $s=r^{-2}$, $b=s\log r$, and $E(s,b)=1-b+s/2+s^2U_1(s)$. Equation (2) gives the exact identity

\[
f(r)=r^2-\log r-\frac34+s\,\mathcal H(s,b),\qquad
\mathcal H(s,b)=U_1(s)+E(s,b)^{-1}V_1\!\bigl(s/E(s,b)\bigr).
\tag{6}
\]

The function $\mathcal H$ is smooth near $(0,0)$ with rational Taylor coefficients. Denote them by $h_{ij}=[s^ib^j]\widehat{\mathcal H}$. Its Taylor polynomial of total degree $m-1$ yields
$P_n^*(v)=\sum_{i+j=n-1}h_{ij}v^j$, since $s^{i+1}b^j=s^{i+j+1}(\log r)^j$. The Taylor remainder is a sum of $s^ib^j$ times smooth functions for $i+j=m$, by Taylor's formula with integral remainder along the segment from $(0,0)$ to $(s,b)$. When $m=0$ use $\mathcal H$ itself as the remainder.

Let $I$ be a compact subinterval of $(0,\infty)$, put $r=Zu$, and let $j\ge0$ be fixed. On $I$ the $C^j$ norms of $s=Z^{-2}u^{-2}$ and $b=Z^{-2}u^{-2}(\log Z+\log u)$ are respectively $O_{j,I}(Z^{-2})$ and $O_{j,I}(Z^{-2}(1+\log Z))$. The chain and product rules in (6) therefore give

\[
\left\|
f(Zu)-Z^2u^2+\log Z+\log u+\frac34
-\sum_{n=1}^{m}\frac{P_n^*(\log Z+\log u)}{Z^{2n}u^{2n}}
\right\|_{C^j(I)}
\ll_{m,j,I} Z^{-2m-2}(1+\log Z)^m .
\tag{7}
\]

In particular the centered smooth graph

\[
\Phi_Z(u)=f(Zu)-Z^2u^2+\log Z+\frac34
\]

converges to $-\log u$ in each $C^j(I)$, with error $O_{j,I}(Z^{-2})$. Combining (5) with the pointwise part of (7) proves (1). At a genuine lower hit, the centered ordinate $F-r^2+\log Z+3/4$ is within $O_I(e^{-c_I Z})$ of $\Phi_Z(r/Z)$. This last assertion uses only the value of the actual prime-sum error at the hit.
