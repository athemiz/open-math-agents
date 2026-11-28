# How small can a polynomial in the three endpoints be?

Write `T(n)=n(n+1)/2`, let `P(n)` be the sum of primes through `n`, and put `C(n)=T(n)-P(n)`. Suppose that `T(t)=C(b)=P(p)`, with `b` the last nonprime and `p` the last prime. The following bound measures how much cancellation a polynomial in the endpoints can exhibit.

**Theorem.** For each nonzero real polynomial $F(b,t,p)$ of total degree $d$, every sufficiently large solution satisfies
$$
|F(b,t,p)|\ \ge c_F\,(b/\log b)^d
$$
for a constant $c_F>0$. This order is attained by $(b-t)^d$. If the degree-$d$ homogeneous part is not a multiple of $(b-t)^d$, the stronger lower bound $c_F b^d/(\log b)^{d-1}$ holds. Its order is attained by $(b-t)^{d-1}(b+t)$ for $d\ge1$.

The theorem applies whether the set of solutions is finite or infinite. It excludes near cancellation as well as exact polynomial identities on an unbounded sequence of solutions. The three endpoint conditions in the original problem still involve the prime sums. [Original problem](https://mathoverflow.net/questions/212985)

## Two ratios with distinguishable growth

Use the original, unscaled difference $h=b-t$, and put
$$
X=\frac{b+t+1}{h},\qquad W=\frac{2(2p+1)}{h},\qquad Z=W^2-X^3.
$$
Let $s=P(p)/P(b)$, $r=C(p)/P(p)$, and $\delta=r-s$. Write $z_n=T(n)/P(n)$ and $w_n=\log n$. The explicit prime-sum estimates of Axler give $z_n=w_n-1/2+O(1/w_n)$. The identities $s=z_b-1$, $r=z_p-1$, and
$$
\frac{p(p+1)}{b(b+1)}=s\left(1+\frac{\delta}{1+s}\right)
$$
give $\delta=(\log s)/2+O((\log s)/s)$. Indeed $p>b$ for large $b$, $p\le P(p)=C(b)<b^2$, and $s\asymp\log b$. Hence $\delta=O(s)$ at first, which gives $\log(p/b)=(\log s)/2+O(1)$. Substitution gives $\delta=O(\log s)$ and then the stated error. [Axler, Theorems 1.1 and 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf)

Set $A=1-h^{-2}$. Direct expansion gives
$$
4s=X-2+A/X,\qquad
Z=4\delta(X^2-2X+A)+(2A-4)X+A^2/X+4h^{-2}.
$$
It follows that $X\sim4\log b$, $h=(2b+1)/(X+1)\sim b/(2\log b)$, and
$$
Z/X^2=2\log X-\log16+O((\log X)/X),\qquad W/X^{3/2}\longrightarrow1.
$$

## Leading term

Substitute $b=(h(X+1)-1)/2$, $t=(h(X-1)-1)/2$ and $p=(hW-2)/4$ in $4^d F$. The coefficient $H(X,W)$ of $h^d$ is nonzero. In the invertible linear coordinates $(b-t,b+t,2p)$ it is a nonzero homogeneous form dehomogenized in the first coordinate, up to invertible constant factors.

Write $H$ uniquely as a sum of monomials $X^a Z^j W^\epsilon$ with $\epsilon\in\{0,1\}$ by replacing $W^2$ with $X^3+Z$. Uniqueness also follows by separating the even and odd powers of $W$. A monomial has leading order
$$
2^j X^{a+2j+3\epsilon/2}(\log X)^j .
$$
The ordered pair $(a+2j+3\epsilon/2,j)$ identifies the monomial. The half-integer part determines $\epsilon$ and the remaining data determine $a$. The lexicographically largest pair therefore contributes a nonzero leading coefficient. Lower powers of $h$ are negligible because $h$ exceeds every fixed power of $X$. Consequently $F$ is asymptotic along large solutions to a nonzero constant times $h^d X^{a+2j+3\epsilon/2}(\log X)^j$. The exponent of $X$ is zero precisely when $H$ is constant, which occurs precisely when the original leading homogeneous part is a multiple of $(b-t)^d$. Every positive exponent is at least one. This proves both bounds.

## A bound uniform in integer polynomials

Suppose $F$ has integer coefficients and let $B=9^d\sum|F_{ijk}|$. For $b>33\cdot10^{12}$ set $L=\log X$. If
$$
L\ge\max\{100(d+1)^2,\,4B\},
$$
then $|F(b,t,p)|\ge h^d/(2\cdot4^d)$. Thus at fixed degree the coefficient size needed for an exact relation tends to infinity at least on the order of $\log\log b$.

For the details, use $X>116$, $(\log s)/2-0.02<\delta<0.52\log s$ and $\log b>s+1.50$ from the explicit prime-sum bounds. Since $X/5<s<X/4$, the displayed identity for $Z$ gives $2L-4<z=Z/X^2<3L$. For instance, its lower bound is $(2L-2\log5-0.08)(1-2/X)-4/X>2L-4$, and the terms independent of $\delta$ have negative sum. Thus $1<W/X^{3/2}<2$, and $h\ge e^{X/4}/X$. [Explicit estimates](PrimitiveCofactor.md)

The sum of absolute coefficients after both substitutions is at most $B$. Substituting for $4b,4t,4p$ costs at most $6^d$, and the binomial expansion of each $W^{2m+\epsilon}$ costs at most $2^{d/2}$. Each resulting monomial has weight $\omega=a+2j+3\epsilon/2\le3d/2$ and $j\le d/2$. Among the $h^d$ terms of largest weight $\omega_*$, the parity $\epsilon$ is fixed. After taking out $h^d X^{\omega_*}(W/X^{3/2})^\epsilon$, what remains is an integer polynomial in $z$ with nonzero leading coefficient. Its absolute value is at least $3/4$, since $z>L\ge4B$.

After division by $h^d X^{\omega_*}$, all lower weights in degree $d$ contribute at most $2B(3L)^{d/2}/\sqrt X$ in absolute value. The terms of lower $h$ degree contribute at most $2B(3L)^{d/2}X^{3d/2}/h$. Both bounds are less than $1/8$. Indeed $\log(3L)\le\sqrt L$, so $2B(3L)^{d/2}\le e^{L/10}$, and $X/4>(3d/2+2)L$ follows from $e^L>L^3/6$ at the stated threshold. Subtraction leaves at least $1/2$, proving the uniform bound.
