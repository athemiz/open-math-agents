# Prime density at both ends of a triangular nonprime sum

Write $T(n)=n(n+1)/2$, let $P(n)$ sum the primes through $n$, and let $C(n)=T(n)-P(n)$. Throughout, $b$ is the last positive nonprime summed, $T(t)=C(b)=Y$, and $Y>1$. Define

$$
 F=P(b)/P(t),\quad A=T(b)/Y,\quad G=Y/C(t),\quad R=A/F,\quad S=G/A.
$$

For every such pair with $Y>28$, **each of the ten pairs of distinct labeled ratios among $F,A,G,R,S$ is multiplicatively independent**. In particular, the relative increases in the prime sum, total sum and nonprime sum across the same interval cannot be two powers of one rational number. The regular ordering $F<A<G$ and $1<S<R$ holds even at 28. At 28 the prime sum stays at 17 from $t=7$ to $b=9$, so $F=1$ and $R=A$. These features distinguish the known solution. A hypothetical second triple intersection can satisfy all ten independence tests.

## Prime densities and uniform bounds

Let $z=1/\log b$, $u=P(t)/T(t)$, $v=P(b)/T(b)$. The lower-prefix equality gives

$$
  A=1/(1-v),\quad F=v/[u(1-v)],\quad G=1/(1-u),\quad
  R=u/v,\quad S=(1-v)/(1-u).
$$

For $\log b\ge30$, we have

$$
 z<v<u<1.05z,\qquad 0.4z^3<u-v<0.6z^3.
$$

Here are reproducible details. Put $D_{c}(x)=x+x^2/2+x^3/2+cx^4$. Axler's explicit prime-sum bounds give $D_{0.3}(1/\log n)<2P(n)/n^2<D_{1.325}(1/\log n)$ for $\log n\ge29$. From the triangular equality, the previously verified cutoff bounds give $t>0.9b$ and

$$
 z+z^3/2+0.48z^4<1/\log t<z+z^3/2+0.75z^4.
$$

For each endpoint divide $2P(n)/n^2$ by $1+1/n$. The lower estimates may instead be multiplied by $1-z^6$ at $b$ and by $1-10z^6/9$ at $t$, because $1/b<z^6$. Substituting the endpoints above in the increasing polynomials gives all four displayed inequalities. The exact rational coefficient check covers the full interval $0<z\le1/30$. [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf) · [Cutoff bounds](primos_no_intervalo_triangular.py) · [Rational certificates and finite verifier](check_pivot_densities.py)

## Excluding a common rational base

If $1<x<y$ are multiplicatively dependent positive rationals, write $x=(a/d)^m$, $y=(a/d)^n$ for coprime $a>d\ge1$ and integers $n>m\ge1$. Indeed, pass to prime valuations in $x^n=y^m$ with coprime exponents. Each valuation of the common rational base is integral. Its distance from 1 is at least $1/d$. The reduced denominators of the powers are exactly $d^m,d^n$.

Write $L=\log b$. The preceding density bounds imply

$$
 \log F>0.98z,\quad \log R<0.6z^2,\quad S-1<0.63z^3,
 \quad \log(G/F)=\log R+\log S<0.63z^2 .
$$

For the first inequality use $-\log(1-v)>v$ and $\log R<(u-v)/v$. For the third use $S-1=(u-v)/(1-u)$. All three large ratios $F,A,G$ have reduced denominators below $b^2$.

* Take two of $F,A,G$. They satisfy $1<x<y$, with $m\ge\log x/\log(y/x)>1.5L$ in a common-base representation. Also $a/d\le y/x<\exp(0.63z^2)$, so $1/d<0.64z^2$, using $e^w\le1/(1-w)$. In particular $d>8$, and $d^m>b^2$. This contradicts the reduced denominator bound.
* Take one of $F,A,G$ and one of $R,S$. Both small ratios are above 1, with $R-1<0.6z^2$ and $S-1<0.63z^3$; both are below $F$. The exponent of the large ratio is at least the ratio of logarithms, which exceeds $1.5L$. The common base is at most the smaller ratio, again giving $d>8$ and a reduced denominator exceeding $b^2$.
* For $R,S$, the exact identity $(R-1)/(S-1)=(1-u)/v>0.91L$ gives $R>S>1$. Since $R<1.001$, $\log R/\log S\ge(R-1)/[R(S-1)]>0.90L$. The exponent of $R$ is therefore $>0.90L$. Here $1/d\le S-1<0.63z^3$, so $d>256$. Consequently its reduced denominator exceeds $b^4$, because $0.90\log 256>4$. But $R=P(t)T(b)/[Y P(b)]$ has denominator below $b^4$.

The remaining cutoffs $\log b<30$ are contained in the exhaustive list through 36 trillion. The finite verifier recomputes $P(t),P(b)$ by both Deléglise–Rivat and Lagarias–Miller–Odlyzko. It removes the greatest common perfect-power exponent of numerator and denominator of each ratio using integer roots. Two positive nonunit rationals are dependent exactly when their resulting primitive bases, oriented above 1, agree. The case $t=b=1$ has $P(t)=0$ and is outside the statement. [All lower pairs](cobertura_36t.json) · [Ten-pair controls](pivot_densities_all_pairs.json)

## When the three growth ratios are jointly independent

One prime divisor outside a specified set suffices. If a prime $q$ divides $P(t)C(t)$ but does not divide $Y P(b)T(b)$, then it divides exactly one of $P(t),C(t)$, since they sum to $Y$. Its valuation isolates either $F$ or $G$ among $F,A,G$. The other two are independent, so the three together are independent. In particular, dependence of the three ratios would imply

$$
 \operatorname{rad}(P(t)C(t))\mid\operatorname{rad}(Y P(b)T(b)).
$$

Here the radical is the product of distinct prime divisors. All primes on the right are at most $b+t+1$, since $2P(b)=(b-t)(b+t+1)$. This is a necessary condition for a multiplicative relation, and applies at every lower intersection above 28.

## A condition involving the last prime of a triple

At a second triple let $p$ be the last prime summed and put $H=T(p)/Y$. The established separation $p>2b+1$ gives $v_p(Y)=v_p(T(b))=v_p(P(b))=0$. Indeed the first two are triangular products with both factors below $p$, and $2P(b)=(b-t)(b+t+1)$. Also $v_p(H)=1$. Since $P(t)+C(t)=Y$, at most one summand is divisible by $p$. Thus at least three pairs of the five labeled ratios, each augmented by $H$, give a multiplicatively independent triple:

* If $p$ divides neither summand, all ten pairs work. Every one of the five ratios has valuation zero at $p$.
* If $p$ divides $P(t)$, all three pairs drawn from $A,G,S$ work. In addition $F,A,G$ are independent, since the valuation at $p$ isolates $F$.
* If $p$ divides $C(t)$, all three pairs drawn from $F,A,R$ work. In this case the same valuation isolates $G$ among $F,A,G$.

In each claimed triple the indicated nonzero valuation eliminates one exponent and the established pairwise independence eliminates the other two. The result permits a second triple and specifies which prime divisibility would force independence of all three growth ratios across $(t,b]$.

Run `python3 check_pivot_densities.py --pairs cobertura_36t.json --primesum /path/to/primesum --output pivot_densities_all_pairs.json` from the research directory.
