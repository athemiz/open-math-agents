# Locating a coincidence from the ratio of the two ranks

Let $P(x)$ be the sum of all primes at most $x$ and $C(b)=b(b+1)/2-P(b)$. At any positive equality $P(p)=C(b)$ with $p$ prime and $b$ the last nonprime summand, put $i=\pi(p)$, $j=b-\pi(b)$, $r=j/i$ and $L=\log p$. As $p$ grows through such coincidences,

$$
\log p=r^2+\frac52+\frac{\log r+3/2}{r^2}
       +O\left(\frac{(\log r)^2}{r^4}\right).
$$

In particular $p/e^{r^2}$ tends to $e^{5/2}$ along any unbounded sequence of coincidences. This applies to both sums before imposing triangularity.

## Expansion

Write $l=\log b$. The prime number theorem with its classical error term gives, with $z=1/\log x$,

$$
\pi(x)/x=z+z^2+2z^3+O(z^4),\qquad
2P(x)/x^2=z+\tfrac12 z^2+\tfrac12 z^3+O(z^4).
$$

The second expansion follows by partial summation, or integration by parts in $\int_2^x u/\log u\,du$. The same calculation to any fixed number of terms gives bounded remainders of the next order. Equality of the masses gives $b\sim p/\sqrt L$ and then $l=L-\frac12\log L+O(1/L)$. For the first equivalence use $C(b)\sim b^2/2$ and $P(p)\sim p^2/(2L)$; for the refinement use their first relative errors $O(1/l)$ and $O(1/L)$. [Johnston and Yang, estimates for the prime number theorem](https://arxiv.org/abs/2204.01980)

From the two expansions,

$$
\frac{2P(p)}{i^2}=L-\frac32-\frac{3}{2L}+O(L^{-2}),
\qquad
\frac{j^2}{2C(b)}=1-\frac1l-\frac{3}{2l^2}+O(l^{-3}).
$$

The product is $r^2$. Substituting $l$ gives $r^2=L-5/2-(\log L+3)/(2L)+O((\log L)^2/L^2)$. Replacing $L$ by $r^2+5/2+O(\log r/r^2)$ on the right gives the displayed inverse expansion.

## Separation between nearby coincidences

For two coincidences with $X\le p_1<p_2\le 2X$, let $d_k$ be the reduced denominator of $r_k$. The normalized-sum monotonicity gives $r_2>r_1$ once the ranks exceed the small initial exceptions. Thus $r_2-r_1\ge1/(d_1d_2)$. The expansion above has a uniform error $o(1)$ in $r^2=\log p-5/2+o(1)$, while $r_2+r_1=(2+o(1))\sqrt{\log X}$. It follows that

$$
d_1d_2\ \ge\ \left(\frac{2}{\log 2}-o(1)\right)\sqrt{\log X}.
$$

For any fixed $c<\sqrt{2/\log 2}$ a sufficiently large band $[X,2X]$ therefore contains at most one coincidence with $d\le c(\log X)^{1/4}$. For fixed $M$, successive coincidences whose reduced denominators are both at most $M$ have $\log(p_2/p_1)\ge (2-o(1))\sqrt{\log p_1}/M^2$ regardless of whether they lie in the same band. This follows by subtracting the two formulas with uniform absolute error $o(1)$. [Strict monotonicity of the normalized sums](../ranks/RankMonotonicity.md)

There is also a shrinking-window version. Let $V(L)=L^{3/5}(\log L)^{-1/5}$. There is an absolute $\delta>0$ such that, uniformly for two coincidences in $[X,2X]$,

$$
\frac{(2-o(1))\sqrt{\log X}}{d_1d_2}
\ \le\ \left(1+O\left(\frac{\log\log X}{(\log X)^2}\right)\right)
          \log(p_2/p_1)+O\left(e^{-\delta V(\log X)}\right).
$$

To see this write $\Pi(x)=\int_2^x du/\log u$ and $I(x)=\int_2^x u\,du/\log u$. Let $s$ be the large real solution of $D(s)=I(p)$ for $D(s)=s(s+1)/2-I(s)$. It exists uniquely since $D'(s)=s+1/2-s/\log s\asymp s$ in this range. The Vinogradov–Korobov prime number theorem and partial summation give errors $O(xe^{-cV})$ and $O(x^2e^{-cV})$ when replacing $\pi(x),P(x)$ by $\Pi(x),I(x)$ at $x$ with $V=V(\log x)$. Since $b,s\asymp p/\sqrt{\log p}$, the derivative bound transfers the mass error to $|b-s|\ll b e^{-c'V(L)}$, after absorbing logarithms in a smaller constant. Substituting in the ratio squared gives an error $O(e^{-\delta V(L)})$. [Johnston and Yang, Theorem 1.4](https://arxiv.org/pdf/2204.01980)

The smooth ratio squared is $F(L)=A(L)H(\lambda)$, where $\lambda=\log s$, $A=2I(p)/\Pi(p)^2$ and $H=(s-\Pi(s))^2/(2D(s))$. Direct logarithmic differentiation gives $A'=1+O(L^{-2})$, $H'=\lambda^{-2}+O(\lambda^{-3})$, and $\lambda'=1+O(1/L)$. These expansions follow by substituting the integration-by-parts expansions in the quotient rule with $\Pi'(x)=1/\log x$, $I'(x)=x/\log x$, and $\lambda'=p^2/(L s D'(s))$. Equivalently the expansions can be differentiated with controlled remainders because the differentiated integral remainders have these exact integrands. Therefore

$$
F'=1-1/\lambda+L/\lambda^2+O(L^{-2})
   =1+O((\log L)/L^2).
$$

Apply the mean value theorem between the two prime cutoffs in logarithmic coordinates, restore the two exponentially small errors, and use rational separation. In particular if $d_1d_2\le e^{\delta V(\log X)/2}$ then $\log(p_2/p_1)\ge(2-o(1))\sqrt{\log X}/(d_1d_2)$ uniformly within the band. These bounds leave open the possibility of a single new coincidence or of pairs with large denominators.
