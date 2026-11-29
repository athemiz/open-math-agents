# Ten strictly increasing integer labels for the triple coincidences

At a triple coincidence $Y=T(t)=C(B)=P(p)$, let $j=B-\pi(B)$ and $J=\pi(p)$ be the counts of the nonprime and prime terms. Put $D=t-j$. For **any two distinct triple coincidences** in increasing order,

$$
 D_2-D_1\ge1,\qquad J_2-J_1\ge10(D_2-D_1)+1.
$$

Thus for each fixed integer $1\le m\le10$, the single integer $J-mD$ identifies at most one triple coincidence, at any height. For $m=1$ this is the number of nonprimes in $(t,B]$ plus the number of primes in $(t,p]$. At 28 the two counts are 2 and 1, respectively. Across two large coincidences we have the stronger bound

$$
 J_2-J_1>\frac{\sqrt{\log t_1}}{0.53\cdot1.035}(D_2-D_1).
$$

## Interpolated true prefix sums

For a real $x>0$, interpolate the strictly increasing nonprime and prime prefixes linearly in their integer ranks and invert each interpolation at $T(x)$. Write $U(x),V(x)$ for the resulting real ranks. The slopes of the original interpolations are the actual nonprime and prime summands. Hence away from their discrete vertices,

$$
 U'(x)=(x+1/2)/B(x),\qquad V'(x)=(x+1/2)/p(x),
$$

where $B(x),p(x)$ are the first cutoffs reaching the target. Both maps are continuous and piecewise differentiable with finitely many vertices on any bounded interval of positive $x$. At a triple they take integer values $j,J$. [Definition of the inverse ranks](DiscrepancyAtTriangularIndices.md)

Let $L=\log x\ge30.5$. All three bounds below concern the actual first-cutoff functions throughout the real interval:

$$
 x+1/2<B(x)\le x(1+0.53/L),\qquad p(x)\le1.035x\sqrt L.
$$

For the lower bound on $B(x)$, the prime sum through $\lfloor x\rfloor$ exceeds $(x-1)^2/(2L)>x+1$. Subtract it from the bound $T(x+1)$ for the total prefix at $\lfloor x+1/2\rfloor$. For the upper bound set $n=\lfloor x(1+0.53/L)\rfloor$ and $z=1/L$. We have $n\ge x(1+0.529z)$ since $1/x<0.001z$. Axler's bounds imply $1/\log n<2P(n)/n^2<1/\log n+0.52/(\log n)^2$ in the range used here. Therefore

$$
 2C(n)/x^2>(1+0.529z)^2(1-z-0.52z^2)>1+0.01z>1+1/x.
$$

This puts $B(x)\le n$. For the prime cutoff take $n=\lfloor1.035x\sqrt L\rfloor\ge1.034x\sqrt L$. Since $(\tfrac12\log L+\log1.035)/L<0.06$ on $[30.5,\infty)$, we get $2P(n)/x^2>1.034^2/1.06>1+1/x$. The elementary comparisons and the underlying prime-sum polynomials are checked with rational arithmetic. [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf) · [Verifier](check_pivot_levels.py)

Write $D(x)=x-U(x)$. These bounds give $0<D'(x)<0.53/L$ and $V'(x)>1/(1.035\sqrt L)$ wherever the derivatives exist. In particular $V'(x)/D'(x)>\sqrt L/(0.53\cdot1.035)>10$. Integrate the two inequalities, using the starting logarithm in the ratio bound. At the triple endpoints the differences are integers, which gives the two integer inequalities.

## Joining to 28

The triangular index $x_*=18,804,014,192,964$ has $\log x_*>30.5$. It is a genuine lower hit with $B_*=19,124,668,901,030$. Here $D(x_*)=326,639,892,962$ and $V(x_*)=3,391,396,915,787-38,766,980,862,476/106,016,100,865,679$. Thus $D(x_*)>2$ and $V(x_*)-10D(x_*)>0$. At 28, $D=2$ and $J-10D=-15$. The finite verification already covers $T(x_*)$, so every subsequent triple has $x>x_*$. These comparisons and strict monotonicity across the remaining interval prove the result also for pairs starting at 28. None of the ten labels is forced to equal its value at 28 at a later coincidence. [Anchor and prime counts](pivot244_controls.json) · [Finite coverage](ContinuousCoverage36200.md)
