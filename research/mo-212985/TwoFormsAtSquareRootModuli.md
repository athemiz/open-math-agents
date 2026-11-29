# Two positive forms of the prime and nonprime excesses

At a triangular index $t$, let $E_C,E_P$ be the excesses of the first genuine nonprime and prime prefix sums that reach $T(t)$. Both are nonnegative integers. Put $R=E_C+E_P$. Let $N_X$ be the number of exact intersections with $X\le t<2X$, and $K_X$ the number with $R\le H$, where $H=\lfloor X e^{-cF}\rfloor$, $L=\log X$ and $F=L^{3/5}(\log L)^{-1/5}$. For sufficiently small fixed $c>0$, the proved discrepancy bound implies $K_X\sim H^2/(4X\sqrt L)$. [Area of the canonical triangle](DensityHeuristicAtExactPrimePrefixes.md)

The following reduction permits all the positive near coincidences counted by $K_X$. It uses auxiliary prime moduli individually smaller than $\sqrt X$. Form the integers

$$
 A_1=E_C+E_P,\qquad A_2=E_C+2E_P.
$$

When $0<R\le H$, both forms are positive and at most $2H$, including when just one excess vanishes. Take $Q\sim A_0(H/\sqrt X)L^{3/4}$, with $A_0>1/2$, and let $\mathcal Q$ consist of the $J$ primes in $[Q,2Q]$. For a prime $q$ write

$$
 \psi_q(a)=\frac{q{\boldsymbol 1}_{q\mid a}-1}{q-1}
 =\frac{1}{q-1}\sum_{j=1}^{q-1}\exp(2\pi ija/q),
 \qquad w(a)=\frac1J\sum_{q\in\mathcal Q}\psi_q(a).
$$

Define $Z_X=\sum_{X\le t<2X,\ R(t)\le H}w(A_1(t))w(A_2(t))$. Then

$$
 N_X-o(1)\ \le\ Z_X\ \le\ N_X+\frac{1}{4A_0^2}+o(1).
$$

In particular, eventual absence of intersections is equivalent to $\limsup Z_{2^m}<1$ as $m\to\infty$. If $Q/[(H/\sqrt X)L^{3/4}]\to\infty$ and $\log Q\sim L/2$, the sharper identity $Z_X=N_X+o(1)$ holds.

To see the bounds, $\psi_q(0)=1$ for every $q$. At a false pivot neither form is zero. As $Q^3>2H$ eventually, each form has at most two distinct prime divisors from $\mathcal Q$. Therefore
$$
 -\frac1{Q-1}\le w(A_i)\le \frac2J .
$$
For each false pivot the product is at least $-2/[J(Q-1)]$ and at most $\max(4/J^2,(Q-1)^{-2})$. Sum over at most $K_X$ false pivots and use $J\sim2Q/L$ and the asymptotic for $K_X$. The total possible downward error is $O(1/L)$ at the nominal scale. If an intersection occurs in arbitrarily large dyadic intervals, its unit contribution forces the limsup to be at least 1. With none eventually, the upper bound is strictly smaller than 1.

These elementary estimates establish the equivalence. Proving the strict limsup for the actual prefix sums still requires a signed correlation estimate. In the two frequencies the phase is $jA_1/q+kA_2/r$, summed at the genuine triangular pivots with $R\le H$. Results about the distribution of primes in ordinary residue classes do not evaluate this weighted sum over two inverse prefix cutoffs. A proof of the limsup would imply finiteness. To establish uniqueness by this route, one would also need an effective threshold and verification through that threshold.

As a finite control, at $2048\le t<4096$, $H=630$ and $Q=23$, the canonical triangle contains 18 genuine pivots. Twelve false pivots have positive filter weight and six have negative weight. Their total is $739943/170755200$. The smaller control $4\le t<8$ includes the exact intersection at $t=7$, whose weight is 1. All weights were checked as rational numbers, including by expanding the independent two-prime average. [Verifier](verify_translated_prime_filters.py) · [Exact control data](translated_prime_filters.json)

