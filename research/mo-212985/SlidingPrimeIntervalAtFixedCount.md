# The sliding interval at a fixed number of primes

Write $p_i$ for the $i$-th prime, $S_i=\sum_{j\le i}p_j$ and $T(b)=b(b+1)/2$. Fix the number $m$ of primes in $(B,p]$. In the gap $p_i<B<p_{i+1}$, a prime/nonprime overlap must use upper prime $p_{i+m}$. Its exact criterion is

$$
T(B)=S_i+S_{i+m},\qquad p_i<B<p_{i+1}.
$$

The triangular condition is separately $S_{i+m}=T(t)$. In particular, extending $T$ to real numbers gives a single possible real cutoff $\rho_i=T^{-1}(S_i+S_{i+m})$ per gap.

The actual sum of the intervening $m$ primes is the sliding sum

$$
W_m(i)=S_{i+m}-S_i
=S_m+\sum_{j=1}^{i}(p_{m+j}-p_j).
$$

Its increment is $p_{i+m+1}-p_{i+1}>0$ when $m>0$. At an exact overlap the identity $W_m(i)=T(B)-2S_i$ holds. The two sides therefore vary according to different sets of gaps and starting prime sums.

## Two eligible gaps in genuine data

The same positive $m$ can admit two different gaps after imposing the real cutoff condition, even when one gap contains an exact prime/nonprime overlap. Take $m=84$.

| $i$ | Lower prime gap | Upper prime $p_{i+84}$ | $S_i$ | $S_{i+84}$ | $S_i+S_{i+84}$ |
| ---: | --- | ---: | ---: | ---: | ---: |
| 80 | $(409,419)$ | 971 | 14,697 | 72,179 | 86,876 |
| 81 | $(419,421)$ | 977 | 15,116 | 73,156 | 88,272 |
| 82 | $(421,431)$ | 983 | 15,537 | 74,139 | 89,676 |
| 83 | $(431,433)$ | 991 | 15,968 | 75,130 | 91,098 |

The first relaxed cutoff lies in $(416,417)$, between two consecutive triangular levels. The row $i=82$ gives the integer cutoff $B=423$, and $P(983)=C(423)=74{,}139$. This value lies strictly between two consecutive triangular numbers. Thus this example concerns the relaxed selection of an eligible gap.

The real-prime sliding sums in the four rows have consecutive increments $558,562,560$. The exact residual $T(p_i)-S_i-S_{i+84}$ takes the values $-3031,-282,-845,1998$, in that order. Thus the increment of the sliding sum can increase and then decrease, and the residual can reverse direction near a true overlap. The verifier reconstructs the prime list by trial division. [Verifier](check_sliding_prime_interval.py)

## The relaxed phase can increase near its cutoff at arbitrary heights

Take an arbitrarily large true lower prime $p_i$ with $p_{i+1}-p_i\le600$, using Maynard's bounded-gaps theorem. Choose the upper ordinal $\ell$ from below, so that

$$
S_\ell\le T(p_i)-S_i<S_{\ell+1},
\qquad m=\ell-i.
$$

The prime number theorem gives $m>0$ for large $i$ and $p_\ell\sim p_{\ell+1}\sim p_i\sqrt{\log p_i}$. With this same $m$ at both $i$ and $i+1$, the first relaxed cutoff satisfies

$$
p_i-O(\sqrt{\log p_i})\le \rho_i\le p_i.
$$

Indeed the error in the sum is between zero and $p_{\ell+1}$ and the derivative of $T$ near $p_i$ is $\sim p_i$. The exact increase in the target $S_i+S_{i+m}$ is $p_{i+1}+p_{\ell+1}$, so $\rho_{i+1}-\rho_i\sim\sqrt{\log p_i}$. Thus $\rho_{i+1}-p_{i+1}>\rho_i-p_i$ on this subsequence. The increase occurs within $O(\sqrt{\log p_i})$ of the phase crossing, for a fixed $m$ in each adjacent comparison and with $m$ growing along the subsequence. [Maynard, Small gaps between primes](https://arxiv.org/abs/1311.4600)

## An upper obstruction for a pair of exact three-way overlaps

Suppose two three-way overlaps at the same $m$ have indices $(B_0,p_0,t_0)$ and $(B_1,p_1,t_1)$, where $B_0<B_1$. Put $K=\pi(p_1)-\pi(p_0)=\pi(B_1)-\pi(B_0)$, $a=(t_1-t_0)/K$ and $L=\log B_0$. For all sufficiently large $B_0$, any triangular prime prefix strictly between the two upper endpoints must occur at an increment $q$ divisible by

$$
\frac{K}{\gcd(K,t_1-t_0)}.
$$

Its existence also requires the genuine upper prime span to satisfy

$$
p_1-p_0\ \ge\
\frac{Ka^2}{2}+\frac K4(\log K+\log\log K)-O(K).
\tag{1}
$$

In particular a pair with $\gcd(K,t_1-t_0)=1$ is consecutive among all triangular prime prefixes. The same holds for pairs whose upper span lies below the right side of (1) by more than the absolute error.

For the proof, the fixed-$m$ confinement argument gives $B_1-B_0=B_0^{o(1)}$, $t_1-t_0=O(B_1-B_0)$ and $K=B_0^{o(1)}$. Corollary 1.3 of Guth–Maynard applied with length $p_0^{3/5}$ therefore gives $p_1-p_0\le p_0^{3/5}$ for large $B_0$. For an intermediate upper triangular prefix the two slopes $\Delta t/q$ and $(t_1-t_0-\Delta t)/(K-q)$ are ratios of actual mean upper primes to mean triangular summands. Both are $p_0/(t_0+1/2)+O(p_0^{-1/3})$. Their denominators are at most $K$, so their difference, if nonzero, has magnitude at least $1/K^2$. They consequently coincide with $a$. Thus $t=t_0+a q$ is an integer only for the stated multiples. [Prime interval confinement](MultiplicityByPrimeIntervalLength.md), [Guth–Maynard, Corollary 1.3](https://arxiv.org/html/2405.20552v1)

Let $\mu_L,\mu_R$ be the means of the first $q$ and last $K-q$ actual upper primes between $p_0$ and $p_1$. Exact triangular increments now give

$$
\mu_L=a(t_0+1/2)+a^2q/2,\qquad
\mu_R=a(t_0+1/2)+a^2(K+q)/2.
$$

It follows that $(\mu_L-p_0)+(p_1-\mu_R)=p_1-p_0-Ka^2/2$. For $s$ primes counted from either endpoint, Brun–Titchmarsh implies that the $j$-th distance plus one is at least $(j/2)\log j$. Substituting this back into the logarithm gives a mean distance at least $s(\log s+\log\log s)/4-O(s)$, with the bounded cases interpreted separately. Summing for $s=q,K-q$ gives at least $K(\log K+\log\log K)/4-O(K)$. Indeed $\sum s\log s\ge K\log(K/2)$, and in the double logarithm the terms $s\ge\sqrt K$ have $\log\log s\ge\log\log K-\log 2$, while the remaining weight is $O(\sqrt K)$. This proves (1). As $a^2\sim L$, the principal term is half the usual upper-prime gap scale times $K$. [Montgomery–Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

There is also an exact parity check for the permitted intermediate ranks. If $d=\gcd(K,t_1-t_0)$, $u=(t_1-t_0)/d$ and $v=K/d$, an intermediate prefix at $q=\lambda v$ must satisfy

$$
\lambda u(2t_0+\lambda u+1)\equiv2\lambda v\pmod4.
$$

This uses the fact that the $q$ added upper primes are all odd. The estimate (1) and the congruence constrain the interval between a prospective pair. Excluding a pair with no intermediate triangular prime prefix still requires information at its two endpoints.
