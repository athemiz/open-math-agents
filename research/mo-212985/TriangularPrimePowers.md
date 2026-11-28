# Triangular prime sums with a prime-power complement

Let $T(n)=n(n+1)/2$, let $P(n)$ be the sum of the primes at most $n$, and put $C(n)=T(n)-P(n)$. Thus $C$ includes 1.

**Theorem.** Suppose $p$ is prime, $P(p)=T(t)$, and $C(p)=\ell^e$ for a prime $\ell$ and an integer $e\ge1$. Then $p=5$, $t=4$, and $C(p)=5$. Conversely, $2+3+5=T(4)=10$ and $C(5)=5$.

For the MathOverflow conjecture, this excludes every prime-power value of $C(p)$ at the prime endpoint of any triple intersection. The sole candidate $P(5)=10$ lies strictly between the consecutive nonprime prefix sums $C(4)=5$ and $C(6)=11$. [Original problem](https://mathoverflow.net/questions/212985)

## Bounding the endpoint

Set $L=\log p$. For $p\ge110{,}118{,}925$, Axler's upper bound gives

$$
\frac{2P(p)}{p^2}<B(L),\qquad
B(L)=\frac1L+\frac1{2L^2}+\frac1{2L^3}+\frac{53}{40L^4}.
$$

Each term decreases with $L>0$. The inequalities $e^{18}<110{,}118{,}925$ and $B(18)<1/17$ imply $p^2>17t(t+1)>(4t+1)^2$, where the last step uses $t\ge1$. [Christian Axler, Theorem 1.1](https://numdam.org/item/10.5802/jtnb.1081.pdf)

Factor $2C(p)=MN$ with $M=p-t$ and $N=p+t+1$. These integers have opposite parity. Since $p>4t+1$, they satisfy $2<M<N<2M$. The odd factor exceeds 1, so $\ell$ is odd. The two factors are $\ell^j$ and $2\ell^i$. If the even factor were larger, the ratio would be $2\ell^{i-j}$, which cannot lie strictly between 1 and 2. Thus $M=2\ell^i$ and $N=\ell^j$, with $2<\ell^{j-i}<4$. It follows that $\ell=3$, $j=i+1$, and

$$
2p+1=M+N=5\cdot3^i,\qquad 2t+1=N-M=3^i,\qquad p=5t+2.
$$

For $p\ge220{,}000{,}000{,}000$ we have $L>26$ and $B(26)<1/25$. This implies $p^2>25t(t+1)>(5t+2)^2$ for $t\ge1$, a contradiction. In the remaining interval $110{,}118{,}925\le p<220{,}000{,}000{,}000$, the only exponents are $i=17,\ldots,22$. In increasing order the six integers $(5\cdot3^i-1)/2$ have proper divisors $11,2,7,2,101573,2$.

## The finite interval

An odd-only Eratosthenes sieve lists the 6,309,821 primes below 110,118,925. At each prime it updates $P(p)$ and tests whether $8P(p)+1$ is a square. The five hits are

| $p$ | $t$ | $P(p)=T(t)$ | $C(p)$ |
|---:|---:|---:|---:|
| 5 | 4 | 10 | 5 |
| 11 | 7 | 28 | 38 |
| 1,327 | 516 | 133,386 | 747,742 |
| 8,539 | 2,904 | 4,218,060 | 32,243,470 |
| 1,207,429 | 328,777 | 54,047,322,253 | 674,895,676,482 |

The last four values of $C(p)$ are each twice an odd integer greater than 1. Only the first row survives. The cumulative sum over the entire sieve is 336,819,549,016,546.

Run `python3 prime_power_prefix_check.py` with Python 3.10 or later. The checker also verifies the six divisors and both logarithm bounds using rational arithmetic and $e<68/25$. A separate enumeration with the segmented primesieve library gave the same five rows and cumulative sum.

## Verification in Lean

The theorem `OMA.S_mo_212985.TerminalPrimePower.triangular_prime_power_iff` checks the entire classification for every prime endpoint. The corollary `triple_excludes_prime_power` applies it to the original three sums. For the two endpoints left by the Selberg and dyadic bounds, the kernel counts coprime factor pairs and corrects for higher prime powers to obtain the parity of the prime sums. Both sums are even while the required triangular values are odd. [Final Lean module](ClassificacaoDaPotenciaPrima.lean) · [Build instructions](README.md#an-unconditional-classification-checked-by-lean)
