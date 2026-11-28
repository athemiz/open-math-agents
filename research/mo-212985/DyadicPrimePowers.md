# A necessary condition for a second triple intersection

Let $P(p)$ be the sum of primes through $p$, $T(t)=t(t+1)/2$, and $C(p)=T(p)-P(p)$ the sum of positive nonprimes through $p$, including 1.

**Theorem.** Suppose $p$ is prime and $P(p)=T(t)$. If $2^{21}$ does not divide $C(p)$ and $C(p)$ has at most one distinct odd prime divisor, then $(p,t)$ is either $(5,4)$ or $(11,7)$. Both occur. The corresponding values of $P(p)$ are $10$ and $28$, and the complements are $5$ and $38$.

**Consequence for the original problem.** Within this class, 28 is the unique common value of all three prefix sums. Indeed $C(4)=5<10<11=C(6)$, while $T(7)=P(11)=C(9)=28$. Every further triple intersection requires either two distinct odd prime divisors of $C(p)$ or $2^{21}\mid C(p)$. [Problem on MathOverflow](https://mathoverflow.net/questions/212985)

## The factorization

The case where $C(p)$ is an odd prime power, or a power of 2 with positive exponent, is covered separately. It contributes only $p=5$. The finite check below also includes $C(p)=1$, and $C(p)>1$ throughout the analytic range. We can therefore write $C(p)=2^a r^k$, with $1\le a\le20$, $r$ an odd prime and $k>0$. [Prime-power classification](TriangularPrimePowers.md)

For $p\ge905\,238\,547$, set $L=\log p$ and $H=2P(p)/p^2$. Here $L>20$. With $u=1/L$, Axler's Theorems 1.1 and 1.2 give
$$
u+u^2/2+u^3/2+3u^4/10 < H < u+u^2/2+u^3/2+53u^4/40.
$$
In particular $H<1/17$. Since $2P(p)=t(t+1)$ and $t\ge1$, this gives $p^2>17t(t+1)>(4t+1)^2$. [Axler, *On the sum of the first n prime numbers*](https://numdam.org/item/10.5802/jtnb.1081.pdf)

Write $M=p-t$, $N=p+t+1$. The factors in $MN=2C(p)$ have opposite parity and satisfy $1<M<N<2M$. Set $q=2^{a+1}$. The even factor is $q r^i$ and the odd factor is $r^j$. Necessarily $j>i$, since otherwise the even factor is at least twice the odd one. Put $v=r^d$ with $d=j-i>0$. Adding and subtracting the two factors gives
$$
2p+1=(q+v)r^i,\qquad 2t+1=|q-v|r^i.
$$
Thus $q/2<v<2q$ and $q+v>4|q-v|$. Also $q$ is divisible by 4 and $2p+1\equiv3\bmod4$, so $r\equiv3\bmod4$ and $i+d$ is odd.

## Bounding the exponent

For each pair $(q,v)$ put $y=(q+v)^2/(q-v)^2$. The exact identities
$$
\frac{T(p)}{T(t)}=y+\frac{y-1}{4t(t+1)},\qquad
H=\frac{1+1/p}{y}+\frac{1/y-1}{4p^2}
$$
allow the exponent $i$ to be tested without constructing $r^i$.

For $L\ge20$, the displayed bounds on $H$ imply $1/L<H<1/(L-1)$. Thus $L-1<T(p)/T(t)<L+1$, since $T(p)/T(t)=(1+1/p)/H$. The positive correction to $y$ in the first identity is less than 1, using $t(t+1)>p^2/L$ and $y<L+1$. Hence $y-1<L<y+2$. The number
$$
L_0=i\log r+\log(q+v)-\log 2=\log(p+1/2)
$$
lies between $y-1$ and $y+3$. This bounds $i$ to a finite interval for each shape. For the final test, $0<L_0-L<1/(2p)$ and $|H-1/y|<2/p$. Since $e^L>L^6$ for $L\ge20$, outward rational bounds for $L$ and the two bounds for $H$ give a test using rational arithmetic. The code uses a lower enclosure $l$ of $L_0$ and subtracts $1/(l-1)^6$ to obtain a lower enclosure of $L$.

There are 161,693 shapes $(a,r,d)$ after the size and congruence tests. Three candidates survive the bounds on $H$.

| $a$ | $r$ | $d$ | $i$ | $p$ | Proper divisor of $p$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 11 | 1 | 16 | 436,522,433,703,935,529 | 3 |
| 16 | 183,763 | 1 | 2 | 5,315,806,397,303,557 | 137 |
| 19 | 763,183 | 1 | 2 | 527,627,967,069,909,575 | 5 |

## Small endpoints and reproduction

A segmented sieve examined all 46,263,164 primes below 905,238,547. Their sum is 20,372,548,091,978,929. Exactly six prime endpoints have $8P(p)+1$ square. The following divisors certify why each of the last four endpoints falls outside the class.

| $p$ | $t$ | $C(p)$ | Relevant odd primes |
|---:|---:|---:|---|
| 5 | 4 | 5 | 5 |
| 11 | 7 | 38 | 19 |
| 1,327 | 516 | 747,742 | 461 and 811 |
| 8,539 | 2,904 | 32,243,470 | 5 and 7 |
| 1,207,429 | 328,777 | 674,895,676,482 | 3 and 19 |
| 767,241,479 | 171,790,983 | 279,573,672,926,725,824 | 3 and 23 |

Run `python3 cofator_binario_do_prefixo.py --integer-logs` with Python 3.10 or later and the adjacent `prime_power_prefix_check.py`. This verifies both ranges including the divisors in the tables. The logarithms are enclosed using rational Taylor series for the full calculation. A second program with a different logarithm grid and a narrower bound on $L_0$ independently recovered the three candidates for $2\le a\le20$. The one shape at $a=1$ also has a short direct check. In that case $q=4$, $v=3$, and $p=7t+3$. Axler's Corollary 3.4 and Theorem 1.1 give $49<\log p<50$. Only $i=44$ lies in that interval, and $2377$ divides $(7\cdot3^{44}-1)/2$.

To repeat the independent large-endpoint check, run `python3 auditar_cofator_binario_do_prefixo.py --output audit.json`. A second enumeration of the finite interval used the segmented primesieve library and the independent test $s(s+1)=2P(p)$ with $s=\lfloor\sqrt{2P(p)}\rfloor$. It returned the same six endpoints and prime sum.
