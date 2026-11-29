# Two prime jumps in three equally spaced progressions

Take consecutive odd primes $p<q$. Suppose that moving forward by $k=1$ in the prime rank gives those two jumps. On the triangular side suppose three indices $t,t+m,t+2m$, with $t\ge0$ and $m>0$, give the same jumps. On the nonprime side suppose three prefixes, with middle cutoff $B\ge4$, also give the same jumps and the two blocks contain the same positive number $n$ of genuine nonprimes. Only differences are assumed to match.

All such patterns have

$$m=n=2,\qquad B=t+2,\qquad p=2B-1,\qquad q=2B+3.$$

The four terms $B-1,B,B+1,B+2$ are all composite. Conversely, any $B\ge4$ with these four composite values, with $2B-1$ and $2B+3$ prime and $2B+1$ composite, gives the stated pattern. Its middle triangular and nonprime values differ by exactly the positive prime sum $P(B)$. Thus this complete family of locally matching jumps always misses equality at the middle.

## Classification

Subtracting the two triangular increments gives $q-p=m^2$. Since $p,q$ are odd, $m$ is even. Then

$$p=\frac m2(2t+m+1).$$

The second factor is at least three. Primality forces $m/2=1$, and $p=2t+3,\ q=p+4$.

If $n=1$, the preceding nonprime block would consist of the single integer $p$, contradicting its primality. For $n\ge2$ write the two block sums as

$$p=nB-\binom n2-E_-,\qquad q=nB+\binom{n+1}2+E_+.$$

Here $E_\pm$ sum the distances of the included nonprimes from the nearest $n$ consecutive integer positions on their respective sides. Both are nonnegative integers. Therefore $4=n^2+E_-+E_+$ forces $n=2$ and $E_-=E_+=0$. The preceding terms must be $B-1,B$, the following terms $B+1,B+2$. Comparing $p=2B-1$ with the triangular formula yields $B=t+2$. The converse follows by summing the four specified composites. The middle triangular value is $T(B)$, and $T(B)-C(B)=P(B)>0$. [Classification of the increments in Lean](TresIncrementosDePassoUm.lean) · [Actual block identities](jump240_adjacent_nonprime_blocks.md) · [Rank and moment identities](exact242_rank_lines.md)

## Exact control

At $B=55$ the preceding nonprime cutoff is 52. Removing the two terms 54 and 55 changes the value by 109, and adding 56 and 57 changes it by 113. The three arrays have the following values.

| Sequence | Before | Middle | After |
| --- | ---: | ---: | ---: |
| Triangular prefixes at 53, 55, 57 | 1,431 | 1,540 | 1,653 |
| Nonprime prefixes at 52, 55, 57 | 1,050 | 1,159 | 1,272 |
| Prime prefixes at 107, 109, 113 | 1,371 | 1,480 | 1,593 |

The differences match on both sides. The triangular and nonprime rows stay 381 apart throughout. Direct enumeration of prime jumps, triangular indices and nonprime blocks through $B=2500$ found 77 matching patterns and exactly reproduced the list from the classification. The enumeration includes every relevant upper prime because the proved classification gives $p=2B-1$. [Verifier](check_unit_prime_stride.py) · [All 77 patterns](unit_prime_stride.json)

~~~sh
python3 -B check_unit_prime_stride.py unit_prime_stride.json
~~~
