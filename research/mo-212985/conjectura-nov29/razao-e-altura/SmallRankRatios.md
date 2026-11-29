# Two possible common sums when the rank ratio is at most six and its denominator at most ten

Let $P_i$ sum the first $i$ primes and $C_j$ sum the first $j$ positive nonprimes, including 1. At any height, if $P_i=C_j>0$, $j/i\le6$, and the reduced denominator of $j/i$ is at most 10, then

$$P_i=C_j\ \in\ \{5,28\}.$$

Both values occur. Only 28 is triangular. In particular a second triple with $j\le6i$ must satisfy $i/\gcd(i,j)\ge11$. The restriction applies regardless of the size or factorization of its common value.

## Why the search terminates

The earlier continuous two-way search, together with normalized-sum monotonicity, lists all 13 positive equalities through the rank ratio $R=508175602622/99625495641$. The reduced denominators of the first two are 1, at the values 5 and 28. All eleven others exceed 10; the smallest is 163. [Earlier exhaustive search](../intersecoes-distantes/README.md) · [Formal test of triangularity among the thirteen](../intersecoes-distantes/CatalogSquares.lean)

There are exactly 31 reduced fractions $a/b$ in $(R,6]$ with $b\le10$. Lean checks this enumeration by integer arithmetic. On such a direction write $i=bg$ and $j=ag$. For $i\ge4$ the function of $g$ given by

$$
\frac{\sqrt{8P_{bg}+1}}{bg}
-\frac ab\,\frac{\sqrt{8C_{ag}+1}}{ag}
$$

is strictly increasing. The normalized prime sum grows from rank 4 onward, and the normalized nonprime sum decreases from rank 2 onward. The expression has the same sign as $P_{bg}-C_{ag}$. Each of the 31 fractions has a negative difference at some $g$ and a positive difference at $g+1$. Increasing order excludes equality at every scale on the direction. For $i\le3$, $P_i\le10$ and $j/i>5$ implies $C_j\ge j(j+1)/2>10$. [Monotonicity proof](../ranks/RankMonotonicity.md) · [Kernel-checked fraction enumeration and adjacent-sign lemma](SmallDenominators.lean)

Here are three directions beyond the independently established lower bound of 5.53179642 for the rank ratio of a possible second triple. Each row gives the differences at two consecutive positive integer multipliers.

| Rank ratio | Lower multiplier $g$ | $P_{bg}-C_{ag}$ | $P_{b(g+1)}-C_{a(g+1)}$ |
|---|---:|---:|---:|
| $50/9$ | 1,177,639,896,988 | −31,188,308,756,049 | +19,834,266,526,188 |
| $39/7$ | 1,795,889,316,322 | −20,054,902,782,222 | +26,996,143,540,044 |
| $28/5$ | 3,422,939,345,906 | −35,458,580,339,154 | +10,263,899,881,745 |

The new enumeration contributes 29 directions. It reuses the checked bounds at $17/3$ and $6$. Floating-point evaluation of smooth approximations to the two counting functions supplies an initial rank guess. Exact evaluations of prime counts and sums then locate each adjacent bracket. Independent prime-count algorithms verify the two endpoint ranks, and Deléglise–Rivat recomputes the sums at the left endpoint. Enumerating the intervening primes and nonprimes verifies the two increments exactly. [29 new certificates](directions.json) · [Two earlier directions](../ranks-proporcionais/RaiosDeRanks.md) · [Location formula and spacing between rational directions](InverseRank.md)

## A formal bound without a denominator restriction

For a positive integer ceiling $r$ put $s=r^2+2$, $m=\lceil1.602s\rceil$ and $E=2^m+7215$. Every actual two-way equality with $j\le ri$, regardless of the reduced denominator, has

$$i\le(2E+1)(r^2+1+r).$$

The Lean proof first derives $s\pi_{<}(x)\le x+sE$ from the earlier logarithm-weighted bound on the Chebyshev function. Applying it to the terms of each sum and adding gives $(s-1)i^2-j^2\le(2E+1)((s-1)i+j)$. Substitute $j\le ri$ and cancel $i>0$. Since $C_j\le j(j+1)$, the proof also returns a mass bound for the actual filtered sums. The logarithm of this uniform rank cap has leading coefficient $1.602\log 2$ times $r^2$. At $r=6$ the bound is 198,302,498,792,378,300,405 prime terms, down from the earlier 6,497,976,280,428,631,814,045,739. [New formal rank and mass caps](HeightBound.lean) · [Earlier rank cap](../ranks/ChebyshevRanks.lean) · [Chebyshev estimate used here](../quatro-ranks/FourRanksCount.lean)

Compile **HeightBound.lean** after preparing the compiled Chebyshev rank modules from the linked sources. Its three printed axiom reports contain only the standard Lean axioms.

## Replaying the finite direction checks

Run **python -B ray_table.py** with Python 3.10 or later to check the reduced fractions, all local increments, every recorded sign, and the reduced denominators in the earlier list of thirteen. To recompute counts and sums at the certified anchors, use **python -B ray_table.py --audit --primecount PATH --primesum PATH** with primecount 9.1 and primesum 1.8. **--search --collect** locates and regenerates missing new brackets. Keep the sibling directories for the earlier search and the two original directions. Compile **SmallDenominators.lean** with Lean 4.33.1 and Mathlib. Its finite arithmetic and monotone-sign lemma are kernel-checked. The prime sums at the large ranks are certified externally. [Search code](rays.py) · [Consolidated verifier](ray_table.py)
