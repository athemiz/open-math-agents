# Prime divisors at an overlap with one further square

Let $Y=P(p)=C(B)$ be an actual prime and nonprime prefix overlap and let $U=P(B)$. Suppose $Y$ is triangular and at least one of $8(Y-U)+1$ and $8(Y+2U)+1$ is square. There are three squares with consecutive difference $8U$. Dividing their positive roots by their common gcd $g$ gives a primitive progression. Write $V=U/g^2$.

Under these assumptions, **$V$ has at least two distinct prime divisors greater than 5**. The actual $U$ has a prime divisor greater than 13. If $U$ has at most four distinct prime divisors, at least one exceeds 53. The extra square is a hypothesis in all three conclusions. At 28 both of the extra terms are nonsquare. The arithmetic parametrization and the obstruction when $V$ has at most two prime divisors are verified in Lean. The stronger support bounds below also use a published enumeration and explicit prime-sum estimates. [Parametrization and kernel theorem](one-outer-square.md) · [Fresh import](OneOuterSquareAudit.lean)

## Recovering the primitive parameters

The primitive parametrization gives coprime integers $m>n\ge1$ of opposite parity. Put $A=m^2-n^2$ and $L=2mn$. The primitive roots in increasing order are $|A-L|,m^2+n^2,A+L$, and $V=mn(m-n)(m+n)/2$. The four factors in the numerator are pairwise coprime. Let $K$ be the root for which $2B+1=gK$. It is the middle or the largest root. Thus

$$
\frac{8P(B)}{(2B+1)^2}=\frac{8V}{K^2}\ \ge\ \frac{8V}{(A+L)^2}.
$$

The verified finite range contains only 28 and rules out $B\le36.2$ trillion in this branch. At larger $B$, Axler's bound gives $8P(B)/(2B+1)^2<59/1800$. A primitive shape must satisfy the same strict upper bound with the largest root. [Numerical inequality and proof](one-outer-square.md) · [Finite coverage](../ContinuousCoverage36200.md)

For primitive shapes with all prime divisors of $V$ at most 53, the identity $n+(m-n)=m$ appears in Table 1 of von Känel and Matschke. Both orders of the summands are checked, followed by a smoothness test of $m+n$. A second enumeration uses $(m-n)+(m+n)=2m$ and tests $n$. These give identical sets. The table contains 1,663,449 ordered-by-size triples. The verifier checks its SHA-256 hash. [Authors' complete table](https://bmatschke.github.io/solving-classical-diophantine-equations/#s-unit-equation) · [Two reconstructions](smooth_outer_shapes.py) · [Results](smooth_outer_shapes.json)

| Restriction on the prime divisors of $V$ | Primitive shapes | Shapes passing the large-$B$ bound |
|---|---:|---:|
| All at most 11 | 27 | 0 |
| All at most 13 | 62 | 1 |
| All at most 53 | 11,706 | 1,091 |

If all prime divisors are at most 53 and there are at most four of them, only $(m,n)=(63,62)$ survives. Its primitive roots are $(7687,7813,7937)$ and $V=244125$ has support $\{3,5,7,31\}$. If all prime divisors are at most 13, the only survivor is $(176,175)$ with primitive roots $(61249,61601,61951)$ and $V=5405400$.

## An unrestricted possible prime

If $V$ has at most one prime divisor greater than 5, at most one of the four pairwise coprime numerator factors can contain such a prime. At least three factors are 5-smooth. They satisfy one of four primitive equations depending on which factor is omitted. For omitted $m+n$, use $n+(m-n)=m$. For omitted $m-n$, the summands $m$ and $n$ add to the fourth factor. For omitted $m$, use $(m-n)+2n=m+n$. For omitted $n$, use $(m-n)+(m+n)=2m$. The coefficient two preserves smoothness and the two summands are coprime in each case.

Recovering every primitive shape from the published 5-smooth triples gives 37 possibilities. Only $(81,80)$ passes the large-$B$ bound. Its factor $m+n=161=7\cdot23$ contributes two distinct primes greater than 5. This proves the first conclusion for an exceptional prime of arbitrary size. [Enumeration with one unrestricted factor](three_smooth_forms.py) · [Recovered shapes and survivors](three_smooth_forms.json)

## Checking the scales at the two remaining shapes

If the actual $U$ has at most four prime divisors, all at most 53, then $g$ at the shape $(63,62)$ is supported on $\{3,5,7,31\}$. For $K=7813,7937$, the exact formula $T(B)/U=(K^2-1/g^2)/(8V)$ and the inequalities $\log B-0.52<T(B)/P(B)<\log B-0.50$ confine $B$ to two short intervals. Enumerating these smooth scales gives six and five cutoffs, respectively. The fourth-order prime-sum inequalities eliminate nine. Two are decided by partial summation from the Chebyshev bounds in Table 8 of Broadbent et al. [Axler inequalities](../PrimitiveCofactor.md) · [Chebyshev bounds, Table 8](https://arxiv.org/pdf/2002.11068#page=26) · [Exact comparisons](four_prime_analytic.json)

For the last two comparisons, split the prime sum at $a=500000000$, $b=73000000000$ and $d=10700000000000$. Table 8 gives $|\psi(x)-x|/x$ at most $0.000043$, $0.00000351$ and $0.000000288$ on the three intervals from $a$ through $B$. The prime-power error is at most $1.4(\sqrt{x}+48x^{1/3})$ since $\theta(u)\le u\log4$ and $B<2^{48}$. Thus $|\theta(x)-x|/x$ is at most $0.00022$, $0.000013$ and $0.00000087$, respectively. With $h(x)=x/\log x$, partial summation on $[l,z]$ contributes error at most $2\epsilon z h(z)$ to $P(B)$ when $|\theta(x)-x|\le\epsilon x$. This uses $h'>0$ and integration by parts. The rational check includes the initial sum, the omitted integral, and the remainder after 12 exponential moments. Both the Lagarias–Miller–Odlyzko and Deléglise–Rivat methods independently obtained all 11 exact prime sums. Each was on the side predicted by the analytic bound. [Verifier](four_prime_scales.py) · [Rational exponential enclosures](oddscale.py) · [11 exact masses](four_prime_scales.json)

For the shape $(176,175)$, if $U$ is 13-smooth then $g$ is odd and 13-smooth. The same method gives one narrow interval of possible scales per value of $K$. Exact integer enumeration gives zero in both. The proof includes rational error bounds, nearest neighbors and a separate reproduction command. [Exclusion of both scales](oddscale.md) · [Exact neighbors](oddscale.json)

Run the following in the study workspace after obtaining the authors' Table 1 for the first 16 primes as `work/sunit-53.txt`.

```powershell
python -B work/prime-nonprime-nov29/smooth_outer_shapes.py work/sunit-53.txt work/prime-nonprime-nov29/smooth_outer_shapes.json
python -B work/prime-nonprime-nov29/three_smooth_forms.py work/sunit-53.txt work/prime-nonprime-nov29/three_smooth_forms.json
python -B work/prime-nonprime-nov29/four_prime_scales.py --out work/prime-nonprime-nov29/four_prime_analytic.json
```
