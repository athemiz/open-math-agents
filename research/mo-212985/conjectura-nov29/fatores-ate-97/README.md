# Prime factors at the triangular and nonprime endpoints

Put $T(n)=n(n+1)/2$, let $P(x)$ sum all primes through $x$, and put $C(b)=T(b)-P(b)$. The cutoff $b$ is the last positive nonprime summand. Call a positive integer 97-smooth if every prime factor is at most 97, including 1 by convention.

**At every hypothetical second triple $Y=T(t)=C(b)=P(p)$, both $Y$ and $Y+P(b)$ have a prime factor of at least 101.** The second number is the full triangular sum $T(b)$ at the nonprime endpoint. The two conclusions hold separately, at all heights. In particular 28 is the only triple for which either triangular sum is 97-smooth.

The calculation actually classifies the lower equalities before imposing the prime sum. Here are **all** lower equalities with either $T(t)$ or $T(b)$ 97-smooth. The factor condition on $T(t)$ alone gives five rows, and that on $T(b)$ alone gives six.

| $t$ | $b$ | $T(t)=C(b)$ | $T(t)$ 97-smooth | $T(b)$ 97-smooth |
|---:|---:|---:|:---:|:---:|
| 1 | 1 | 1 | yes | yes |
| 7 | 9 | 28 | yes | yes |
| 29 | 34 | 435 | yes | yes |
| 143 | 160 | 10296 | yes | yes |
| 911 | 989 | 415416 | | yes |
| 1457 | 1575 | 1062153 | yes | |
| 2721 | 2923 | 3703281 | | yes |

An ordinary Eratosthenes sieve independently recovers the lower equality at each row and finds exactly one prime sum among the seven. It is $2+3+5+7+11=28$.

## Why finitely many tests cover arbitrary heights

Write $x=2n+1$. Then $x^2-1=8T(n)$, so 97-smoothness of $T(n)$ is equivalent to 97-smoothness of $x^2-1$. Luca and Najman determined all positive nontrivial solutions with no prime factor exceeding 97. We use their corrected odd table, with 13,374 different integers $x\ge3$. Its largest entry gives $n=9591468737351909375$. The authors' final completeness check removes the dependence of an intermediate regulator calculation on the generalized Riemann hypothesis. The verifier checks the data checksum, strict ordering, count, parity, and smooth factorization for every row. Completeness comes from their theorem. [Corrected paper, Section 3 and Theorem 1](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf) · [Published erratum](https://doi.org/10.1090/S0025-5718-2013-02696-8) · [Author's odd table](https://web.math.pmf.unizg.hr/~fnajman/oddsort.txt)

Use every $n$ in two separate roles. If $b=n$, calculate $C(n)$ and insert it between two consecutive triangular numbers. If $t=n$, calculate the first $b$ with $C(b)\ge T(n)$. A strict bracket $C(b)-b<T(n)<C(b)$ excludes equality because $b$ is nonprime. The certificate supplies a proper factor of every cutoff to establish that fact. Each entry in either role therefore needs just one prime sum for independent verification.

The earlier continuous search and its lower catalog cover the first 13,321 indices in each role. For the triangular role the exact test for coverage is $T(n)\le C(47000250000000)$, and for the cutoff role it is $n\le47000250000000$. The remaining 53 indices happen to be identical in the two roles. Each has two separately recorded strict brackets, including the largest index. To construct a bracket for a target, an asymptotic prime-sum estimate chooses a starting cutoff, a combinatorial prime sum supplies its exact value, and a segmented sieve locates the crossing using integer arithmetic. The verifier can instead compute $P(b)$ directly at the stated final endpoint in every row. [Range and continuation certificates](../fronte-47/README.md) · [Lower catalog](../../cobertura_36t.json) · [All strict brackets](certificate.json)

For example, at the largest index $t=9591468737351909375$ the target is $45998136269799515357927363847782400000$. The crossing occurs at $b=9704411263291550339$, a multiple of 211. The preceding nonprime sum falls short by 7440605989753719548 and the new sum exceeds the target by 2263805273537830791. In the opposite role, with $b=9591468737351909375$, the nonprime sum lies strictly between the triangular numbers at indices 9479810235823695355 and 9479810235823695356. Lean checks all 106 numerical inequalities in the certificate and the uniqueness assertion for the seven smaller values against the original definitions. The two finite lists in Lean contain the stated prime masses as integers; the independent summatory computations and the Luca–Najman classification establish their interpretation and coverage. [Kernel-checked inequalities](SmoothBrackets.lean)

The direct audit recomputed all 106 prime masses at the stated final cutoff. Ten used Lagarias–Miller–Odlyzko. The others used Deléglise–Rivat with an explicit tuning factor of 7, or 23 at the two cutoffs above $10^{18}$. An independent check also covers the eight smooth cutoffs and nine smooth targets lying between the 36-trillion catalog and the starting point of these 106 tail records. This permits using the older 36-trillion catalog directly. Given only the mass for a particular row, Lean proves the corresponding exclusion from the original integer or nonprime sum set over all integer endpoints. [Bridge check](bridge_check.py) · [Formal connection to the original sets](ActualSmoothEndpoints.lean)

## When the two large primes must differ

Suppose $Y$ and $P(b)$ have no common prime above 97. Then the prime divisors of size at least 101 supplied for $Y$ and $Y+P(b)$ must differ. A prime shared by those two totals would divide their difference $P(b)$ as well. In particular the two primes are distinct whenever $\gcd(Y,P(b))=1$.

More generally, if the two totals together have only one distinct prime $q$ above 97, then $q$ divides each of $Y$, $P(b)$ and $Y-P(b)$. Put $h=b-t$. A second triple has $h>1$. The shared prime divides one member of each pair $t,t+1$ and $b,b+1$. Subtracting these two members gives $h-1$, $h$ or $h+1$, so $101\le q\le h+1$. The Lean lemmas prove the difference and size implications from the stated factor hypotheses. The large prime sums and the completeness of the published smooth-number enumeration enter separately. [Lean arithmetic](LargeEndpointFactors.lean)

## Reproduction

Save the author's table as `oddsort.txt`. The raw SHA-256 digest is `035f2e7342d11bb86d4b7dacad611e7adb5601f8e5352a1e525e0646ad0f4380`. With the research directory layout intact, the first command verifies each smooth factorization and integer bracket. The second also recalculates every prime sum at its final endpoint.

```text
python smooth_indices.py --table oddsort.txt
python smooth_indices.py --table oddsort.txt --primesum /path/to/primesum --algorithm audit --threads 4
```

The independent prime-sum mode accepts `--algorithm lmo` for Lagarias–Miller–Odlyzko and `--minimum` or `--maximum` to select endpoints. To rebuild the brackets directly use the generator with a primesieve shared library and a fresh cache directory. [Verifier](smooth_indices.py) · [Bracket generator](find_cutoffs.py)

```text
python find_cutoffs.py --table oddsort.txt --primesum /path/to/primesum --library /path/to/libprimesieve.so --cache replay
```
