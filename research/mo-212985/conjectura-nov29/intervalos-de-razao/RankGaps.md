# Two gaps in the ratios of prime and nonprime summand counts

Write \(P_i\) for the sum of the first \(i\) primes and \(C_j\) for the sum of the first \(j\) positive nonprimes, including 1. If a triangular number other than 28 occurs in both sequences, its ranks must satisfy both inequalities

\[
                 |j-6i|>8\,521\,827,\qquad |3j-17i|>27\,147\,127 .
\]

There are two intervals containing no ratio \(j/i\) of **any** positive overlap \(P_i=C_j\). The conclusion allows arbitrary denominators. The symmetric intervals in the table are rounded inward. Exact closed endpoints, including the slight asymmetry, are in the computational record. The last column gives the closest two prefix sums anywhere in the corresponding scan. [Exact endpoints, masses, and ranks](gaps-checked.json)

| Center | Proven half-width of the gap, at least | Consecutive prime prefixes checked | Smallest absolute difference |
|---|---:|---:|---:|
| \(17/3\) | \(2.5768\times10^{-7}\) | 200,000,001 | 439,904 |
| \(6\) | \(5.5889\times10^{-9}\) | 200,000,001 | 34,170,137 |

## Why a finite scan excludes a ratio at every height

Let \(U_i=\sqrt{8P_i+1}/i\) and \(V_j=\sqrt{8C_j+1}/j\). The first increases for \(i\ge4\) and the second decreases for \(j\ge2\). At an overlap, \(j/i=U_i/V_j\). These facts follow from the inequalities on the means of the summands and the explicit small ranks. [Monotonicity proof](../ranks/RankMonotonicity.md) · [Axler on the sum of the first primes](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Scan every upper rank between \(i_-\) and \(i_+\), inclusive, and suppose none gives equality. At the left endpoint take the first \(j_-\) with \(C_{j_-}>P_{i_-}\). At the right take the last \(j_+\) with \(C_{j_+}<P_{i_+}\). Any smaller overlap has both ranks below the left endpoints, hence

\[
                   j/i\le U_{i_-}/V_{j_-}<j_-/i_- .
\]

Every larger overlap has \(j/i\ge U_{i_+}/V_{j_+}>j_+/i_+\). Thus the entire closed interval \([j_-/i_-,j_+/i_+]\) is excluded whenever its endpoints are in this order. For the initial ranks \(i=1,2,3\), the prime sums are 2, 5 and 10; only 5 is a nonprime prefix, of ratio 1. When \(j=1\), the mass is 1.

The scans begin from the two original exact sign changes on the rays \(j/i=a/b\), and extend by one hundred million prime ranks on both sides. The first scan adds or removes each summand. The second scans gaps between consecutive lower primes. After an integer \(v\) inside such a gap, adding the next \(m\) consecutive nonprimes increases the mass by \(mv+m(m+1)/2\). The second implementation inverts this expression at each upper prefix and tests both neighboring lower sums. Both methods use libprimesieve for the primes. They agree on the minimum distance, its two ranks, the two sums at the final endpoint and the absence of overlaps throughout. An independent small sieve and binary search test both hits and misses. [Initial exact ranks and prime sums](../ranks-proporcionais/RaiosDeRanks.md) · [Rank scan](paired_scan.c) · [Prime-gap inversion](gap_scan.c)

## Recovering the lower bound on the integer deviations

Let \(\delta\) be the smaller of the distances from \(a/b\) to the two exact endpoints. Any second triangular overlap has \(i\ge i_{\min}=8\,045\,168\,838\,556\) by the prior continuous search. To use a sharper local rank, let \((i_0,j_0)\) denote the initial anchor on the ray, write \(p_0,b_0\) for its last summands, and define

\[
\begin{aligned}
q &= \left\lfloor (p_0+\lfloor a b_0/b\rfloor)/2\right\rfloor,
&K&=\pi(q),\\
H&=\lfloor b K\delta\rfloor,
&J&=\left\lfloor \frac{(a i_{\min}-H)K}{b i_{\min}}\right\rfloor .
\end{aligned}
\]

For \(i\ge K\), the excluded interval proves \(|bj-ai|>b i\delta\ge H\). For the earlier ranks, compare \(P_K\) with \(C_J\). Every prime removed from the initial prime prefix exceeds \(q\). Every nonprime removed from the other prefix is at most \(b_0\). The exact anchors give

\[
P_K-C_J\le P_{i_0}-C_{j_0}-(i_0-K)q+(j_0-J)b_0<0.
\]

| \(a/b\) | \(K\), confirmed by Gourdon and Deléglise–Rivat | \(J\) | Upper bound for \(P_K-C_J\) |
|---|---:|---:|---:|
| \(17/3\) | 35,117,171,995,290 | 198,997,268,474,228 | −2,558,784,908,305,676,315,273,955 |
| \(6\) | 1,524,756,300,698,828 | 9,148,536,189,098,285 | −4,268,533,194,618,670,204,392,321,361 |

At any overlap with \(i<K\), the same comparison of \(U,V\) gives \(j/i<J/K\le a/b-H/(b i_{\min})\). For \(i\ge i_{\min}\), this gives \(ai-bj>H\), as required. Lean checks the algebraic comparison and scaling lemmas. The prime enumeration, the mean estimates, and the earlier continuous range are inputs to the conclusion. [Lean algebra](RankIntervals.lean) · [Lower bound for the prime rank](../novo-fronte/README.md)

## Reproduction

With a C compiler supporting unsigned 128-bit arithmetic, libprimesieve, primecount and Python 3, run the following from this directory on Linux.

~~~sh
cc -O3 -Wall -Wextra -shared -fPIC paired_scan.c gap_scan.c -lprimesieve -o paired.so
python3 -B check.py --library ./paired.so --primecount /path/to/primecount --output replay.json
~~~

The Python driver also accepts `--dll-dir` for shared-library dependencies on Windows and `--quick` for the small direct comparisons. Use the two previously published ray records and continuous frontier at their default relative paths, or supply `--anchor-dir` and `--frontier`. Compile the Lean file with Lean 4.33.1 and Mathlib. [Driver](check.py)
