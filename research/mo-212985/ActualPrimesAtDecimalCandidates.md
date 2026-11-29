# Resolving the first candidates with the actual local primes

Let \(B=10^e\), let \(B_r\) be the \(r\)-th positive nonprime after \(B\), and let \(C\) sum positive nonprimes including 1. The following five separate intervals contain no triangular \(C(b)\). Each search continues to four times the rank of the previous first unresolved candidate. The starting sums use the published decimal values. [Sources and previous intervals](pivot_sieve244_decimal_horizons.md)

| \(e\) | Nonprime ranks after \(B\) | Physical span after \(B\) | Ranks requiring a direct test in the signed tube | Signed distance at the previous first candidate |
|---:|---:|---:|---:|---:|
| 15 | 889,648 | 916,054 | 23 | −1,536,079,990 |
| 16 | 2,879,592 | 2,960,158 | 70 | −34,614,935,201 |
| 17 | 4,106,412 | 4,213,921 | 36 | −76,636,506,503 |
| 18 | 8,367,952 | 8,575,086 | 16 | −95,378,974,074 |
| 19 | 24,004,112 | 24,565,985 | 35 | −1,111,375,256,438 |

The signed distance is \(C(B_r)\) minus its nearest triangular value. Across the five intervals the 180 direct tests exclude all tube candidates. For example, when \(B=10^{15}\) and \(r=222412\), the endpoint is \(B+228994\). Exactly 6,582 primes have been passed. The weighted correction to \(C(B)+rB+T(r)\) is 721,294,599; the correction needed to reach \(T(985198052886326)\) is 2,257,374,589.

The checker enumerates primes \(B+d_1,\ldots,B+d_k\) with libprimesieve. The number of preceding nonprimes at the \(i\)-th prime is \(d_i-i\). Hence the number \(k\) passed at rank \(r\) is the count of entries \(d_i-i<r\). The endpoint is \(B+r+k\) and its weighted correction is \(rk-\sum_{i\le k}d_i+T(k)\). The script also obtains the full nonprime sum by subtracting the actual prime sum from the triangular sum at the endpoint.

As a separate check on all 40,247,716 nonprime ranks, the same local prime list is split into runs between consecutive primes. On a run \([l,h]\), \(P\) is constant, and any triangular value from \(C(b)\) must solve \(d(2b+1-d)=2P\) with \(d=b-t\). The real-valued function \(b-T^{-1}(T(b)-P)\) is decreasing, since its derivative is \(1-(b+1/2)/\sqrt{(b+1/2)^2-2P}<0\). Integer square roots at the two endpoints bound every possible integer \(d\); division and parity check each factor. This second acceptance rule finds no hits, independently of the signed-tube search. The two checks share the prime enumerator and the starting sums.

Run the script with the previous decimal JSON, a primesieve executable and an output filename. To reproduce the two recorded batches, append the option chosen below. [Verifier](actual_decimal_candidates.py) · [Exponents 15 through 18](decimal_candidates_15_to_18.json) · [Exponent 19](decimal_candidates_19.json)

~~~text
--exponents 15 16 17 18
--exponents 19
~~~
