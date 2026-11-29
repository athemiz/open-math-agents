# Exact controls for the lower-cutoff chord

Starting with the certified \(P(B)\) and \(\pi(B)\) at \(B=36\cdot10^{12}\), the script sieved the following 50,000 positions. The segmented sieve and the deterministic seven-base Miller–Rabin criterion agree at every position, including the initial composite index. They give 1,593 new primes. At \(B+50{,}000\), Gourdon and Deléglise–Rivat independently give \(\pi=1{,}192{,}886{,}022{,}025\), and Deléglise–Rivat gives \(P=21103280435867028601623366\). [Starting certificate](cobertura_36t.json) · [Jaeschke’s primality bound](https://doi.org/10.2307/2153262) · [Audit record](test_lower_chord.json)

Write \(j(b)=b-\pi(b)\), \(C(b)=T(b)-P(b)\), and \(\rho(b)=(\sqrt{8C(b)+1}-1)/2\). For outer cuts \(B_0<B_2\), use \(J=j(B_2)-j(B_0)\), \(Q=\pi(B_2)-\pi(B_0)\), \(F=2\max(Q-2,0)^2\), and \(D=(\rho(B_2)-\rho(B_0))^2-J^2\). The eligible windows have nonprime endpoints and at least one strictly interior nonprime cut. The search covers all their translations for lengths 2 through 128 and lengths 144, 160, 192, 224, 256, 384, 512, 768, 1024, 2048 and 4096.

Both criteria were tested on all **6,448,962** eligible windows. Directed dyadic bounds with denominator \(2^{96}\) and independent integer comparisons of squared radicals agree on every decision. The independent chord test compares \(x_2\sqrt{8C(B_0)+1}+x_1\sqrt{8C(B_2)+1}\) with \(J\sqrt{8C(B_1)+1}\). After squaring, it isolates the single irrational cross term, checks signs and squares again if needed.

| Criterion | Windows satisfying it | Windows checked at every interior cut | Strict interior comparisons |
|---|---:|---:|---:|
| \(D<F\) | 383 | 383 | 5,535 below the chord |
| \(D>2JQ-F\) | 1,810,717 | 618 | 52,485 above the chord |

For the second row, the script takes the first three windows by increasing start index in each stratum of fixed width and \(Q=0\) or \(Q>0\), or all windows if there are fewer than three. The 228 sampled windows with \(Q>0\) contribute 26,622 comparisons. The first row has 619 interiors with \(q_1=0\), 631 with \(q_2=0\), and 4,285 with both positive.

At every interior cut checked in the table, the script verifies \(M+M'=2JQ\) and \(M,M'\ge F\) using integer cross products. It also verifies the polynomial interpolation identity with independently chosen integer \(t_0,t_2\), computing the associated \(e_0,e_1,e_2\) as exact rationals. Separate controls use equal and decreasing choices of \(t_0,t_2\) on a genuine prime-free triple. [Interpolation identity in Lean](DistanciasEmAcertosColineares.lean)

| Offsets of the three cuts from \(B\) | \((q_1,q_2)\) | \(J\) | \(D\), approximately | Chord minus \(\rho(B_1)\), approximately |
|---|---:|---:|---:|---:|
| \((1805,1806,1814)\) | \((0,3)\) | 6 | 1.21187122 | \(3.52785\cdot10^{-14}\) |
| \((1806,1814,1815)\) | \((3,0)\) | 6 | 1.21187122 | \(3.05716\cdot10^{-14}\) |
| \((0,1,61)\) | \((0,1)\) | 60 | 121.18712219 | \(-2.42800\cdot10^{-14}\) |
| \((0,1,2)\) | \((0,0)\) | 2 | 0.13465236 | \(-4.75347\cdot10^{-16}\) |

The first two examples meet \(D<2\). In the third, the upper threshold is \(2JQ-F=120\), and \(M=960/59\) and \(M'=6120/59\). The JSON stores exact dyadic bounds, prime and nonprime sums, and rational identity data for the examples. [Checker source](test_lower_chord.py) · [Audit record](test_lower_chord.json)

From the research directory, run `python test_lower_chord.py`. The script uses only the Python standard library and reads the starting sum and count from the existing boundary record.
