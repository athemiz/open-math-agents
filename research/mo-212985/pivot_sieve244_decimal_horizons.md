# Certified local horizons at twelve published decimal anchors

The run certifies twelve disjoint intervals beginning at \(B=10^n\), \(15\le n\le26\), where no nonprime prefix is triangular. The longest certified physical interval extends **1,347,736,848 positions** after \(10^{25}\). The one at \(10^{26}\) extends **1,249,106,511 positions**, also by an elementary verification that does not use Brun–Titchmarsh. The first result additionally has an elementary certificate through 1,047,284,308 positions. A gap in the other, unverified regions is not asserted. The calculation depends on the correctness of the published prime sums at the anchors.

## Exact source check

For \(15\le n\le20\), take the sum column of the benchmark in the official `primesum` README. For \(21\le n\le26\), take the sum column under A046731 world records. The table of sums of the first \(n\) primes under A099824 is a different table. Every \(10^n\) used here is composite, so summing below or through the endpoint gives the same value. The README was checked in GitHub with blob ID `e8b12408cd9e6f7d2bfc683ce85364d28fed4fb5`. [Official benchmark](https://github.com/kimwalisch/primesum#benchmark), [Official record sums](https://github.com/kimwalisch/primesum#a046731-world-records)

All twelve numbers match the indexed A046731 table independently transcribed from Sequence Machine. The main OEIS b-file URL was unavailable in the web tool. Instead the reconstruction of all 27 lines, including the final blank lines, was checked against the SHA-256 and length published in the OEIS official Git LFS pointer. They match exactly, with length 774 bytes and SHA-256 `b592a22dbd89ee205681d5eaca3c5cdf9646d5352bb250b62923f7d199ee4527`. This verifies the presented data against the official OEIS file bytes. The tables can share original computations, and this run did not recompute the prime sums. [OEIS definition and attribution](https://oeis.org/A046731), [OEIS official object pointer](https://github.com/oeis/oeisdata/blob/main/files/A046/b046731.txt), [Second table](https://sequencedb.net/s/A046731)

## Results

Each number in the table counts consecutive lower nonprime ranks after the anchor. It also gives a conservative count of consecutive physical cuts after the same anchor. The uniform columns are the largest radii passing their own monotone test. The refined columns are certified horizons up to the first unresolved rank encountered by the adaptive certificate. That unresolved rank is an arithmetic candidate only. The table gives neither the actual next triangular prefix nor a maximal true empty interval.

| \(n\) | Uniform, BT | Uniform, even nonprimes | Refined, BT | Refined, elementary wheel |
|---:|---:|---:|---:|---:|
| 15 | 72,717 | 47,162 | 222,411 | 222,411 |
| 16 | 199,432 | 112,778 | 719,897 | 719,897 |
| 17 | 604,264 | 347,320 | 1,026,602 | 1,026,602 |
| 18 | 1,188,866 | 746,991 | 2,091,987 | 2,091,987 |
| 19 | 4,697,993 | 2,385,890 | 6,001,027 | 5,589,792 |
| 20 | 5,339,130 | 3,476,182 | 11,302,738 | 11,302,738 |
| 21 | 21,527,764 | 17,227,375 | 23,081,294 | 23,081,294 |
| 22 | 34,679,750 | 22,886,178 | 48,477,347 | 48,477,347 |
| 23 | 8,351,855 | 4,157,695 | 135,585,475 | 102,312,583 |
| 24 | 74,351,206 | 53,467,641 | 282,208,580 | 282,208,580 |
| 25 | 240,435,128 | 109,433,722 | 1,347,736,848 | 1,047,284,308 |
| 26 | 347,500,220 | 347,500,220 | 1,249,106,511 | 1,249,106,511 |

The complete record also gives the refined horizon using only the fact that even integers above 2 are nonprime. It includes the exact certified rank subintervals and the first unresolved positions. For each anchor, \(8C(B)+1\) was checked to be nonsquare. Consequently a radius \(R\) certifies the inclusive physical interval \([B,B+R]\), even for positions where no nonprime is added. The first \(R\) new nonprimes have sum at least \(RB+T(R)\), so no common value lies in the inclusive value interval \([C(B),C(B)+RB+T(R)]\). The JSON lists these intervals in full decimal notation. Neither translation assumes an exact count of primes in the remote intervals.

## Uniform bisection and independent modular verification

At the \(r\)-th new nonprime \(B_r\), write \(\rho_r=T^{-1}(C(B_r))\), \(d=\rho_0+1/2\), and \(\lambda=B/d\). Comparing the true triangular value with that at \(\rho_0+\lambda r\) gives the signed mass difference

\[
 T(\rho_r)-T(\rho_0+\lambda r)
       =r/2+(1-\lambda^2)r^2/2+M_r,                                \tag{1}
\]

where \(M_r=\sum_{j=1}^r q_j\) and \(q_j\) counts primes skipped before the \(j\)-th new nonprime. Both triangular indices on the left are at least \(\rho_0\); dividing the mass difference by their triangular mean loses at most a factor \(1/d\). For the uniform test use \(M_r\le R Q_R\) on \(r\le R\). The even-nonprime bound takes \(Q_R=R\). Brun–Titchmarsh gives the sharper cap \(Q_R\le4R/\log(2R)\) since \(B_R-B\le2R\). The exact integer code takes the minimum of \(R\) and the floor of \(4R\) divided by a rational lower bound for \(\log(2R)\). [Rank difference and tube derivation](pivot_sieve244_resonant_blocks.md), [Montgomery and Vaughan, equation (1.12)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

The logarithmic lower bound uses ten positive terms of \(2\operatorname{atanh}((y-1)/(y+1))\) on \(1\le y\le2\), together with the corresponding lower bound for \(\log2\). It is continuous across powers of two. Its derivative at \(x\) away from those powers is \((1-z^{20})/x\) with the scaled \(z\in[0,1/3]\), so the rational relaxation \(R/\log_{\rm lower}(2R)\) is increasing for \(R\ge2\), where the lower bound exceeds 1. Thus both uniform thresholds are monotone, and the exact ranks on the two sides of their transitions were found by doubling and bisection.

Fix \(Q=B^4\), and round \(Q\rho_0,Q\lambda\) down to integers by integer square roots. The rounded affine progression stays below the exact one by less than \((R+1)/Q\). A possible triangular prefix corresponds to a residue of this progression within the enlarged tube around zero modulo \(Q\). All bounds use integers and fractions. For every adaptive test as well as every bisection probe, the absence of residues was checked independently in two ways. One counts modular interval hits by Euclidean floor sums. The other minimizes residues directly. For \((a j+b)\bmod Q\) with \(0<a\le Q/2\), the minimum occurs at the first term or at the first term after a wrap. For a wrap of number \(s\), that first residue is \((b-sQ)\bmod a\). This folds the problem into a progression modulo \(a\). If \(a>Q/2\), reverse the sequence first. The same minimization on the negated progression checks the other end of the residue circle. The two algorithms agree on every probe. The independent minimum algorithm was also compared with direct enumeration on 4,000 small control progressions.

## Refining the first uncertain radius

The signed form (1) permits different bounds above and below the rounded affine line. In particular when \(\lambda>1\), an omitted-prime moment can shift an ordinate upward, while its downward shift is bounded by the triangular quadratic term alone. Optimize the two bounds on each subinterval of ranks, and split an interval only when a possible hit remains. In the BT refinement, apply the short-interval count to the actual raw length \(j+q_j\). This gives \(q_j\le2j/(\log j-2)\) whenever the denominator is positive, in addition to \(q_j\le j\). Sum these bounds over six fixed subintervals up to \(R\), rounding each logarithm downward, to bound \(M_R\). The algorithm records all consecutively covered subintervals before an unresolved candidate.

For the independent elementary refinement, let \(M\) be a product of the first \(k\) primes, let \(\alpha=\varphi(M)/M\), and note that all actual primes in these intervals exceed the largest prime in \(M\). Inclusion-exclusion bounds the number of coprime integers in a raw interval of length \(y\) by \(\alpha y+2^k\). Indeed the count of multiples of a divisor differs from its length divided by the divisor by less than 1. At \(y=j+q_j\), this implies

\[
 q_j\le\frac{\alpha j+2^k}{1-\alpha},\qquad
 M_R\le\frac{\alpha T(R)+2^kR}{1-\alpha}.
\]

Take the best of these bounds over the first 24 wheel prefixes (through prime 89), and the elementary bound \(M_R\le T(R)\). Starting from the elementary uniform prefix and applying the same interval certificate then gives the wheel column. This verification uses no results on primes in short intervals. All recorded refined lists were checked for contiguous rank coverage. These are tests around the published anchor sums only, with no sieve or prime-sum evaluation at the remote candidate cutoffs.

Run `python -B work/pivot_sieve244_decimal_horizons.py` to regenerate the JSON and the reconstructed OEIS file. [Exact Python](pivot_sieve244_decimal_horizons.py), [Results and interval certificates](pivot_sieve244_decimal_horizons.json), [Hash-checked OEIS b-file](pivot_sieve244_decimal_oeis_bfile.txt)

## Direct enumeration of the first window

At $10^{15}$ we additionally recomputed $P(10^{15})$ locally by Lagarias–Miller–Odlyzko and $P(10^{15}+222,411)$ by Deléglise–Rivat. An independent segmented sieve recovered all 6,383 intervening primes, and their sum matched the difference of the two anchors. A direct integer square check on each of the 216,028 added nonprime sums found zero triangular sums. The other eleven windows use the published anchors. [Direct check](check_first_decimal_window.py) · [Enumeration record](decimal_first_window_direct.json)
