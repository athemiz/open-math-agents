# Closing the first unresolved ranks at the decimal anchors

The two ranks left open by the refined decimal certificates are both excluded. The new consecutive coverage after \(10^{25}\) extends **1,739,706,141** lower ranks, or **1,422,849,983** using only elementary estimates in this extension and in the preceding certificate. After \(10^{26}\), both methods cover **2,150,712,802** lower ranks. These numbers also give conservative widths in physical cutoff positions. The results use the previously cross-checked published \(P(10^{25})\) and \(P(10^{26})\). No new remote prime prefix sum was evaluated. [Decimal anchors and earlier bounds](pivot_sieve244_decimal_horizons.md)

## Required moments at the two former candidates

For an even anchor \(B\), write \(B_j\) for its \(j\)-th subsequent nonprime and \(q_j=B_j-B-j\) for the number of intervening primes. Then

\[
 C(B_r)=C(B)+rB+T(r)+M_r,\qquad M_r=\sum_{j=1}^r q_j .
\]

The original two-sided tube using only even nonprimes identifies a unique possible triangular index \(t\) at each former candidate. The required moment is \(T(t)-C(B)-rB-T(r)\). All entries in the table are exact integers. The analytic column can use both the more finely partitioned Brun–Titchmarsh bound and the partial sieve. The elementary column uses the partial sieve and an elementary inclusion-exclusion wheel on the remaining tail.

| Anchor | Former candidate rank | Required moment | Analytic upper bound | Elementary upper bound |
|---:|---:|---:|---:|---:|
| \(10^{25}\) | 1,347,736,849 | 100,662,890,649,250,839 | 74,766,701,336,722,052 | 96,140,147,422,214,419 |
| \(10^{26}\) | 1,249,106,512 | 34,421,913,207,100,408 | 32,758,586,976,992,298 | 34,185,544,676,989,233 |

The possible indices are respectively 9,911,985,872,492,897,209,767,341 and 99,154,146,141,941,954,220,449,703. Every displayed upper bound is strictly below the corresponding required moment. At \(10^{25}\), the rank is already excluded without a local sieve. Splitting \(\sum q_j\) into 32 equally spaced rank subintervals improves the old coarse bound to 99,089,465,018,233,791. The bound follows from \(q_j\le j\), as consecutive nonprimes are at most two apart, and \(q_j\le2j/(\log j-2)\) when \(\log j>2\), by applying Brun–Titchmarsh to the actual length \(j+q_j\) and using \(\log(j+q_j)\ge\log j\). [Montgomery and Vaughan, equation (1.12)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

## Certified composite offsets and the unsieved tail

The partial sieve obtains a superset of possible prime offsets from \(B\). Begin with the offsets such that the translated integer is a unit modulo 210 or 30, and remove all multiples of each remaining small prime through the indicated cutoff. Each removed integer has an explicit type of proper divisor, because the anchor exceeds all the marking primes. Every survivor is treated as a prime for the bound, including survivors that may be composite. Thus no probabilistic primality premise enters.

Write \(d_1<\cdots<d_s\) for the first \(s\) offsets certified composite by this process. The true nonprime offsets satisfy \(B_j-B\le d_j\) for all \(j\le s\). Thus

\[
 q_s\le d_s-s,\qquad M_s\le\sum_{j=1}^s d_j-T(s).
\]

The bitsets contain only wheel representatives. Once the final offset \(d_s\) is selected by rank, the exact sum of the composite offsets is \(T(d_s)\) minus the sum of the surviving offsets through it. Counts and sums concern offsets, so an anchor larger than 64 bits poses no arithmetic problem. The anchor enters the marking only via remainders modulo the product of one small prime with the wheel modulus.

| Anchor | \(s\) | Small prime limit | \(d_s\) | Bound on \(q_s\) | Bound on \(M_s\) |
|---:|---:|---:|---:|---:|---:|
| \(10^{25}\) | 300,000,000 | 2,000,000 | 312,075,987 | 12,075,987 | 1,811,118,268,153,931 |
| \(10^{26}\) | 963,000,000 | 5,000,000 | 999,370,052 | 36,370,052 | 17,512,103,569,436,864 |

For \(r=s+k\), restart the omission count at the actual nonprime \(B_s\). For any uniform bound \(F(k)\) on the first \(k\) omission-pair moments after a nonprime, the exact decomposition gives

\[
 M_{s+k}\le M_s^{\mathrm{upper}}+k q_s^{\mathrm{upper}}+F(k).
\]

In the elementary run, choose \(F\) from inclusion-exclusion with wheel prime products through 89. With \(\alpha=\prod_{p\mid D}(1-1/p)\) and \(D\) a product of \(k_0\) small primes, the number of coprime positions over a span of length \(y\) is at most \(\alpha y+2^{k_0}\). Apply this at \(y=j+q_j\) and sum \(q_j\le(\alpha j+2^{k_0})/(1-\alpha)\). In particular the first billion physical positions are never exhausted in either partial sieve, and the remainder of every extended certificate uses an inequality, with no local sieve in that tail.

The two wheel representations and different segment widths reproduce the same last offset, survivor count, survivor offset sum, and moment at both anchors. Direct trial division by the small sieve primes independently checked the program on two smaller windows, one at (10^{26}+107), exercising the high-anchor modular arithmetic and several segment boundaries. The two main passes checked 148,933 and 348,513 small primes in the marking lists, respectively.

## Further certified ranks and what remains

The new upper bounds were inserted into the signed tube interval test. Each candidate-free subinterval was verified by both the modular floor-sum counter and the independent recursive minimum-residue algorithm. The subintervals in the JSON cover each claimed extension consecutively. The elementary extension starts with the earlier elementary-only horizon, so its full union does not rely on Brun–Titchmarsh.

At the new analytic frontier near \(10^{25}\), rank 1,739,706,142 would require the much smaller moment 1,713,768,728,126,676. An upper bound of the type used here leaves that possibility. A lower-bound approach could certify at least 1,970,182 distinct primes over the first 869,853,071 physical offsets, since each such prime contributes at least 869,853,072 to that rank's moment. No such count was attempted. The next candidate at \(10^{26}\), rank 2,150,712,803, requires moment 65,987,623,013,729,800. More exact local information would be needed there. A survivor being a candidate means the tube has not decided that rank. No maximal empty interval is claimed.

To reproduce the sieve, build `remote248_partial_sieve.go`, run the two wheels with the base, rank and prime limits in the table and with segment sizes 65,536 wheel blocks for 210 and 131,072 for 30. Then run `python -B work/remote248_verify_moments.py --executable work/remote248_partial_sieve.exe`. The analytic run additionally compares the original 950,000,000-rank partial control at \(10^{26}\). [Sieve source](remote248_partial_sieve.go), [Exact verifier](remote248_verify_moments.py), [Results](remote248_results.json)
