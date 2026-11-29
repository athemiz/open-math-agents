# Using proved primes and composite offsets in opposite directions

After \(10^{25}\), the first **1,814,819,276** nonprime ranks give no triangular prefix. After \(10^{26}\), the corresponding exclusion reaches **3,052,319,093** ranks. Both results can use elementary tail estimates. They assume the published starting sums of primes at the two decimal powers. These are separate windows at different heights. [Starting values](pivot_sieve244_decimal_horizons.md)

At the former frontier after \(10^{25}\), rank 1,739,706,142 would require the omission moment \(M_r\) to equal 1,713,768,728,126,676. Among the first 64,000,000 offsets there are 1,110,527 individual primality witnesses given by PARI's definitive test. Their offset sum is 35,536,273,749,841. If these offsets are \(d_1<\cdots<d_k<r\), the corresponding primes contribute at least \(\sum_{i=1}^k (r-d_i+i)\) to \(M_r\). Indeed at most \(d_i-i\) nonprimes precede the \(i\)-th listed prime. At the stated rank this gives 1,897,071,004,671,121, already larger than the required value. A replay checked the arithmetic, all block totals and an evenly spaced sample of 2,048 primality results by a separate PARI mode. [Prime witness and reproduction](prime_lower249_certificate.md)

For an upper bound, the broad sieve marks every even offset after the even anchor and each odd multiple of the sieving primes. All prime divisors used are smaller than the anchor. Each unmarked offset is allowed to be prime. Write \(x\) for the offset where the \(s\)-th mark occurs, \(v\) for the number of unmarked offsets up to \(x\), and \(Z\) for their sum. Then \(x-v=s\). The first \(s\) true nonprime offsets are componentwise at most the first \(s\) marked offsets. Consequently \(q_s\le v\) and \(M_s\le T(x)-Z-T(s)\), where \(q_s\) counts the actual primes passed.

| Anchor | Rank \(s\) | Sieve bound | Last marked offset \(x\) | \(v\) | Upper bound on \(M_s\) |
|---:|---:|---:|---:|---:|---:|
| \(10^{25}\) | 1,800,000,000 | 30,000,000 | 1,860,627,200 | 60,627,200 | 54,564,045,186,304,548 |
| \(10^{26}\) | 2,150,712,803 | 1,200,000,000 | 2,210,626,361 | 59,913,558 | 64,428,403,754,995,699 |

The second row falls below the unique required moment of 65,987,623,013,729,800. The sieve generates its small primes in segments. It stores one bit per odd physical offset and computes the translated remainder of a 128-bit anchor exactly. Four trial-division controls, including an anchor above \(2^{100}\), check the offset arithmetic. A larger overlap reproduces the count, sum and last offset of the prior independently implemented wheels at rank 963,000,000 after \(10^{26}\). Primecount independently gives 1,857,859 and 60,454,705 primes through the two limits. [Sieve](wide_decimal_sieve.go) · [Audit](audit_wide_sieve.py) · [First record](wide_decimal_25.json) · [Second record](wide_decimal_26.json)

For \(r<s\), monotonicity gives \(M_r\le M_s\). For \(r=s+h\), use the earlier bound \(M_r\le M_s+h q_s+F(h)\), where \(F\) is a uniform upper bound on omissions in the remaining \(h\) ranks. Starting from the previously certified rank, the signed modular interval test skips ranges containing no candidate. At every remaining single rank the checker takes integer square roots of the elementary enclosure from \(M_r=0\) to \(M_r=T(r)\), then applies the proved bounds to the only possible triangular index, if any. The union of skipped intervals and individually checked ranks is verified consecutively. At \(10^{25}\) the known primes are all passed before rank 1,814,819,276, so the physical width there is at least 1,815,929,803. [Prior signed test](remote248_moments.md) · [Successor checker](decimal_moment_successors.py) · [Complete interval lists](decimal_moment_successors.json)

The next undecided ranks are 1,814,819,277 and 3,052,319,094. Their exact required moments are 8,352,706,668,801,761 and 111,481,590,587,246,911. Both lie inside the presently certified enclosures.

Reproduce the two broad records by building the Go file and running the first two commands below. The second run uses the default arguments. Then pass the prime witness JSON to the successor checker.

~~~text
wide_decimal_sieve -base 10000000000000000000000000 -limit 30000000 -span 1900000000 -rank 1800000000
wide_decimal_sieve
python decimal_moment_successors.py --prime-witness prime_lower249_certificate.json --output decimal_moment_successors.json
~~~
