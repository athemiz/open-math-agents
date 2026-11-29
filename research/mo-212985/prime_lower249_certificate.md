# A deterministic lower moment at the anchor \(10^{25}\)

Use the previously recorded exact sum

\[
P(10^{25})=876268031750623105684911815303505535704119354853.
\]

Let \(B=10^{25}\), \(r=1,739,706,142\), and let \(d_j\) be the offset of the \(j\)-th positive nonprime strictly after \(B\). Then \(j\le d_j\le2j\), because all \(B+2j\) are nonprime. If \(M_r=\sum_{j=1}^r(d_j-j)\), the sum at rank \(r\) is

\[
C(B+d_r)=C(B)+rB+T(r)+M_r,\qquad 0\le M_r\le T(r).
\]

The resulting integer interval contains exactly one triangular number. Integer square roots give its index \(9,911,985,872,492,897,605,217,151\). Its difference from \(C(B)+rB+T(r)\) is \(1,713,768,728,126,676\). This computation uses the published anchor value and no new remote prefix sum. [Previously verified decimal anchors and upper bounds](remote248_moments.md)

## Lower bound by individual proven primes

In the sum defining \(M_r\), the summand \(d_j-j\) counts the primes after \(B\) strictly before the \(j\)-th nonprime. For any proved prime \(B+d\) with \(0<d<r\), there are at most \(d-1\) nonprimes before it, so it contributes at least \(r-d+1\) to \(M_r\). We sum the conservative weight \(r-d\). If the certified offsets are \(d_1'<\cdots<d_c'\), each offset \(d_i'\) also has at least \(i-1\) earlier certified primes. Accordingly \(\sum_i(r-d_i'+i)\) is a second, stronger certified lower bound. Neither inequality needs completeness of the prime list.

PARI/GP 2.19.1 enumerates the candidate offsets in short windows. The runner calls `isprime(p,0)` individually before recording each proved prime. This is PARI's definitive primality test, using its Pocklington and APRCL methods at these sizes. Its preliminary `forprime` filter plays no role in the proof of positivity since the result uses only the accepted integers. Two single-threaded subprocesses handle disjoint windows. Python checks that the offsets in every block are strictly increasing, distinct, and in range, then recomputes \(r\#\mathrm{offsets}-\sum d\) in exact integer arithmetic. [PARI/GP documentation for `isprime`](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#isprime) · [Runner](prime_lower249_certify.py)

In a single-thread pilot on the first million offsets, 17,549 primes were individually proven and added weight 30,521,276,772,079 in 7.565 seconds of GP time. For the first 100,000 offsets, default `isprime`, the direct `p-1` method, and APRCL-only mode each certified 1,689 primes. Their respective times, including `forprime`, were 0.877, 0.849, and 2.221 seconds on that run.

## Result

The first 60 million physical offsets alone supply 1,041,200 proven primes with conservative weight 1,780,143,615,269,622. The complete run through 64 million consumed 232.707 seconds of elapsed time across the two subprocesses. It proves the following totals.

| Quantity | Exact value |
|---|---:|
| Proven primes | 1,110,527 |
| Sum of their offsets | 35,536,273,749,841 |
| Conservative lower bound for \(M_r\) | 1,896,454,369,006,993 |
| Required moment of the only triangle | 1,713,768,728,126,676 |
| Positive margin | 182,685,640,880,317 |

Hence rank \(1,739,706,142\) is excluded. The first uncorrected witness prefix stops at offset 57,728,943 after 1,001,711 proved primes, with weight 1,713,768,869,429,677. Including the index correction, the first sufficient prefix stops at offset 57,711,979 after 1,001,413 proved primes. The stronger full-list weight is 1,897,071,004,671,121. [Exact totals](prime_lower249_certificate.json) · [Compressed proven offsets](prime_lower249_certificate.txt.gz)

The same ordered list gives the affine lower bound \(M_s\ge1,110,527s-34,919,638,085,713\) at every rank \(s\ge64,000,000\). It also improves the width in physical cutoff positions. Before the \(r\)-th nonprime there are at least 1,110,527 actual primes, because their offsets are all less than \(r\). Thus \(d_r\ge r+1,110,527=1,740,816,669\). Combined with the previous coverage by rank, the certified interval of physical cutoffs extends through at least \(10^{25}+1,740,816,669\). [Previous rank coverage](remote248_moments.md)

The independent arithmetic audit checked the ordered list and its hashes, regenerated the unique candidate triangle, and directly rechecked 2,048 evenly spaced entries via `isprime(p,1)` in 0.665 seconds. [Audit results](prime_lower249_audit.json)

## Reproduction

Run the following commands from the workspace. The second command checks the anchor arithmetic, blocks, hashes and integer proof margin. It directly rechecks a sample of the listed primes via the `p-1` method without invoking `forprime`. Omit `--sample` to recheck the entire list.

```text
python work/prime_lower249_certify.py --gp work/gp64-2-19-1.exe --span 64000000 --width 4000000 --workers 2 --out work/prime_lower249_certificate
python work/prime_lower249_verify.py work/prime_lower249_certificate.json --gp work/gp64-2-19-1.exe --sample 2048 --out work/prime_lower249_audit.json
```
