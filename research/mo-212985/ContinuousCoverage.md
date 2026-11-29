# Continuous computation through a lower cutoff of 36.2 trillion

The only common value through **633,885,438,327,708,999,026,813,890** inclusive is 28. There are 21 triangular nonprime-prefix sums through a lower cutoff of 36.2 trillion. The latest two searches covered the remaining lower-pair gap above 36 trillion and 96,796,795,232 additional nonprime cutoffs beyond 36.1 trillion. Both searches found zero new triangular nonprime-prefix sums. [Computational verification](ContinuousCoverage36200.md) · [Earlier interval](ContinuousCoverage36100.md)

The kernel-checked uniqueness theorem reaches **4,720,790,338,332,705**, inclusive. [Lean theorem and reproduction](HundredMillionLowerCutoff.md)

Earlier extensions covered another billion lower endpoints, then successive groups of 303,607,101, 607,208,009, 1,214,441,666 and 32,601,017 prime sums. The last of those upper-prefix searches reached 627,366,773,146,652,585,339,346,584. [First extension](RationalCrossings.md) · [Second extension](UpperPrimeSearchContinuation.md) · [Forty-billion-position extension](upper_prime_40b/UpperPrimeFortyBillion.md) · [Checks on the earlier frontier](ExactPrefixEnvelopes.md)

For every integer value $1\le Y\le626{,}896{,}719{,}621{,}498{,}971{,}437{,}630{,}595$, the only common value of the triangular, prime-prefix and positive-nonprime-prefix sums is 28. Here 1 counts as a nonprime. This is a finite computation. The companion Lean theorem covers all values through 8,729,068,693,022. [Combined computational record](cobertura_36t.json), [Lean certificate](CertificadoDezesseis.lean)

Let $C(b)=b(b+1)/2-P(b)$, where $P(b)$ sums all primes through $b$. The record has a gap-free list of search intervals beginning at zero. In the entire range there are 21 distinct positive values $C(b)$ equal to a triangular number. For each, the record gives the last term of the first prime prefix reaching the value, together with its distances to the two enclosing prime prefixes. Only the row for 28 has zero upper distance. The three witnesses are $t=7$, $b=9$, $p=11$. The known positive pairs begin with $C(1)=1$ and $C(9)=28$. [Intervals and all 21 pairs](cobertura_36t.json)

The final three intervals extend the previous cutoff of 33 trillion by one trillion each. A block scan either excluded the entire block or examined its individual nonprimes. Independently, a prime-gap scan advanced the triangular index across each run of nonprimes. Both use libprimesieve to supply primes. Both counted 96,241,206,353 primes and found zero triangular nonprime prefixes in the extension. At 36 trillion, the prime count is 1,192,886,020,432 and the prime sum is 21,103,280,378,519,028,562,369,405. The prime sums on either side of the value cutoff are 626,896,719,621,484,449,220,164,306 and 626,896,719,621,686,092,400,809,123. The latter ends at prime 201,643,180,644,817. Independent sums and counts checked the boundaries, including the first prime beyond the value cutoff. Since $C$ strictly increases at successive nonprimes, this cutoff in endpoint $b$ gives the closed value range above. [Block and gap records](cobertura_36t.json), [endpoint anchors](ancoras_dos_blocos_34a36t.json)

## Reproduction

Build the two libraries with libprimesieve installed. The Python drivers also require the primesum executable.

```bash
cc -O3 -shared -fPIC crivo_em_blocos.c -lprimesieve -o crivo-blocos.so
cc -O3 -shared -fPIC distancias_em_lacunas.c -lprimesieve -o distancias-lacunas.so
for start in 33000000000000 34000000000000 35000000000000; do
  end=$((start+1000000000000))
  python3 busca_em_blocos.py "$start" "$end" --width 2048 --jobs 2 \
    --primesum "$(command -v primesum)" --library ./crivo-blocos.so --output "blocks-$start.json"
  python3 distancias_em_lacunas.py "$start" "$end" --radius 0 --jobs 2 \
    --primesum "$(command -v primesum)" --library ./distancias-lacunas.so --output "gaps-$start.json"
done
```

The block driver also accepts a start of zero and can rerun the earlier intervals. The gap driver supports a separate check beginning at 9, where $C(9)=28$. For each of the 21 pairs, running primesum at the reported upper prime and at the preceding integer reproduces its bracket. The final prime count was checked with primecount's Gourdon and Deleglise–Rivat algorithms and an independent Lehmer implementation. The final prime sums were checked with the Deleglise–Rivat and Lagarias–Miller–Odlyzko implementations in primesum. [primesieve](https://github.com/kimwalisch/primesieve), [primesum](https://github.com/kimwalisch/primesum), [primecount](https://github.com/kimwalisch/primecount)

To recalculate all 21 candidate values, confirm the nonprime and prime endpoints, and check both sides of every bracket with both prime-sum algorithms, run `python3 auditar_pares_da_cobertura.py cobertura_36t.json --primesum "$(command -v primesum)"`. [Candidate verifier](auditar_pares_da_cobertura.py)
