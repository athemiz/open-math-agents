# Prime-power differences from known triangular prefixes

For each of the 21 triangular nonprime-prefix sums through lower cutoff 36 trillion, consider **every larger triangular nonprime-prefix sum**, with no upper cutoff. The only pair whose difference is a prime power is $(1,28)$, with $28-1=3^3$. At the two endpoints of this pair the nonprime cutoffs are 1 and 9. The list of the 21 starting values comes from the earlier continuous lower search. [Starting values and search records](cobertura_36t.json) · [Original search](ContinuousCoverage.md)

Apply the same question to the ten triangular prime-prefix sums listed in OEIS A066527. None has a larger triangular prime-prefix partner at a prime-power difference. The continuous triple search places every possible second triple above both lists. Hence a second triple would differ from **each** of these ten values, and from each of the 21 lower values, by a number having at least two distinct prime divisors. The two lists both contain 28. [OEIS A066527](https://oeis.org/A066527) · [Input upper cutoffs](two_index_windows.json) · [Checked prime sums](listed_prime_power_partners.json)

## Why the list of possible partners is finite

For an earlier triangular index $a$ and a later index $b=a+d$, the difference is $d(2a+1+d)/2$. The cases $d=1,2$ can be tested directly. For $d\ge3$ the two normalized factors both exceed 1. If the difference is a prime power, its odd prime base must divide $A=2a+1$. For each prime $\ell$ dividing $A$, put $h=\ell^{v_\ell(A)}$ and $C=A/h$. The only options are $d=h$ if $(C+1)/2$ is a power of $\ell$ (including 1), and $d=2h$ if $C+2$ is a positive power of $\ell$. This bounds $b$ in terms of $a$ and accounts for arbitrarily distant later indices. The arithmetic reduction and the special cases of 10 and 28 have Lean proofs. [Classification and proof](difference243_prime_power_differences.md) · [Lean module](difference243_TriangularPrimeDifferences.lean)

## The exact membership checks

The 21 lower starting values give 19 candidate later triangles. Nine starting values admit no candidate at all. The largest candidate is 1,880,598,099,104,076,430. For each candidate we found the first prime prefix and the first nonprime prefix reaching it, then recomputed both adjacent sums with Deléglise–Rivat and Lagarias–Miller–Odlyzko. The only candidate reached exactly by a nonprime prefix is 28. The only candidates reached exactly by prime prefixes are 10 and 28. Both arose from the starting value 1. This directly checks the classification independently of the coverage bound on triples. [All 19 membership checks](lower_prime_power_membership.json) · [Verification program](check_lower_partner_membership.py)

The ten upper starting values give 13 candidate later triangles, including seven at index distances 1 or 2. All 13 lie strictly between consecutive prime sums. A separately implemented check also covers the six candidates at distance at least 3. The greatest candidate, 370,637,836,864,177,285,585, falls strictly between the prime sums 370,637,836,789,403,545 and 370,637,836,925,886,555, separated by the prime 136,483,010,611. [Verification program](check_listed_prime_power_partners.py) · [Independent six brackets](difference243_controls.json)

Two further programs independently enumerated **every** triangular prime prefix with terminal prime at most 100,000,000. They found the five starting primes 5, 11, 1,327, 8,539 and 1,207,429. The Python program used a segmented odd sieve and integer square roots. The Go program used a full sieve and advanced a running triangular index. The prime-power reduction gave ten later candidates for those five seeds, and the programs agreed on all strict brackets. This supplies an independent range of coverage for the earlier upper cutoff. [Complete seed scan](unbounded_prime_power_partners.json) · [Python enumeration](check_unbounded_prime_power_partners.py) · [Independent Go scan](verify_prime_power_seed_scan.go)

The earlier exhaustive scan by **value** found the first seven triangular prime prefixes through $10^{18}$. All seven belong to the ten checked here. Thus the exclusion of a later prime-power partner also holds for every earlier triangular prime-prefix value at most $10^{18}$. [Earlier exhaustive record](exhaust-1e18.json) · [Earlier sieve](exhaust.go)

The conclusions for the 21 and ten listed starting values combine a general mathematical reduction with exact numerical checks. A new triple whose differences from these values have multiple prime factors remains possible.

~~~sh
python3 -B check_unbounded_prime_power_partners.py scan.json
go run verify_prime_power_seed_scan.go scan.json
python3 -B check_listed_prime_power_partners.py two_index_windows.json cobertura_36t.json coverage_to_36100b.json "$(command -v primesum)" listed.json
python3 -B check_lower_partner_membership.py cobertura_36t.json "$(command -v primesum)" lower.json
~~~
