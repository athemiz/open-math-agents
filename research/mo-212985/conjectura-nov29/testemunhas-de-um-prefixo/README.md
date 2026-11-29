# The nearest single-neighbor witnesses in the lower catalog

Among the 21 recorded triangular nonprime prefixes, 19 have a triangular target other than 1 or 28. **Every one of those 19 has a single-neighbor obstruction, and the smallest prime-rank radius covering all 19 is 52.** Seventeen have a witness at radius one. Each certificate uses a prime modulus. The immediate witnesses use only 2, 3, 5, and 13. Two rows require longer intervals. [Lower catalog](../../cobertura_36t.json) · [Certificate](certificate.json)

| Lower cutoff \(B\) | Triangular index \(t\) | Crossing prime \(p\) | First witnessing lag | Neighbor \(q\) | Modulus \(d\) | Local sum modulo \(d\) |
|---:|---:|---:|---:|---:|---:|---:|
| 2,923 | 2,721 | 7,937 | +28 | 8,221 | 1,361 | 654 |
| 2,432,340 | 2,345,107 | 9,239,887 | +52 | 9,240,769 | 461 | 363 |

## What a certificate checks

Write \(P(x)\) for the sum of the primes through \(x\). A row uses the catalog's canonical upper crossing \(p\) for \(Y=T(t)=t(t+1)/2\) and an actual neighboring prime \(q\) in rank order. Let \(S\) be the sum of the primes in \((\min(p,q),\max(p,q)]\). The certificate checks

\[
               d\mid Y,\qquad d\mid P(q),\qquad S\not\equiv0\pmod d.
\]

An equality \(P(p)=Y\) would make \(S=|P(q)-P(p)|\) divisible by \(d\). For example, the radius-52 witness uses \(461\mid2,345,107\) and \(P(9,240,769)=2,750,246,412,038\), a multiple of 461. The 52 intervening primes sum to \(480,497,436\), whose residue is 363. The 102 neighbors at smaller nonzero lags were all tested. [Previous two-neighbor study](../alvo-primitivo/NeighborFactors.md) · [Full witness records](certificate.json)

The verifier reconstructs the prime ranks and the local sums with a segmented Eratosthenes sieve. At **every** tested neighbor it runs Deléglise–Rivat directly at that neighbor's prime argument to obtain \(P(q)\). The catalog supplies the target and the candidate prime. The validation uses neither the catalog overshoot nor the prefix through the crossing prime. Both signs of each available lag are tested at each radius through the first one that yields a witness. This takes 194 direct prime-sum queries for the 19 cases. For the three largest cases, at \(q=2,983,842,671\), \(82,559,408,641\), and \(106,016,100,865,673\), Lagarias–Miller–Odlyzko independently reproduces the same exact neighbor sums. [Verifier](verify.py) · [primesum 1.8](https://github.com/kimwalisch/primesum/releases/tag/v1.8)

At each neighbor the verifier tests the two coprime factors \(D_0=t/\gcd(2,t)\) and \(D_1=(t+1)/\gcd(2,t+1)\), with \(D_0D_1=Y\). A divisor of \(\gcd(Y,P(q))\) can fail to divide \(S\) only if some prime power on one of the two sides fails. For each prime in \(\gcd(D_\epsilon,P(q))\), the verifier checks its entire exponent and retains the least power that fails. At the smallest successful radius, it prefers a prime modulus and then the smallest modulus, with the earlier neighbor first if tied. Thus smaller radii have been ruled out even for composite moduli. All 19 selected witnesses were prime.

The unit target has no divisor above one. The control at 28 recomputes \(P(7)=17\) and uses the next prime 11 to obtain the exact upper hit. The nearest-witness radii describe the 19 specified catalog rows. [Certificate controls](certificate.json)

Allowing arbitrarily distant neighbors gives a witness for every missed triangular target. Distance 52 suffices for this catalog. For comparison, at triangular index 999958 even the better of the two factors requires 997772 steps to reach a witnessing prime prefix, and the nonprime sum passes this target strictly between two cutoffs. [Proof, limits of the radius, and numerical control](CompleteWitnesses.md)

## Reproduction

Run with Python 3.10 or later and the `primesum` executable on the path, or pass its path explicitly. Omitting `--catalog` reads the catalog two directories above this file. The default mode compares every rebuilt field against the checked-in certificate. `--write` regenerates that JSON.

```text
python -B verify.py --primesum /path/to/primesum --search-limit 52
```
