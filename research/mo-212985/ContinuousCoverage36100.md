# Continuous computation through 630,386,234,177,496,617,696,922,238

Among positive integers through this inclusive bound, **28** is the only value common to the three sequences. The previous continuous search reached 627,366,773,146,652,585,339,346,584. The new search examines the sums \(C(b)\) of all positive nonprimes through \(b\), including 1. [Earlier endpoint and coverage](ExactPrefixEnvelopes.md) · [New verified anchors](coverage_to_36100b.json)

| Lower cutoff \(b\) | Prime count | Prime sum \(P(b)\) | Nonprime sum \(C(b)\) |
| ---: | ---: | ---: | ---: |
| 36,013,486,637,056 | 1,193,318,069,990 | 21,118,837,076,034,826,761,333,717 | 627,366,772,802,688,720,118,158,379 |
| 36,100,000,000,000 | 1,196,089,500,205 | 21,218,765,822,521,432,303,077,762 | 630,386,234,177,496,617,696,922,238 |

The starting value is below the preceding inclusive frontier. The two methods found **zero** triangular nonprime prefixes in the next 86,513,362,944 integer positions. Both counted 2,771,430,215 primes. One search eliminates blocks of 2,048 positions and inspects the surviving blocks. It rejected 42,242,412 blocks and inspected 442. The other tests the evolution of \(C(b)\) across each consecutive prime gap. Both use libprimesieve to supply the primes. At each endpoint, Deléglise–Rivat and Lagarias–Miller–Odlyzko agree on the prime sum; Gourdon and Deléglise–Rivat agree on the prime count. The differences of the endpoint counts agree with both scans. Because \(C\) increases at each successive nonprime, these checks join the two searches without any uncovered values. [Block record](blocks_to_36100b.json) · [Gap record](gaps_to_36100b.json) · [Endpoint and overlap verifier](verify_36100b.py)

## Reproduction

From this research directory, build the two existing libraries according to the earlier instructions. The following commands rerun the search and its endpoint checks. [Build instructions](ContinuousCoverage.md)

```bash
python3 busca_em_blocos.py 36013486637056 36100000000000 --width 2048 --jobs 2 \
  --primesum "$(command -v primesum)" --library ./crivo-blocos.so --output blocks_to_36100b.json
python3 distancias_em_lacunas.py 36013486637056 36100000000000 --radius 0 --jobs 2 \
  --primesum "$(command -v primesum)" --library ./distancias-lacunas.so --output gaps_to_36100b.json
python3 verify_36100b.py --primesum "$(command -v primesum)" --primecount "$(command -v primecount)"
```
