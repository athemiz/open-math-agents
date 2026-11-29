# Continuous search through a lower cutoff of 36.2 trillion

The only common value of the three positive prefix sequences through **633,885,438,327,708,999,026,813,890** inclusive is **28**. Across every nonprime cutoff from 1 through 36,200,000,000,000, there are exactly 21 triangular nonprime-prefix sums. Only 28 is also a prime prefix. [Anchors and combined record](coverage_to_36200b.json) · [All 21 lower coincidences and upper brackets](cobertura_36t.json)

| Exclusive start | Inclusive end | Nonprime positions tested | Triangular nonprime-prefix sums |
| ---: | ---: | ---: | ---: |
| 36,000,000,000,000 | 36,013,486,637,056 | 13,054,587,498 | 0 |
| 36,013,486,637,056 | 36,100,000,000,000 | 83,741,932,729 | 0 |
| 36,100,000,000,000 | 36,200,000,000,000 | 96,796,795,232 | 0 |

The first interval fills the missing stretch in the inventory of lower pairs. Earlier work had checked the triple intersection there by searching the prime prefixes. The middle row reuses the prior lower search. The last row adds 100 billion integer positions to the former frontier. A scan in blocks and a scan along consecutive prime gaps each covered the first and last intervals, using the same libprimesieve prime generator. The block method rejected 48,827,572 blocks and inspected 554 in the last interval. Both scans counted 3,203,204,768 primes there. [Bridge in blocks](blocks_lower_bridge244.json) · [Bridge by gaps](gaps_lower_bridge244.json) · [Earlier middle interval](ContinuousCoverage36100.md) · [Extension in blocks](blocks_to_36200b.json) · [Extension by gaps](gaps_to_36200b.json)

At all four cutoffs the Deléglise–Rivat and Lagarias–Miller–Odlyzko prime sums agree. Gourdon and Deléglise–Rivat give the same prime count. At 36.2 trillion the prime sum is 21,334,561,672,309,100,973,186,110 and the prime count is 1,199,292,704,973. Subtracting the prime sum from the triangular number at that cutoff gives the stated closed value bound. The verifier also checks the count increments, nonprime-sum endpoints, overlap with the earlier record and every interval boundary. [Verifier](verify_36200b.py)

## Reproduction

Build the two libraries as in the prior search. Rerun the block and gap drivers with the displayed exclusive/inclusive endpoints in the first and last rows, using block width 2048, gap radius 0 and two workers. Write the JSON records under the four filenames linked above. Then run the command below from the research directory. [Drivers and build instructions](ContinuousCoverage.md)

```bash
python3 verify_36200b.py --primesum /path/to/primesum --primecount /path/to/primecount
```
