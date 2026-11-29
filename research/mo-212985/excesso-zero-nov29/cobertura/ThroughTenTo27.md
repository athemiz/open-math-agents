# The unique common sum through 1,001,669,529,049,152,996,526,375,106

The only value in the three-way intersection through **1,001,669,529,049,152,996,526,375,106**, inclusive, is **28**. The computational search tests every positive nonprime cutoff through 45,500,000,000,000. It finds exactly 21 triangular nonprime-prefix sums in that full range. Their prime-prefix brackets leave 28 as the unique common value, with triangular index 7, nonprime cutoff 9 and prime cutoff 11. [Verified record](coverage.json) · [All 21 lower pairs and their upper brackets](../../cobertura_36t.json)

The previous continuous search ended at 36,200,000,000,000. Across the next 9,300,000,000,000 integer positions there are 296,758,518,798 primes and 9,003,241,481,202 nonprime endpoints. Neither search method found a new triangular nonprime prefix. Both methods use libprimesieve to generate primes. One rejects blocks or inspects individual endpoints inside them. The other advances through the intervals between consecutive primes and checks when the running sum can meet a triangular number. Two independent prime-sum algorithms, Deléglise–Rivat and Lagarias–Miller–Odlyzko, check the boundary sums. Two prime-counting algorithms, Gourdon and Deléglise–Rivat, check the counts. [Earlier continuous search](../../ContinuousCoverage36200.md) · [Block records](blocks-complete.json) · [Prime-gap records](gaps-complete.json) · [Fourteen boundary checks for the final thirteen intervals](anchors.json)

In the first 200 billion positions of the extension the two scans also listed every pair with \(\lvert T(t)-C(B)\rvert\le2048\). They agreed on 22 pairs. The smallest absolute difference is 66, at \(B=36{,}277{,}943{,}004{,}263\) and \(t=35{,}682{,}475{,}845{,}960\). The rest of the extension used thirteen adjoining intervals of length 700 billion and searched for exact equality. [Near pairs from blocks](blocks.json) · [Near pairs from prime gaps](gaps.json)

For the 22 near pairs, an independent segmented sum of 39,793,725,034 primes also verified the upper prime brackets. Among these pairs the smallest span of the three sums is 5,667,866,237,899. For arbitrary triples of indices with nonprime cutoff in that 200-billion-position interval the proven lower bound on the span is 2,049. [Segmented audit and exact distances](../auditoria-segmentada/Reproducao.md)

## The last cutoffs

At \(B_0=45{,}500{,}000{,}000{,}000\), the prime count is 1,496,051,223,771 and the prime sum is 33,455,470,950,934,207,901,161,118. The nonprime sum is 1,001,669,529,049,088,542,098,838,882. A larger triple must reach the first term of each sequence above this last value.

| Sequence | First index or cutoff above \(C(B_0)\) | First value above \(C(B_0)\) |
|---|---:|---:|
| Triangular | 44,758,675,785,798 | 1,001,669,529,049,112,485,727,141,301 |
| Nonprime prefix | 45,500,000,000,001 | 1,001,669,529,049,134,042,098,838,883 |
| Prime prefix | 255,820,784,974,523 | 1,001,669,529,049,152,996,526,375,107 |

The third value is largest. Its preceding prime sum is 1,001,669,529,048,897,175,741,400,584, already below \(C(B_0)\). This proves the inclusive bound in the title. A larger solution requires at least 7,959,031,204,476 prime terms and 44,003,948,776,230 nonprime terms. The continuous result checked by Lean has its own inclusive bound of 210,306,232,365,867,099. [Upper bracket](upper.json) · [Endpoint verifier](check_coverage.py) · [Lean certificate](../lean/Reproduction.md)

## Reproduction

From this directory, compile the two C libraries in the research root as indicated below, with libprimesieve available. Set `PS` and `PC` to the paths of the primesum and primecount executables. Two of the thirteen prime-gap intervals in the original run used two workers and the others used three. Worker partitions can differ because the two methods compare the sorted candidates and the totals at every interval boundary.

```sh
cc -O3 -shared -fPIC ../../crivo_em_blocos.c -lprimesieve -o crivo-blocos.so
cc -O3 -shared -fPIC ../../distancias_em_lacunas.c -lprimesieve -o distancias-lacunas.so
python3 -B block_pairs.py 36200000000000 36400000000000 --width 1536 --radius 2048 --jobs 3 --library ./crivo-blocos.so --primesum "$PS" --output blocks.json
python3 -B ../../distancias_em_lacunas.py 36200000000000 36400000000000 --radius 2048 --jobs 2 --library ./distancias-lacunas.so --primesum "$PS" --output gaps.json
python3 -B scan_trillion.py blocks --location . --drivers ../.. --library ./crivo-blocos.so --primesum "$PS" --jobs 3
python3 -B scan_trillion.py gaps --location . --drivers ../.. --library ./distancias-lacunas.so --primesum "$PS" --jobs 3
python3 -B check_coverage.py anchors --folder . --primecount "$PC" --primesum "$PS"
python3 -B first_upper.py 45500000000000 --library ./distancias-lacunas.so --primesum "$PS" --output upper.json
python3 -B check_coverage.py verify --folder . --previous ../../coverage_to_36200b.json --primecount "$PC" --primesum "$PS"
```

The scan driver reuses completed per-interval files when they are present. A fresh directory for those files forces all thirteen intervals to run again. [Block and gap algorithms](../../ContinuousCoverage.md) · [Near-pair block driver](block_pairs.py) · [Consecutive-interval driver](scan_trillion.py) · [Prime bracket calculation](first_upper.py)
