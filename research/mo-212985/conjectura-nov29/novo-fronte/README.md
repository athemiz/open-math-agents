# Exact search through 46,000,250,000,000

The only common positive value of the triangular, prime-prefix, and nonprime-prefix sums through **1,023,828,416,264,468,708,305,655,810**, inclusive, is **28**. The previous continuous checkpoint ended at 45,500,250,000,000. Two exact searches of the next 500,000,000,000 integer positions agreed on 15,896,116,861 primes and 484,103,883,139 nonprime cutoffs. Neither found a triangular nonprime prefix. [Previous checkpoint](../contraexemplo/README.md) · [New certificate](certificate.json)

Both searches use libprimesieve for prime generation. The first tests exact candidates after pruning blocks by their nonprime ranks. The second advances through consecutive prime gaps and tests where the triangular residual can reach zero. The certificate records their matching terminal states, prime counts, and hit lists for each of 25 adjacent intervals. Every boundary sum was checked independently against Deléglise–Rivat. Lagarias–Miller–Odlyzko confirmed the initial and final sums, and Gourdon and Deléglise–Rivat confirmed the prime counts at both ends. [Block method](../contraexemplo/rank_blocks.c) · [Gap method](../../distancias_em_lacunas.c)

## Inclusive value bound

Let \(C(B)\) sum all positive nonprimes through \(B\), including 1. At the new cutoff of 46,000,250,000,000, the sum is 1,023,828,416,264,269,928,285,057,291. A common value above \(C(B)\) must be at least the maximum of the first values of the three sequences strictly above it.

| Sequence | First value above \(C(B)\) |
| --- | ---: |
| Triangular | 1,023,828,416,264,314,436,929,911,253 |
| Nonprime prefix | 1,023,828,416,264,315,928,535,057,292 |
| Prime prefix | 1,023,828,416,264,468,708,305,655,811 |

The nonprime successor adds \(B+1\), which is divisible by 3. The prime successor ends at 258,678,930,164,099, with predecessor sum 1,023,828,416,264,210,029,375,491,712. The sums bracket \(C(B)\), and their difference is the terminal prime. The prime counts at the terminal prime and the preceding integer are 8,045,168,838,556 and 8,045,168,838,555, respectively. [Prime bracket and independent computations](certificate.json)

This gives a necessary ratio of the numbers of summands for every possible second triple. The nonprime rank at the cutoff is \(J=44\,488\,294\,709\,438\), and the prime rank at the next prime prefix is \(I=8\,045\,168\,838\,556\). Any later common value has ranks \(j>J,\ i\ge I\). Using the strictly increasing normalized prime sums \(U_i\) and decreasing normalized nonprime sums \(V_j\), one obtains \(j/i=U_i/V_j\ge U_I/V_J>J/I\), since the prime prefix at \(I\) exceeds the nonprime prefix at \(J\). In particular \(j/i>5.52981492\). [Proof of rank monotonicity](../ranks/RankMonotonicity.md)

## Reproduction

Run with Python 3.10 or newer and assertions enabled. Keep this directory beside `contraexemplo`, which holds the previous checkpoint, the rank scanner, and its Python bindings. The defaults find the Windows binaries in the research workspace. For other layouts, pass `--rank-library`, `--gap-library`, `--primesieve-library`, `--primesum`, and `--primecount` with full paths. On Windows, add a DLL dependency directory with `--dll-dir` when needed. The previous checkpoint gives the scanner build commands. [Build instructions](../contraexemplo/README.md#reproduction)

```text
python -B extend_frontier.py --benchmark
python -B extend_frontier.py --advance 500000000000 --workers 6 --rescan --audit-lmo --output certificate.json
```

The benchmark checks the first billion positions against the prime-gap scanner and compares four caps for the buffered rank scanner. The 131,072 cap had a median of 0.290 seconds in three runs, versus 0.561 seconds for the prime-gap scan. The full run stores an exact checkpoint after each 20-billion-position interval. Omit `--rescan` to resume from those files. [Benchmark record](benchmark.json) · [Driver](extend_frontier.py)
