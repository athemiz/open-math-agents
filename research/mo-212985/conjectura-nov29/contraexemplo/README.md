# Exact search through 45,500,250,000,000

The only common positive value of the triangular, prime-prefix and nonprime-prefix sums through **1,001,680,542,357,579,626,122,652,208**, inclusive, is **28**. The preceding continuous scan ended at nonprime cutoff 45,500,000,000,000. Three exact scans agreed on the next 250,000,000 integer positions, including 7,949,930 primes and 242,050,070 nonprime cutoffs. None gave a new triangular nonprime prefix. All scans use libprimesieve for prime generation. The block scan and the consecutive-prime-gap scan use different equality tests. Lagarias–Miller–Odlyzko and Deléglise–Rivat independently check the nonprime-prefix sums at the interval boundaries. [Scan record](rank_blocks_result.json)

At the new cutoff \(B=45{,}500{,}250{,}000{,}000\), the nonprime-prefix sum is \(C(B)=1{,}001{,}680{,}542{,}357{,}529{,}827{,}395{,}597{,}654\). Any later common value must be at least the maximum of the first values of the three sequences strictly above \(C(B)\).

| Sequence | First value above \(C(B)\) |
| --- | ---: |
| Triangular | 1,001,680,542,357,568,062,711,736,015 |
| Nonprime prefix | 1,001,680,542,357,575,327,645,597,656 |
| Prime prefix | 1,001,680,542,357,579,626,122,652,209 |

The prime prefix ends at prime 255,822,213,231,881. Direct Deléglise–Rivat and Lagarias–Miller–Odlyzko sums confirm it and its predecessor, which equals 1,001,680,542,357,323,803,909,420,328. Gourdon and Deléglise–Rivat both give \(\pi(B)=1{,}496{,}059{,}173{,}701\). [Upper bracket and count record](upper_from_previous_result.json)

## Exact block test

Let \(b\) be the start of the block, \(T(t)\) the first triangular value at least \(C(b)\), \(r=T(t)-C(b)\), and \(g=b-t\). After \(m\) nonprimes of the block, write the new ceiling index as \(t+m+d\). Each nonprime \(n\) increases the ceiling index by at least one. The preceding ceiling index is at most \(n-1\), and its residual is smaller than the index, so the increment \(n\) exceeds the residual. Thus \(d\) is nondecreasing and its final value \(D\) bounds all earlier values in the block.

If the block has \(k\) primes and \(M\) nonprimes, let \(e\) be the sum of the first \(m\) nonprime offsets minus \(T(m)\). Each nonprime offset differs from its rank by the number of earlier primes, so \(0\le e\le mk\). Equality requires

\[
r+dt-mg=e-dm-T(d)\in[-MD-T(D),\, Mk].
\]

When this interval is shorter than one period, each \(d\) yields at most one possible nonprime rank. A modular test skips the block when no residue reaches the interval. After translating it to \([0,h]\), test whether an affine progression modulo \(g\) reaches this interval. Reverse the finite progression if needed so its step \(a\) is at most \(g/2\). After the first residue, the only new minima are the landing residues after wraps. The landing after wrap \(q\), from starting residue \(s\), is \((s-qg)\bmod a\). This gives a smaller modular progression, reducing the modulus by at least half per iteration. For each surviving rank, binary search locates its nonprime cutoff among the sorted prime endpoints and the exact sum decides equality. The fallback checks individual nonprimes when the error interval is too wide. [Scanner source](rank_blocks.c)

## Timing

All times are single-worker medians of five rounds on the same 250-million-position window and machine. Anchor preparation is outside the timed region for both scans. The reference is compiled from the existing 2,048-position block scanner in the same compilation unit.

| Method | Median seconds |
| --- | ---: |
| Reference block scan | 0.11455 |
| Rank pruning with 32,768-position fixed blocks | 0.10748 |
| Rank pruning with buffered primes and blocks capped at 65,536 | 0.10135 |
| Prime counting alone with libprimesieve | 0.09321 |

The fastest tested variant reduced elapsed time by about 12%. Its 7,808 blocks needed 271 exact rank checks. Prime sieving still accounts for most of the runtime on this window. [All benchmark rounds](rank_blocks_result.json)

## Reproduction

Run from Python 3.10 or later without `-O`. Set `RESEARCH_ROOT` to the directory containing `crivo_em_blocos.c`, `distancias_em_lacunas.c`, `cobertura_36t.json` and `excesso-zero-nov29`. Set `RANK_DIR` to the directory containing this file. The commands below assume libprimesieve headers and the shared library are installed. Set `PRIMESIEVE_LIB` to the full path of that shared library, and `PS` and `PC` to the executables for primesum and primecount.

```sh
cc -O3 -march=native -shared -fPIC -I"$RESEARCH_ROOT" \
  "$RANK_DIR/rank_blocks.c" -lprimesieve -o "$RANK_DIR/rank_blocks.so"
cc -O3 -march=native -shared -fPIC \
  "$RESEARCH_ROOT/distancias_em_lacunas.c" -lprimesieve -o "$RANK_DIR/prime-gaps.so"
cc -O3 -march=native -shared -fPIC \
  "$RESEARCH_ROOT/excesso-zero-nov29/auditoria-segmentada/scan.c" \
  -lprimesieve -o "$RANK_DIR/segment.so"
```

Quick controls compare the modular test against explicit enumeration for 121,116 inputs and both new scanners against a direct nonprime sieve through 320,000. They need only the rank scanner and its libprimesieve dependency.

```sh
python3 -B "$RANK_DIR/verify_rank_blocks.py" \
  --scanner "$RANK_DIR/rank_blocks.so" --quick
```

The full check also examines windows containing every cataloged lower pair past 320,000, reruns the preceding reference scanner, the new block scans and the separate prime-gap scan, and checks both terminal sums against the two primesum algorithms. The second command performs the independent upper-bracket and prime-count checks.

```sh
python3 -B "$RANK_DIR/verify_rank_blocks.py" \
  --research-root "$RESEARCH_ROOT" --scanner "$RANK_DIR/rank_blocks.so" \
  --gap-library "$RANK_DIR/prime-gaps.so" --primesieve-library "$PRIMESIEVE_LIB" \
  --primesum "$PS" --output "$RANK_DIR/rank_blocks_result.json"
python3 -B "$RANK_DIR/upper_from_previous.py" \
  --research-root "$RESEARCH_ROOT" --gap-library "$RANK_DIR/prime-gaps.so" \
  --segment-library "$RANK_DIR/segment.so" --primesieve-library "$PRIMESIEVE_LIB" \
  --primesum "$PS" --primecount "$PC" --frontier-result "$RANK_DIR/rank_blocks_result.json" \
  --output "$RANK_DIR/upper_from_previous_result.json"
```

On Windows with the LLVM binaries from Lean and the MSYS2 UCRT64 primesieve package, `build.ps1 -ResearchRoot PATH -PrimeRoot PATH -LeanRoot PATH` builds the rank DLL. Both Python drivers accept `--dll-dir` for the libprimesieve dependencies. Use the `.dll` paths in the commands above. The optional `--catalog`, `--previous-upper`, and `--previous-coverage` flags accept direct file paths. [Windows build script](build.ps1)

Pass `--audit-lmo` to the upper-bracket driver to recalculate the two prime sums with Lagarias–Miller–Odlyzko as well.
