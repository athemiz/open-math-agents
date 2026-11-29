# A continued-fraction sieve for triangular prime prefixes

Let \(P(x)=\sum_{p\le x}p\), \(T(t)=t(t+1)/2\), and \(C(b)=T(b)-P(b)\). **28 is the only positive value in all three sequences through 1,076,827,307,225,469,958,184,320,139 inclusive.** The preceding search rules out a second triple through \(1{,}068{,}851{,}086{,}532{,}698{,}091{,}274{,}682{,}175\). Its first unchecked prime prefix ends at \(p=264{,}393{,}791{,}432{,}227\). Two exact scans through \(265{,}393{,}791{,}432{,}226\) find zero triangular prime sums among **30,111,015,122** new prime prefixes. [Previous frontier](../fronte-47/README.md) · [New certificate](upper-frontier.json) · [Audited endpoints](summary.json)

This covers all new possible common values through \(P(265393791432226)=1{,}076{,}827{,}307{,}225{,}430{,}033{,}182{,}193{,}075\). The next triangular value is \(T(46{,}407{,}484{,}465{,}880)\), which exceeds this sum by 39,925,002,127,065. The next triangular value minus one is the stated inclusive bound. An independent segmented Eratosthenes sieve and integer square comparisons also check the last billion positions. They find 30,104,869 primes, zero hits, and the same terminal prime sum. [Independent scan](independent-prime-generator.json)

Suppose a later triple uses \(i\) primes and \(j\) positive nonprimes. Here the terminal upper rank is \(I=8{,}247{,}426{,}946{,}772\). The sum at the separate nonprime cutoff \(b=47{,}175{,}000{,}000{,}000\) is smaller than \(P\) at its terminal rank and has rank \(J=45{,}625{,}718{,}322{,}305\). The strictly increasing normalized prime sums \(U_i=\sqrt{8P_i+1}/i\) and decreasing normalized nonprime sums \(V_j=\sqrt{8C_j+1}/j\) imply

\[
\frac ji=\frac{U_i}{V_j}\ge\frac{U_I}{V_J}>\frac JI>5.53211548.
\]

Both exact prime-sum and both exact prime-count methods check the lower anchor. [Monotonicity](../ranks/RankMonotonicity.md) · [Lower anchor](lower-rank-anchor.json)

## A condition on the rank within a block

The independent billion-position scan uses the previously published segmented Go sieve with `-start 265392791432226 -end 265393791432226` and the path to primesum. [Independent sieve source](../../upper_prime_40b/segmented_triangle.go)

In a block of \(L\) successive primes \(p_1,\ldots,p_L\), write \(P_0\) for the prime sum just before the block, and let \(r=T(t)-P_0\) be the nonnegative slack to the least triangular ceiling. Set \(p=p_1\), \(M=\sum_{i=1}^L p_i\), and

\[
O_k=\sum_{i=1}^k(p_i-p),\qquad O=O_L=M-Lp.
\]

If the \(k\)-th prime produces a triangular sum, its triangular index is \(t+u\) for some \(u\ge0\), with

\[
r+ut+T(u)=kp+O_k.
\]

For \(t>0\), the full block mass gives \(u\le U=\lfloor M/t\rfloor\). Take a continued-fraction convergent \(A/Q\) to \(p/t\) and set \(D=Qp-At\). Multiplication and subtraction give

\[
Qr=zt+kD+QO_k-QT(u),\qquad z=Ak-Qu.
\]

Every such \(z\) has limits

\[
\left\lceil\frac{Qr-\max(0,LD)-QO}{t}\right\rceil
\le z\le
\left\lfloor\frac{Qr-\min(0,LD)+QT(U)}{t}\right\rfloor .
\]

The convergent has \(\gcd(A,Q)=1\). The determinant of consecutive convergents provides the inverse of \(A\) modulo \(Q\). For each integer \(z\) in the interval, \(k\equiv zA^{-1}\pmod Q\). When \(Q>L\), at most one position \(1\le k\le L\) is possible for that \(z\). An exact prefix calculation checks each surviving position. The interval is valid for any coprime \(A,Q\), so the continued fraction only affects the sieve's efficiency. The C implementation uses the last convergent with denominator at most 262,144 and checks a block directly when the integer quotient interval or the denominator is unsuitable. The two implications are checked in Lean. [Rank filter and uniqueness lemmas](PrimeBlockFilter.lean) · [Native scans](scan.c)

## Exact replay paths

The second scan checks every prime prefix. At these heights the ceiling advances by five or six per prime. For a block with initial ceiling \(t_0\) put \(t_*=t_0+6L\). The sufficient estimates

\[
p_1>5t_*+10,\qquad p_L\le6t_0+21
\]

give \(4t+10<p_i-r\le6t+21\) at every step, since \(0\le r<t\) and the current \(t\) stays at most \(t_*\) by induction. The direct path compares \(p_i-r\) to \(5t+15\) to choose the exact triangular increment. Outside this regime the code uses the exact increasing quadratic. The continued-fraction path updates its blocks at their end by a single quadratic inversion, and otherwise uses a rank test followed by exact inversions only at candidates.

Both scans use libprimesieve and independently track their triangular ceilings and slacks. They agree on the twenty segments' endpoints, prime counts, sums, and triangular hits. The rank filter passes 22,886 positions to the exact candidate test and covers 964,830,058 additional positions in fallback blocks. The interval and rank criterion thus eliminates 29,146,162,178 positions (96.8%) without an individual triangular test. The driver computes interior starting masses by Deléglise–Rivat and ranks by Gourdon, then matches them to the preceding scans' terminal records. It independently checks the final sum by Deléglise–Rivat and Lagarias–Miller–Odlyzko and the final count by Gourdon and Deléglise–Rivat. [Replay driver](verify.py) · [Segment records](upper-frontier.json)

For the small control, an independent Eratosthenes sieve and integer-square tests recover all five genuine upper crossings through \(p=1{,}300{,}000\), using 100,021 primes. A second control includes the tenth published crossing at \(p=8{,}895{,}645{,}933{,}511\). Both paths reproduce that hit from exact endpoint anchors, in a 55-million-position window containing 1,843,675 primes. The rank filter sends only 33 candidates to exact individual checks, with another 134,711 prefixes covered by the direct fallback. [Control data](controls.json)

If a new scan returns genuine upper hits, the comparison script checks both prime sums at every hit and its predecessor in the prime-prefix sequence. It brackets the same target among the lower sums using both exact prime-sum algorithms and reports whether the upper hit equals the canonical lower sum. If the scan contains no upper hits, an exact lower rank anchor may still sharpen the all-height necessary rank ratio for any second triple. [Lower comparison and record checks](compare.py)

## Reproduction

For Windows use a 64-bit Python, libprimesieve 12.18, primesum 1.8, primecount 9.1, and the Clang distribution shipped with Lean. Run from this directory and set the executable paths and the two root directories to your installations. The driver reads the preceding frontier certificate from the sibling directory.

```powershell
& "$LeanRoot/bin/clang.exe" -O3 -march=native -Wall -Wextra -Werror -ffreestanding `
    -shared -nostdlib '-Wl,--entry,scan_entry' -isystem "$LeanRoot/include/clang" `
    "-I$PrimeRoot/include" scan.c "$PrimeRoot/lib/libprimesieve.dll.a" -o scan.dll

python -B verify.py --library scan.dll --dll-dir "$PrimeRoot/bin" `
    --primesum $PrimeSum --primecount $PrimeCount --controls
python -B verify.py --library scan.dll --dll-dir "$PrimeRoot/bin" `
    --primesum $PrimeSum --primecount $PrimeCount --end 265393791432226 `
    --step 50000000000 --workers 6 --output upper-frontier.replayed.json
python -B compare.py --certificate upper-frontier.replayed.json `
    --primesum $PrimeSum --primecount $PrimeCount --rank-cutoff 47175000000000
```

On Linux, compile with `cc -O3 -march=native -Wall -Wextra -Werror -fPIC -shared scan.c -lprimesieve -o scan.so` and pass `--library scan.so`. Compile the Lean lemmas with Lean 4.33.1 and Mathlib on `LEAN_PATH`. The lemmas certify the algebraic filter. The C runs and external evaluations certify the finite computation.
