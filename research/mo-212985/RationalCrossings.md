# Rational crossings of the two inverse triangular indices

Let \(T(x)=x(x+1)/2\), let \(P(n)\) be the sum of primes through \(n\), and write \(C(n)=T(n)-P(n)\). For a real target \(Y\ge2\), let \(B\) be the first integer with \(C(B)\ge Y\). Put \(U=P(B)\), \(k=\pi(B)\), and define

\[
 a=T^{-1}(Y),\qquad b=T^{-1}(Y+U),\qquad \Phi(Y)=k-(b-a)
\]

using the nonnegative inverse. At an integer \(Y\ge2\), the gap \(b-a\) is rational exactly when \(Y\) is both triangular and a nonprime prefix sum. In this case the gap is an integer. Thus at a prime endpoint \(p\), the unrestricted conjecture is equivalent to irrationality of this gap whenever \(P(p)\ne28\). Lean checks the equivalence using the definitions of the merged statement. [Lean theorem](FaseDosDoisRadicais.lean)

For sufficiently large \(p\), the jump between two consecutive prime sums contains at most one integer level of \(\Phi\). Its exact denominator also determines whether a power of \(p\) can detect coincidence with the right endpoint. [Integer levels at prime endpoints](IntegerLevelsAtPrimeEndpoints.md)

Indeed if \(r=b-a\) is rational, then \(r>0\) and \(2U=r(2a+r+1)\), so \(a\) is rational. The rational number \(2a+1\) squares to the integer \(8Y+1\), hence is an odd integer. Likewise \(2b+1\) is an odd integer. Because \(B\) is nonprime, \(T(B-1)<Y+U\le T(B)\), whence \(b=B\). Conversely a common triangular and nonprime sum gives integral indices.

## Locating the crossings

The function \(\Phi\) is continuous and strictly increasing for \(Y\ge2\). Between changes in the prime sum its derivative is \(1/(a+1/2)-1/(b+1/2)>0\). At a prime skipped by the nonprime sequence the right-hand limits of \(b\) and \(k\) both increase by one, preserving \(\Phi\). At other boundaries both are continuous.

On an interval with \(U,k\) constant, write \(d\) for an integer level of \(\Phi\) and \(h=k-d\). Then \(h\) is positive and the crossing has exact coordinates

\[
 b_*=\frac{2U+h(h-1)}{2h},\qquad a_*=b_*-h,\qquad Y_*=T(a_*).
\]

If \(D\) is the reduced denominator of \(b_*\), the reduced denominator of \(Y_*\) is \(D^2\) for odd \(D\), and \(2D^2\) for even \(D\). To see this, write \(a_*=c/D\) in lowest terms. The numerator \(c(c+D)\) of \(T(c/D)\) over \(2D^2\) is coprime to \(D\). It is even precisely when \(D\) is odd. This allows all possible integer target values in a range to be excluded by computing crossing denominators.

For consecutive primes \(r,s\), take \(r<b_*\le s-1\) because the preceding gap already includes the height \(C(r)=C(r-1)\). The first and last gaps can be cut at even integer endpoints. Crossing centers are therefore found with integer comparisons on \(2U+h(h-1)\). As the lower endpoint advances within one prime gap, the next \(h\) decreases. At each lower prime, \(k\) and the \(h\) for the next level both increase by one.

## One billion further lower endpoints

Consider \(C(36\,000\,000\,000\,000)<Y\le C(36\,001\,000\,000\,000)\). The first integer level of \(\Phi\) is 601,831,772,078. The interval contains **16,157,498** consecutive integer levels. The smallest reduced denominator \(D\) is **222,431**, occurring once. At that level \(d=601\,836\,835\,626\),

\[
 b_*=\frac{8007585706819818907}{222431},\qquad
 h=591059223370,\qquad
 Y_*=\frac{31016600147582824526561954920462611658}{49475549761}.
\]

Every crossing height therefore has reduced denominator at least 49,475,549,761. No integer \(Y\) in the interval belongs to both lower sequences. The prime count rose by 32,034,313 there. Combining this extension with the earlier continuous computation proves by finite search that **28 is the only common value through 626,931,566,870,213,579,392,902,484 inclusive**. The formal Lean proof of bounded uniqueness reaches 103,572,246,995,362. [Earlier continuous coverage](ContinuousCoverage.md) · [Formal bounded uniqueness](HundredTrillion.md)

The Python program scans the integer levels using libprimesieve's C API. Supply a local shared library for that API. The existing JSON file provides the exact starting prime sum and count.

~~~sh
python ciclos_racionais_da_fronteira.py --anchor cobertura_36t.json --end 36001000000000 --library /path/to/libprimesieve.so --output reproduced.json
~~~

A separate Go implementation for Windows amd64 determines the first and last level of every prime gap by square-root estimates followed by exact integer comparisons. Passing the library path with \(\texttt{-dll}\) reproduces the count, minimum, frequency, and rational height shown above. Both enumerations use libprimesieve for the prime list. A third scan checks \(T(t)=C(B)\) directly. At both ends, Deléglise–Rivat and Lagarias–Miller–Odlyzko give the same prime sums, and Deléglise–Rivat and Gourdon give the same prime counts. [Exact crossing and boundary data](ciclos_e_fronteira_36001.json) · [Python enumeration](ciclos_racionais_da_fronteira.py) · [Go enumeration](auditar_niveis_lacunas.go)

## Extending the same search with prime sums

The first prime prefix above that lower-sequence cutoff ends at \(p_0=201\,648\,873\,037\,097\). Its predecessor sum is 626,931,566,870,117,875,357,616,295 and its own sum is 626,931,566,870,319,524,230,653,392. These straddle the cutoff. From \(p_0\) through \(p_0+10^{10}\), two programs tested each of the **303,607,101** prime sums for triangularity. Neither found a triangular sum. This extends continuous verification of 28 as the sole common value through **626,992,790,417,932,180,626,012,992**, the sum ending at prime 201,658,873,037,093.

One program generates primes with a segmented Eratosthenes sieve and checks the triangular index using an exact 128-bit comparison at each prime. The other uses libprimesieve and carries the difference between the prefix sum and its triangular ceiling to the next prime. The ceiling advanced by five on 92,691,055 occasions and by six on the other 210,916,046. At the end the ceiling index is 35,411,658,826,379, and its triangular number exceeds the last prime sum by 18,393,036,526,018. Deléglise–Rivat independently gave the two endpoint sums. Deléglise–Rivat and Gourdon confirmed the endpoint counts of 6,320,491,489,766 and 6,320,795,096,867. [Both scan records](ciclos_e_fronteira_36001.json) · [Segmented sieve](extensao.go) · [Triangular ceiling scan](auditar_prefixos_superiores_36001t.go)

~~~sh
go build -o prime-prefix-scan extensao.go
./prime-prefix-scan -start 201648873037096 -end 201658873037097 -primesum /path/to/primesum
~~~

For the other program, build the single Go file for Windows amd64 and run it with the matching libprimesieve DLL. Its defaults specify the quoted interval, initial sum and count. Pass the flag \(\texttt{-timeout 0}\) to run to completion, and \(\texttt{-dll}\) with the path to the DLL.
