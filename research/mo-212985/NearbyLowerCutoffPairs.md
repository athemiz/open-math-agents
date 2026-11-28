# Nearby square classes at the nonprime cutoffs

Let \(P(v)\) be the sum of the primes through \(v\), and put \(C(v)=v(v+1)/2-P(v)\). For each prime \(p_i\), let \(B_i\) be the least integer with \(C(B_i)\ge P(p_i)\), and set \(E_i=8(P(p_i)+P(B_i))+1\). Among the **910,815,110** primes in the closed interval \([201648873037097,201678873037097]\), no two \(E_i,E_j\) have the same squarefree part when \(1\le j-i\le100\). This checks **91,081,505,950** pairs. [Primary record](repeticoes_da_fronteira_E.json) · [Repartitioned record](repeticoes_da_fronteira_E_reparticao.json)

## Inverting the nonprime sum

The upper stream starts with \(P(201648873037096)=626931566870117875357616295\). The lower stream starts at \(b_0=36001000000000\), where \(P(b_0)=21104433629804421107097516\), \(\pi(b_0)=1192918054745\) and \(C(b_0)=626931566870213579392902484\). This value lies below the first upper target, so its least cutoff is above \(b_0\). The first and last upper primes in the interval are \(201648873037097\) and \(201678873037087\). [Starting anchors](ciclos_e_fronteira_36001.json) · [Scanner](repeticoes_da_fronteira_E.go)

After an upper prime is added, the algorithm consumes the previous excess \(C(B)-P(p_i)\). If more is needed, it advances the lower index one integer at a time. Every nonprime pays its value toward the outstanding target. Every prime instead updates \(P(B)\) and \(\pi(B)\) from the lower prime stream. The first nonprime that pays the rest is the new \(B_i\). Thus \(0\le C(B_i)-P(p_i)<B_i\), or equivalently \(C(B_i-1)<P(p_i)\le C(B_i)\). Each proof block checks the identity \(T(B_i)=P(p_i)+P(B_i)+(C(B_i)-P(p_i))\) at its end with exact 128-bit arithmetic.

## Bounding the square displacement

Consider a pair at upper index distance \(k=j-i\), and put \(r=\pi(B_j)-\pi(B_i)\). The displacement \(S=P(p_j)+P(B_j)-P(p_i)-P(B_i)\) is the sum of the \(k\) upper primes and the \(r\) lower primes actually crossed. With \(p_{\min},p_{\max},B_{\min},B_{\max}\) the appropriate endpoint extrema among the records considered in a block,

\[
kp_{\min}+rB_{\min}\le S\le kp_{\max}+rB_{\max}.
\]

If the squarefree parts agree, write \(E_i=da^2\), \(E_j=d(a+2h)^2\) with \(a,h>0\). Both roots are odd and \(d\equiv1\pmod8\). The identity \(E_j-E_i=8S\) gives \(2S=dh(a+h)\). For \(N=dh^2\) the quotient \(4S^2/N=d(a+h)^2\) lies between \(E_i\) and \(E_j\), so necessarily

\[
\left\lceil \frac{4(kp_{\min}+rB_{\min})^2}{E_{\max}}\right\rceil
\le N\le
\left\lfloor \frac{4(kp_{\max}+rB_{\max})^2}{E_{\min}}\right\rfloor .
\]

For each integer in this interval the scanner factors out its square part, keeps \(d\equiv1\pmod8\), and tests the actual pairs with that \(k,r\). A pair passes if \(dh\mid 2S\), \(a=2S/(dh)-h>0\), and \(da^2=E_i\). The program also checks \(d(a+2h)^2=E_j\) on any hit. Integer comparisons correct the initial quotient estimates. The search for \(r\) runs up to the largest increase of the lower prime counter in any window of 100 steps within the available records, or in the full window when it is shorter. Every shorter window is contained in one of these maximal-length windows.

## The two partitions

Each block carries the preceding 100 records. A pair is assigned to the block containing its right endpoint, including at upper sieve batch boundaries. After each batch the program checks the count \(\sum_{k=1}^{\min(100,n-1)}(n-k)\), where \(n\) is the number of upper primes processed. Both runs use libprimesieve 12.18 with one worker.

| Run | Upper sieve width | Proof block width | Lower sieve width | Pairs across proof blocks | Final exact square tests |
|---|---:|---:|---:|---:|---:|
| Primary | 100,000,000 | 4,000,000 | 100,000,000 | 37,869,950 | 2,640 |
| Repartitioned | 137,000,003 | 1,000,003 | 53,000,011 | 151,494,950 | 606 |

Both runs added 168,845,781 lower primes, observed a maximum of 44 lower primes in a pair window, and finished with \(P(201678873037097)=627115245372838337261172863\). The last lower cutoff is \(36006270511247\) with \(P(B)=21110512691717467785294241\) and \(\pi(B)=1193086900526\). [Primary record](repeticoes_da_fronteira_E.json) · [Repartitioned record](repeticoes_da_fronteira_E_reparticao.json)

## Direct controls

The reference script sieves small inputs independently, forms \(C\) explicitly, finds each \(B_i\) by bisection, factors each \(E_i\), and compares all eligible pairs. The four controls encompass 30, 406, 438 and 9,550 pairs. They recover the following three collisions, each crossing a proof-block boundary. [Reference script](repeticoes_da_fronteira_E_teste.ps1) · [Control results](repeticoes_da_fronteira_E_teste.json)

| Upper primes | Lower cutoffs | \(k\) | \(r\) | Common class |
|---|---|---:|---:|---:|
| 3, 11 | 4, 9 | 3 | 2 | 1 |
| 101, 251 | 56, 124 | 28 | 14 | 73 |
| 967, 983 | 414, 423 | 3 | 2 | 1 |

In the class 73 example the discriminants are \(12337=73\cdot13^2\) and \(61393=73\cdot29^2\). In the first control the pair also crosses an upper sieve batch boundary and passes the lower primes 5 and 7.

## Reproduction and boundary checks

From the directory containing the linked files, set `$dll` to the full path of `libprimesieve.dll`. Its dependencies must be in the DLL directory or on `PATH`.

```powershell
$env:PATH = "$(Split-Path -Parent $dll);$env:PATH"
go build -o repeticoes_da_fronteira_E.exe repeticoes_da_fronteira_E.go
& .\repeticoes_da_fronteira_E_teste.ps1 -Dll $dll
& .\repeticoes_da_fronteira_E.exe -dll $dll -output repeticoes_da_fronteira_E.json
& .\repeticoes_da_fronteira_E.exe -dll $dll -batch 137000003 -block 1000003 -lower-batch 53000011 -output repeticoes_da_fronteira_E_reparticao.json
```

At the two lower cutoffs the target lies strictly between the adjacent nonprime sums. Deléglise–Rivat and Lagarias–Miller–Odlyzko agree on \(P(B)\), and Deléglise–Rivat and Gourdon agree on \(\pi(B)\). A separate Deléglise–Rivat calculation gives \(P(B-1)=P(B)\) at each cutoff. The columns give \(P(p)-C(B-1)\) and \(C(B)-P(p)\). [Exact boundary checks](repeticoes_da_fronteira_E_ancoras.json)

| \(B\) | Below the target | Above the target |
|---:|---:|---:|
| 36001000000003 | 33942837750905 | 2058162249098 |
| 36006270511247 | 26158804975223 | 9847465536024 |

With primesum 1.8 and primecount 9.1 on `PATH`, these commands reproduce the checks at each lower cutoff and its predecessor. Compute \(C(v)=v(v+1)/2-P(v)\) from the printed sums.

```powershell
foreach ($b in 36001000000003, 36006270511247) {
    primesum $b -d -t1
    primesum $b -l -t1
    primesum ($b-1) -d -t1
    primecount $b -d -t1
    primecount $b -g -t1
}
```

The corresponding upper boundary counts are `6320491489766` and `6321402304876`. Their difference gives the interval count. To reproduce those counts and the bounding upper sums, run

```powershell
foreach ($p in 201648873037096, 201678873037097) {
    primesum $p -d -t1
    primecount $p -g -t1
}
```
