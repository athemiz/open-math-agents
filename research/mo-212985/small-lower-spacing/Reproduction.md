# At most one lower coincidence in every prime-prefix jump

Let $T(t)=t(t+1)/2$, $P(n)$ be the sum of the primes through $n$, and $C(B)=T(B)-P(B)$. For every prime $p$, the half-open jump $(P(p)-p,P(p)]$ contains at most one value of the form $T(t)=C(B)$. Lean proves this for the original integer sets. A separate executable check enumerates all lower coincidences below cutoff 400 million. [Formal theorem](AllPrimeJumps.lean) · [Axiom audit](AuditAllPrimeJumps.log)

## Native verification below 400 million

The [Go verifier](check.go) creates an Eratosthenes sieve from scratch through $1{,}400{,}000{,}000$. It marks a single bit per odd integer, starting at $p^2$ for every odd sieving prime $p$. It handles 2 separately and treats 1 as nonprime. The table uses $87{,}500{,}008$ bytes.

The lower scan adds each nonprime $B$ and advances the triangular index until $T(t)\ge C(B)$. This enumerates every lower equality at nonprime cutoffs below $400{,}000{,}000$. A prime cutoff repeats the previous lower value. The next even cutoff, $400{,}000{,}000$, is used to compute the boundary sum. The upper scan enumerates every prime through $1{,}400{,}000{,}000$ from the same sieve and adds each to the running prime sum. At the first upper prefix reaching a lower equality, it records the distinct jump and checks that no second hit belongs to it. The two scans independently accumulate the prime mass and count through the lower boundary and require agreement. The upper scan assigns every computed hit.

There are **17 hits in 17 distinct jumps**. The last is $T(296{,}651{,}209)=C(304{,}770{,}375)=44{,}000{,}970{,}048{,}906{,}445$. Its jump ends at

$$
P(1{,}343{,}338{,}849)=44{,}000{,}971{,}328{,}559{,}706
< C(400{,}000{,}000)=75{,}853{,}562{,}696{,}831{,}853.
$$

The gap in this inequality is $31{,}852{,}591{,}368{,}272{,}147$. The optional archive comparison is run only after the native calculation. All 17 cutoffs, triangular indices, values, terminal primes and both side distances agree. [Exact results](results.json) · [Earlier lower-pair inventory](../cobertura_36t.json)

Run from the directory containing `cobertura_36t.json` and `small-lower-spacing`.

```powershell
$env:GOMAXPROCS = '1'
go run -p 1 small-lower-spacing/check.go -archive cobertura_36t.json -out small-lower-spacing/results.json
```

The program uses only the Go standard library and also sets one worker internally. Omitting `-archive` omits the final comparison. All arithmetic is integral and the triangular sum of the upper sieve limit bounds every running sum. The recorded run took about 73 seconds including compilation and used Go 1.26.2 on Windows.

## Independent check at the boundary of the native search

Any jump containing a lower equality below 400 million has top at most the last top computed above. By monotonicity of $C$, every lower equality at a cutoff of at least 400 million has value at least $C(400{,}000{,}000)$. This excludes a pair across the boundary. When the smaller value has lower cutoff at least 400 million, `no_larger_lower_pair_in_jump` gives the exclusion in Lean, including when the two lower prime masses differ. The initial prime jump starts at 0 and excludes that endpoint, so the positive lower cutoffs cover every potential hit. [Lean theorem](../lower-pair-spacing/GenuineJumpSpacing.lean) · [Axiom log](../lower-pair-spacing/AuditLowerPairSpacing.log)

## Estimates for the middle range

For the middle range, the Lean proof uses the existing `necessary_gap` theorem. At a lower hit $T(t)=C(B)$, suppose there is a larger hit in the same jump. The theorem gives a nonnegative integer $d$ such that

$$
d(B+1)\le T(t')-T(t)<p,
\qquad 2(t+1)\le2d(B-t)+d(d-1).
$$

The wheel of modulus 2310 bounds $P(B)$ by $0.108B^2$ for $B\ge1000$ and by $0.1045B^2$ for $B\ge10^6$. These give $t>0.88B$ and $t>0.889B$, respectively, by the identity $T(t)+P(B)=T(B)$. The second bound follows from the more precise wheel remainder $77P(B)\le2156+8B^2+231B$. [Existing wheel](../CotaFinaDaRoda.lean) · [Discrete gap inequality](../lower-pair-spacing/GenuinePairSpacing.lean)

For the upper crossing, $P(KB)>T(B)$ implies $p\le KB$ by monotonicity. To obtain that lower prime mass, telescope $\theta(n)^2$. At a prime $r$ its increment is $2\theta(r)\log r-(\log r)^2\le2\log(4)r\log r$. Thus

$$
\theta(n)^2\le2\log(4)\log(n)P(n).
$$

Using $\theta(n)\ge n\log2-\log(n+1)-2\sqrt n\log n$, the following bounds suffice. Here the lower bound for $\theta(n)/n$ is checked at the left end and persists because the two error ratios decrease. Each row gives $P(KB)>0.501B^2>T(B)$ using $2\log4<2.78$.

| Lower range for $B$ | $K$ | Lower bound for $\theta(KB)/(KB)$ | Upper bound for $\log(KB)$ |
|:---|---:|---:|---:|
| $1{,}000$ to $5{,}000$ | 8 | $0.49$ | $10.6$ |
| $5{,}000$ to $100{,}000$ | 8 | $0.585$ | $13.6$ |
| $100{,}000$ to $1{,}000{,}000$ | 8 | $0.66$ | $16$ |
| $1{,}000{,}000$ to $400{,}000{,}000$ | 9 | $0.68$ | $22.1$ |

For $K=8$, the gap inequality would give $d\le7$ and $2(t+1)\le1.68B+42<1.76B<2(t+1)$. For $K=9$ use $d\le8$ and $1.776B+56<1.778B$. The smaller cutoff $B$ controls all these estimates. The larger cutoff may cross a range boundary. [Bound from the weighted prime sum](ThetaMass.lean) · [Four numerical ranges](FiniteChebyshev.lean) · [Lower index inequalities](WheelLowerIndex.lean) · [Separation theorem](MiddleLowerSpacing.lean)

## Small cutoffs and kernel reproduction

For $0\le B<1000$, a finite Lean calculation classifies the possible triangular values as $0,1,28,435,10296,415416$. The half-open first prime jump starts above zero. The five positive values are in distinct jumps. The largest of their jump tops is $P(2467)=415862<C(1000)=424373$, so a candidate at a later cutoff cannot share one of those jumps. The primality calculation uses trial divisors through the square root, justified by a Lean theorem. [Finite proof](TinyLowerSpacing.lean) · [Axiom report](TinyLowerSpacing.log)

The final theorem uses integer endpoints, including negative endpoints, exactly as in the official statement. A positive sum has nonnegative witnesses. The preceding prime sum is nonnegative for every prime, so the result for natural witnesses applies to every member of the original sets in the jump. The independent import specializes the final theorem to two arbitrary integers. With Lean 4.33.1, Mathlib and the earlier research objects available, run the following from the project root. [Large-cutoff prerequisites](../SpacingAtLowerCoincidences.md) · [Independent import](AuditAllPrimeJumps.lean)

```powershell
& ./work/small-lower-spacing/build.ps1
```
