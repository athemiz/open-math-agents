# Triangular nonprime sums inside actual prime gaps

Let `P(b)` be the sum of primes through `b`, `C(b)=T(b)-P(b)`, and `T(t)=t(t+1)/2`. A lower hit is a positive nonprime cutoff `B` for which `C(B)=T(t)` at an integer `t`. Restricting to nonprime cutoffs assigns each positive lower hit to one cutoff. Write `L=log X` in a dyadic band `X≤B<2X`.

## Several lower hits in one prime gap

For a genuine prime gap `(q,q')`, write `g=q'-q` and `N=2P(q)`. At every lower hit in the gap put `x=B+t+1`, `y=B-t`. Then `xy=N`, `x+y=2B+1`, and `x-y=2t+1`. In particular, each divisor `x` of `N` gives at most one hit.

For `m≥2` hits in this gap in increasing order, take `v=floor(m/2)`, `D=m(m-1)/2`, and `M=x_m-x_1`. The determinant of the matrix whose row `i` is

    y_i^v, …, y_i, 1, x_i, …, x_i^(m-v-1)

is an integer with absolute value

    N^(v(v+1)/2) (x_1···x_m)^(-v) ∏_{i<j}(x_j-x_i).

Indeed replace `y_i` by `N/x_i`, factor the column powers of `N`, and multiply row `i` by `x_i^v` to obtain the ordinary Vandermonde determinant. It is nonzero since the `x_i` increase. Consequently

    M^D ≥ (x_1···x_m)^v / N^(v(v+1)/2).                     (1)

If the gap meets `[X,2X)`, its endpoints are comparable to `X`, and its width is `O(X^(21/40))` by Baker, Harman and Pintz. Also `x_i ≍ X` and `N ≍ X²/L` by the prime number theorem and partial summation. The exact relations give

    2(B_m-B_1) = M(1 - N/(x_1 x_m)).

Since `N/(x_1 x_m)=O(1/L)`, (1) yields

    g ≫ X^α_m L^β_m,
    α_m = 2v(m-v-1)/(m(m-1)),    β_m = v(v+1)/(m(m-1)).     (2)

The implied constant in (2) can be chosen independently of `m`. The powers of the fixed constants from `x_i ≍ X` and `N ≍ X²/L` after the `D`-th root are bounded, and the comparison of `M` with `g` is uniform. For `m=4` this gives `g ≫ X^(1/3)L^(1/2)`. For `m=5` it gives `g ≫ X^(2/5)L^(3/10)`. The general close-divisor technique and the mixed-power determinant identity are established. Here the factors of the genuine prime mass give the logarithmic term automatically. [Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf) · [Cilleruelo and Jiménez-Urroz, *The hyperbola xy=N*](https://www.numdam.org/article/JTNB_2000__12_1_87_0.pdf) · [Ramana, Lemma 2.1, equation (1)](https://www.impan.pl/shop/en/publication/transaction/download/product/82397)

For `m=3`, the exact determinant is even because `x_i+y_i` is odd. Moreover `∏_{i<j}(x_j-x_i)≤M³/4`. Since `x_i∼2B_1`, `N∼B_1²/log B_1`, and `M∼2(B_3-B_1)`, those two refinements yield `B_3−B_1≥(2−o(1))(B_1 log B_1)^(1/3)`, consistent with the previous three-point result. [Earlier lower-index result](../PrimeCountsBetweenUnrestrictedHits.md)

## Unconditional count of lower cutoffs in crowded gaps

By Stadlmann's mean square gap theorem, the number of genuine prime gaps meeting `[X,2X)` with width at least `G` is `O_ε(X^(1.23+ε)/G²)`. At each such gap `τ(2P(q))=O_ε(X^ε)` bounds the number of lower hits. Thus for every fixed `m≥3` the number of lower hits in the octave whose prime gap contains at least `m` lower hits is

    O_(m,ε)(X^(1.23-2α_m+ε)).

This is `O_ε(X^(169/300+ε))` for three or more and `O_ε(X^(.43+ε))` for five or more. For `m≥11`, `α_m≥5/11>.45`; by (2) these gaps have width exceeding `X^.45` for sufficiently large `X`. Järviniemi's first moment for gaps at least `X^.45`, divided by `X^α_m`, improves the count for this range to `O_(m,ε)(X^(.63-α_m+ε))`. At `m=11` the exponent is `193/1100=.1754545…`. Apply each prime-gap theorem on `[X/2,X]` and `[X,2X]` for the left endpoints. The contribution for cutoffs near an octave boundary is included. [Stadlmann, Theorem 1](https://arxiv.org/html/2212.10867) · [Järviniemi, Theorem 1.2](https://arxiv.org/html/2212.10965v2)

There is also a uniform version. If a gap contains at least the smallest odd integer `m≥3L/log L` lower hits, take that many rows in (1). For odd `m`, `α_m=1/2−1/(2m)` and `β_m=(m+1)/(4m)≥1/4`. The uniformity in (2) gives `g ≫ X^(1/2)L^(1/12)`, hence `g≥X^(1/2)` for sufficiently large `X`. Järviniemi's first moment in this range shows that at most `O_ε(X^(.07+ε))` lower hits in the octave lie in such gaps. The same bound applies to the number of such gaps. [Järviniemi, Theorem 1.1](https://arxiv.org/html/2212.10965v2)

## Consecutive hits that cross few primes

Consider consecutive lower hits at `B<B'` in the octave, and let `H=B'-B` and `Q=π(B')-π(B)`. Between the endpoints are `Q+1` pieces of genuine prime gaps. One of their full prime gaps has width at least `H/(Q+1)`. For a fixed actual prime gap, at most one more consecutive-hit interval than the number of lower hits inside it can meet its interior in positive length. This follows from the disjoint interiors and the ordering of the hits. Thus the same argument with Stadlmann gives the following bound for any fixed `0≤ρ<η≤1`, when `H≥X^η` and `Q≤X^ρ`:

    O_ε(X^(1.23-2(η-ρ)+ε)) consecutive-hit starts.

For `η=.321` and `ρ=.038` the exponent is `.664`. The pre-existing small-pair argument gives `O(X^.6662)` starts with `H<X^.321`, so together these results bound **all consecutive-hit starts crossing at most `X^.038` primes** by `O(X^.6662)`. Both arguments also apply when the ordered list contains only three-way hits. The small-pair argument uses only the exact lower two-sequence identity at the endpoints of each pair and the separation of starts in a dyadic group. A single isolated solution need not belong to any of the classes bounded here. The best unrestricted bounds in the earlier work still apply. [Small-pair bound, equation (4)](../TwoSequenceLogarithmicSaving.md) · [Unrestricted three-way count](../ThreeWayCurvatureBound.md)

## Exact spacing when just one prime is crossed

Suppose `B≥4` and `(B,B']` contains exactly one prime `q`. Put `a=t'-t`, `h=B-t`, and `H=B'-B`. Since `B,B'` are nonprime, `H≥2` and `B<q<B+H`. Also `h≥2`: otherwise `T(B)-T(t)=P(B)` would equal `B` or zero. Directly `P(4)=5`, and `P(B)>B` for `B≥5` follows from `P(5)=2·5` and Bertrand's postulate. Indeed `P(r)≥2r` propagates from each prime `r≥5` to the following prime `r_+<2r`, and `P(B)=P(r)≥2r>B` when `r` is the last prime through `B`.

If `a≤H−1`, then

    q = Hh + T(t+H)-T(t+a) ≥ B+H+(H−1)h,

which contradicts `q<B+H`. If `a=H`, it would give the composite `q=Hh`. Therefore `k=a−H≥1` and

    H(h-k) = q + kt + T(k).                                 (3)

In particular `1≤k<h` and

    H ≥ ceil((q+t+1)/(h−1)) ≥ ceil((B+t+2)/(h−1)).

The cutoff bound is exact and effective at a known lower hit. Since `h∼B/(2 log B)` and `t∼B`, it gives `H≥(4−o(1))log B` for these pairs. When no prime is crossed, `a≥H+1` follows from `T(B+H)-T(B)>T(t+H)-T(t)` and the same proof gives the weaker bound `H≥ceil((t+1)/(h−1))`. In both cases `B'-t'≤B-t−1`.

For any fixed `ε>0`, in the large-cutoff regime `H≤(6−ε)log B`, equation (3) forces `k=1`: if `k≥2`, then `H(h−1)≥q+2t+3` requires `H≥(6−o(1))log B`. At a known hit in this range the only possible one-prime continuation is therefore `H=(q+t+1)/(h−1)`. This is an integer test before evaluating any further prime sum. To accept the continuation, also require `B+H` to lie strictly between `q` and the following prime. Under these checks, (3) proves that `t'=t+H+1` is its triangular index.

The exact integer equality `2q=H(2B+H+1)-a(2t+a+1)` gives `gcd(H,a)|2q`. The next prime after `q` is below `2q`, so `H<2q`. If `q|H` then `H=q`, but `q<a<B'<2q` rules out `q|a`. Therefore `gcd(H,a)|2`. If both increments are even, their halves have opposite parity by the same equality modulo four. This uses primality of the sole crossed summand directly, beyond its size or the density of primes.

The exact inequality `q+t+1≤H(h−1)` and the strict rank inequality `a>H` are checked in Lean 4.33.1 from the genuine prefix definitions. The proof obtains `P(B)>B` by strong induction using Bertrand's postulate at `floor(B/2)`. The theorem's axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The gcd argument and asymptotic estimates are in the written proof. [Lean theorem](OneCrossedPrime.lean)

## Independent finite checks

Run `python -B work/spacing-new-nov29/check_prime_gap_spacing.py`. The script uses two different exact ways of obtaining the determinant, direct sieve checks of actual prime gaps and lower hits, and separate synthetic algebraic controls. The synthetic controls change the prefix mass to exercise multiplicities that need not occur for the genuine prime sum. They do not supply a second three-way hit.

The Lean module imports the previously verified prefix definitions. With Mathlib 4.33.1, compile the official statement as `OMAStatements.S_mo_212985`, then compile `BaseDaProva.lean` on the same Lean path. In the Windows research workspace the resulting objects can be used with the command below. [Prefix definitions](../BaseDaProva.lean) · [Official statement](https://github.com/lefttosolve2/open-math-agents/blob/a50976d6a29fd163f01b61fcbaf39273de449936/statements/mo-212985.lean)

```powershell
$work = (Resolve-Path work).Path
$math = Join-Path $work 'mathlib'
$paths = @((Join-Path $math '.lake/build/lib/lean'))
$paths += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
$paths += $work
$env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
& (Join-Path $work 'lean-4.33.1-windows/bin/lean.exe') -j 1 work/spacing-new-nov29/OneCrossedPrime.lean
```
