# Prime-power differences of triangular prime prefixes

Let \(P(p)=\sum_{r\le p,\ r\text{ prime}}r\) and \(T(a)=a(a+1)/2\). For prime endpoints \(p_1<p_2\) with \(P(p_1)=T(a)\) and \(P(p_2)=T(b)\), set

\[
d=b-a,\qquad A=2a+1,\qquad S=P(p_2)-P(p_1)=\frac{d(A+d)}2.
\]

The sum defining \(S\) includes \(p_2\), so \(S\ge p_2\). If \(1\le d\le2\), then \(S\le2b-1\). For \(p_2\ge1000\), the wheel bound \(250P(p_2)\le27p_2^2\) implies \(2b+1<p_2\), since \((2b+1)^2=8P(p_2)+1\le (216/250)p_2^2+1<p_2^2\). The only triangular prime prefixes with terminal prime below 1000 are \(P(5)=T(4)=10\) and \(P(11)=T(7)=28\), whose index gap is 3. Thus \(d\ge3\) for every pair. The Lean proof obtains the same comparison using the existing `prime_triangular_root` theorem and handles its special cases by inspecting the primes below 11. [Wheel certificate](CotaFinaDaRoda.lean) and [core proof](VerifiedRange.lean)

## Exact classification for a fixed initial index

The next statements assume any integer \(a\ge0\) and \(d\ge3\). The normalized factors of \(S\) are \(d,(A+d)/2\) when \(d\) is odd and \(d/2,A+d\) when \(d\) is even. Both factors exceed 1, and at least one is odd. Consequently \(S\) is composite and cannot be a power of 2.

Suppose \(S=\ell^e\) with \(\ell\) prime. The normalized factors are positive powers of the same odd prime. Their smaller factor divides both and hence divides \(A\).

If \(d\) is odd and \(d>(A+d)/2\), then \(d>A\) and \((A+d)/2>A\), contradicting the divisibility. Hence the smaller factor is \(d=\ell^u\), the other is \(\ell^{u+k}\) with \(k\ge0\), and \(A=\ell^u(2\ell^k-1)\). If \(d\) is even, the smaller factor is \(d/2=\ell^u\), the other is \(\ell^{u+k}\) with \(k\ge1\), and \(A=\ell^u(\ell^k-2)\). In both cases the expression multiplying \(\ell^u\) is coprime to \(\ell\), so \(u=v_\ell(A)\ge1\). Each construction conversely gives \(S=\ell^{2u+k}\) by direct multiplication.

Thus for each odd prime \(\ell\mid A\), put \(u=v_\ell(A)\) and \(C=A/\ell^u\). The candidates are exactly

| condition | displacement \(d\) | difference \(S\) |
|---|---:|---:|
| \((C+1)/2=\ell^k\) for \(k\ge0\) | \(\ell^u\) | \(\ell^{2u+k}\) |
| \(C+2=\ell^k\) for \(k\ge1\) | \(2\ell^u\) | \(\ell^{2u+k}\) |

If both rows occur for one \(\ell\), the two exponents satisfy \(\ell^j-2\ell^k=1\). Reduction modulo \(\ell\) forces \(k=0\), and then \(\ell^j=3\). Thus both rows occur precisely when \(A=3^u\) with \(u\ge1\), in which case they give the only two displacements. Otherwise there are at most \(\omega(A)\) displacements. Each displacement satisfies \(d\le2\ell^{v_\ell(A)}\le2A\), so \(b\le5a+2\). Equality occurs exactly in the even row when \(A=3^u\). For the purely triangular differences with \(d=1,2\), the respective values are \(a+1\) and \(2a+3\), whose prime-power status can be checked directly.

The same factorization gives a cofactor variant. If \(S=m\ell^e\) for \(m\ge1\), choose a normalized factor \(x\) with the smaller \(\ell\)-valuation. Its \(\ell\)-part divides \(\ell^{v_\ell(A)}\), and its part coprime to \(\ell\) divides \(m\). Hence \(x\mid m\ell^{v_\ell(A)}\) and in particular \(x\mid mA\). Therefore \(d\le2m\ell^{v_\ell(A)}\). For a fixed cofactor \(m\), every compatible displacement comes from a divisor \(x\) of \(mA\) through one of \(x,2x,2x-A,x-A\), followed by the parity and positivity conditions and an exact factor check. For the special anchor 28 the local research report previously treated the stronger question of the minimum cofactor. The classification here applies to arbitrary initial indices.

## Consequences for the actual prefixes 10 and 28

Taking \(a=4\) gives \(A=9\) and candidate upper values 91 and 253. Taking \(a=7\) gives \(A=15\) and candidate upper values 55 and 153. All four fall strictly between adjacent prime prefixes.

| Initial value | Candidate \(T(b)\) | Lower prime prefix | Upper prime prefix |
|---:|---:|---:|---:|
| 10 | 91 | \(P(19)=77\) | \(P(23)=100\) |
| 10 | 253 | \(P(41)=238\) | \(P(43)=281\) |
| 28 | 55 | \(P(13)=41\) | \(P(17)=58\) |
| 28 | 153 | \(P(29)=129\) | \(P(31)=160\) |

Thus every triangular prime prefix \(Y>10\) has at least two distinct prime divisors in \(Y-10\), including \(28-10=18\). Every triangular prime prefix \(Y>28\) has at least two distinct prime divisors in \(Y-28\). In particular both statements apply to a second triple overlap. For arbitrary later triangular prime prefixes and a fixed earlier prefix, the classification reduces the prime-power case to finitely many explicit values. It allows differences with multiple distinct prime divisors.

The Lean module checks the necessary forms, the bound, the separation of actual triangular prime prefixes, and the two conclusions on distinct prime divisors against the official sums. The converse and equality analysis above are elementary. [Lean source](difference243_TriangularPrimeDifferences.lean) and [build log](difference243_lean_build.txt)

An independent verifier applies the arithmetic classification to the ten recorded upper anchors. It checks their primality and confirms their prefix sums by both Deleglise–Rivat and Lagarias–Miller–Odlyzko. The six candidates with \(d\ge3\) all have strict brackets, independently confirmed by the two algorithms. Beyond the four small rows above they are \(1,200,475\) at the unit cut \(4356,4357\) and \(370,637,836,864,177,285,585\) at the unit cut \(136483010610,136483010611\). The verifier also recomputes the small sums by trial division. [Verifier](difference243_check.py) and [data](difference243_controls.json)

```text
python work/difference243_check.py --primesum path/to/primesum --out work/difference243_controls.json
```
