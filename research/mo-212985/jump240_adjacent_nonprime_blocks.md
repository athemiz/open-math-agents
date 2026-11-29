# Adjacent upper prime jumps and actual nonprime blocks

Write $T(n)=n(n+1)/2$, $P(n)=\sum_{p\le n}p$ and $C(n)=T(n)-P(n)$. Let $p$ be prime, let $q$ be the next prime, and let $B$ be nonprime with $P(p)=C(B)$. The results below also apply when this central overlap is triangular. The neighboring upper values are $P(p)-p$ and $P(p)+q$.

## Defects of the actual blocks and a finite lattice test

If the previous upper prefix equals $C(A)$ at a nonprime cutoff $A<B$, then $p$ is the sum of the nonprimes in $(A,B]$. Denote their number by $k_-$ and the number of omitted primes by $r_-$. Let $E_-$ count pairs $(n,\ell)$ from that interval with $n$ nonprime, $\ell$ prime and $n<\ell$. Then
\[
p=k_-B-\binom{k_-}{2}-E_-,\qquad 0\le E_-\le (k_--1)r_-.
\]
In decreasing order the $i$th included term would be $B-(i-1)$ with no omissions. Its distance below that value is the number of intervening primes to its right. Summing proves the identity, and no omission counts the final nonprime $B$.

If the following upper prefix equals $C(D)$ at a nonprime cutoff $D>B$, define $k_+,r_+$ likewise for $(B,D]$, and let $E_+$ count pairs with $n>\ell$. The increasing list without omissions begins at $B+1$, giving
\[
q=k_+B+\binom{k_++1}{2}+E_+,\qquad r_+\le E_+\le k_+r_+.
\]
Each omission has the final nonprime $D$ to its right. These formulas are reversible once the stated blocks have their true prime and nonprime labels.

For either jump, provided $k_\pm$ is smaller than the corresponding prime, doubling the identity gives $\gcd(k_\pm,2E_\pm)=\gcd(k_\pm,2)$. In particular, for $k_\pm\ge3$ the defect cannot be a multiple of $k_\pm$. A block whose included terms are consecutive or symmetric about an integer or half-integer has sum of the form $k_\pm M/2$ with $M$ integral, so cannot produce the prime jump in this range. The restriction to at least three terms matters. The genuine nonprimes 8 and 9, for example, sum to 17.

With the upper prime, the rank $k$ and the number of omissions $r\ge1$ fixed, the displayed identities put $E$ in one residue class modulo $k$ and an interval of length $(k-1)r$. This permits at most $r$ values of $E$, hence at most $r$ values of $B$. If $r=1$ and $k\ge3$, then $1\le E_\pm\le k-1$, and the potentially matching cut and omitted prime are forced:

| Side | Forced center | Forced omitted prime | Other lower cutoff |
| --- | --- | --- | --- |
| Previous | $B=\lceil(p+\binom{k}{2})/k\rceil$ | $B-k+E_-$ | $B-k-1$ |
| Following | $B=\lfloor(q-\binom{k+1}{2})/k\rfloor$ | $B+k+1-E_+$ | $B+k+1$ |

The residue can rule out the block before either cut is inspected. The remaining candidate still requires both cuts to be genuine nonprimes and the displayed omission to be the unique genuine prime in the interval. For several omissions the same integer defect is a sum of their ranks among genuine nonprime terms.

## Width parity and the two-sided gap

Suppose all omitted primes are odd. Set $h=k+r$ on either side. The total of every integer in the interval has parity $1+r$, as the actual prime jump is odd. If $h$ is even, that ordinary integer sum has parity $h/2$, so $k-r\equiv2\pmod4$. For odd $h$, its parity is $B-(h-1)/2$ on the previous side and $B+(h+1)/2$ on the following side. These parities differ if the widths agree. Thus simultaneous matches with equal rank and equal omission count force $h$ even and $k-r\equiv2\pmod4$.

For large $p$, any one matching side has width $h=O(\sqrt{\log p})$. On the previous side, a cutoff at most $B/2$ would include order $B$ even terms of size at least $B/2$, contributing more than $p$. With the cutoff above $B/2$, the even terms bound the width by $O(p/B)$. On the following side the argument uses the even terms above $B$ and $q\sim p$. The prime number theorem gives $B\sim p/\sqrt{\log p}$ from the central equality. Each matching rank is consequently asymptotic to $p/B$ because its block sum differs from $kB$ by $O(h^2)$.

If both sides match, put $g=q-p$. The prime number theorem with the error in Axler's equation (1.2) gives $g=O(p\exp(-c\sqrt{\log p}))$ for an absolute $c>0$. Indeed an interval of length $p\exp(-c\sqrt{\log p})$ has positive prime count once $c$ is sufficiently small relative to the exponent in that error estimate. Since $g=o(B)$ and each block has defect $O(\log p)$ from its own multiple of $B$, the ranks agree for large $p$. For their common value $k$ the exact identity and the short-interval upper sieve give
\[
g=k^2+E_-+E_+,\qquad 0<E_-+E_+\ll \frac{k^2}{\log k}.
\]
In fact both defects are at least one. The short-interval prime count is at most $2h/\log h$ and each omitted prime contributes at most $k$ to the defect. This traps $g$ in a relative $O(1/\log\log p)$ window above $k^2\sim\log p$. [Axler, (1.2)–(1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf) · [Montgomery–Vaughan, (1.12)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

If additionally $r_-=r_+=r$, put $h=k+r$. Subtract the lower ordinary integer sums on the two sides before removing their actual prime terms. This gives
\[
g+\sum_{B<\ell\le D\atop\ell\text{ prime}}(\ell-B)
  +\sum_{A<\ell\le B\atop\ell\text{ prime}}(B-\ell)=h^2.
\]
For one omission on each side, the two lower primes $a<c$ must be consecutive and $g+(c-a)=(k+1)^2$ with $k\equiv3\pmod4$. The allowed distances below and above $B$ are respectively $1\le B-a\le k-1$ and $2\le c-B\le k$. Their sum is even, so $4\le c-a\le2k-2$ and $k^2+3\le g\le(k+1)^2-4$.

## Height localization for a match on either side

Set $L=\log p$ and $H(s)=2e^{-2s}\operatorname{li}(e^{2s})$. For any sufficiently large $k$ let $\ell_k$ be the root near $k^2$ of
\[
F_k(s)=k^{-2}(1-H(s-\log k))-H(s)=0.
\]
Any sufficiently large adjacent match on either side has
\[
|L-\ell_k|\ll e^{-c_1 k},\qquad
\ell_k=k^2+\frac32+O\left(\frac{\log k}{k^2}\right)
\]
for some absolute $c_1>0$, where $k$ is its nonprime rank. To verify the root and the error, use $H(s)=s^{-1}+(2s^2)^{-1}+O(s^{-3})$ and $H'(s)=2/s-2H(s)=-s^{-2}+O(s^{-3})$. Hence $F_k'(s)\asymp k^{-4}>0$ on $s\asymp k^2$. For bounded $v$, $F_k(k^2+v)=(v-3/2)/k^4+O(\log k/k^6)$. This establishes the unique root in $[k^2+1,k^2+2]$ and the claimed expansion. For a true adjacent match, $L\sim k^2$ and $B=(p/k)(1+O(e^{-c\sqrt L}))$, using the block sum and, on the following side, the prime-gap bound above. Substitute into $C(B)=P(p)$ and divide by $p^2/2$. Axler's equation (1.3) gives $F_k(L)=O(e^{-c_2\sqrt L})$ for an absolute $c_2>0$. The derivative bound and absorption of polynomial factors yield the exponential window. [Axler, (1.2)–(1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

## Genuine controls and the remaining obstruction

The verifier scans all genuine prime/nonprime overlaps through lower cutoff $300000$ and also uses the 13 listed exact overlaps. Deléglise–Rivat independently reconstructs both absolute prefix values in each listed anchor, and trial division checks the omitted and upper primes at the two neighboring jumps. None of the six exhaustive or 13 listed central overlaps has a matching adjacent prefix on either side. At the known triple $(p,B)=(11,9)$ the first backward block reaching 11 sums to 17, while the first forward block reaching 13 sums to 22.

The same verifier checks two actual local two-sided patterns. At $B=10665$ the two rank-three nonprime blocks sum to the genuine consecutive primes $31991,32003$, with exactly the omissions $10663,10667$. Nevertheless $C(B)-P(31991)=-1071300$. At $B=118034$ two rank-seven blocks sum to the consecutive primes $826211,826271$, with unique omissions $118033,118037$ and central difference $-19702392293$. In each case the offsets at the two neighboring pairs equal the same nonzero central difference because the respective jump sizes agree. Thus even true local labels and both exact neighboring jumps can leave the absolute prefix equality undecided. The results above restrict adjacent matches and leave an isolated triple with both neighbors missing possible, as already occurs at 28.

```powershell
uv --no-cache run --offline python work/jump240_check.py outputs/auditoria_normas_a154587.json --out work/jump240_controls.json --primesum work/primesum-1.8/primesum.exe
```
