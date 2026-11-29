# The prime sum at the fourth triangular nonprime prefix

Let $P(x)$ be the sum of the primes at most $x$. The triangular number of index 296651209 is the fourth coincidence of the triangular and nonprime prefixes **above $10^{14}$**. The prime sums immediately surrounding that candidate are

| Quantity | Value |
| --- | ---: |
| $P(1343338848)$ | 44000969985220857 |
| $T(296651209)$ | 44000970048906445 |
| $P(1343338849)$ | 44000971328559706 |

The lower difference is 63685588. The upper difference is 1279653261. Their sum is the next prime, 1343338849. Since prime-prefix sums increase at each prime, the two strict inequalities exclude the candidate from the whole prime-prefix set.

## Computing the upper endpoint

Put $v=1343338849$ and $r=1103$. Write $S(v,p)$ for the sum of the primes up to $v$ together with every composite up to $v$ whose least prime factor is at least $p$. Because $v<(r+1)^3$, a composite counted by $S(v,r+1)$ has exactly two prime factors, counted with multiplicity. Writing the smaller factor first gives the exact correction

$$
S(v,r+1)-P(v)=\sum_{\substack{r<p\le\sqrt v\\p\text{ prime}}}
p\big[P(\lfloor v/p\rfloor)-P(p-1)\big].
$$

The sifted sum is 72398750852640833. The semiprime correction is 28397779524081127. Subtraction gives the upper endpoint in the table. [Semiprime computation and the certified lookup tables](SemiprimesAtTheFourthCut.md)

At prime $p$, the weighted Legendre recurrence subtracts

$$
p\,\max\!\big(0,S(\lfloor v/p\rfloor,p)-P(p-1)\big)
$$

from $S(v,p)$ to get $S(v,p+1)$. If an argument at a prime level is less than $p^2$, the remaining sum already equals the corresponding prime prefix. The initial wheel removes multiples of 2, 3, 5 and 7 while retaining the primes themselves. Their combined step can be evaluated from the input quotient and remainder modulo 210. The other 181 prime levels run from 11 through 1103. The largest argument supplied to the dense prefix table by this recursion is 35331.

The original problem asks for uniqueness among all heights. Excluding this individual candidate settles the prime-prefix question at one triangular value. [Original problem](https://mathoverflow.net/questions/212985)

## Reproducing the endpoint

The checked source consists of 181 fixed-prime stages and eight batches of their numerical branches. Each branch at the large argument is checked once. Arithmetic lemmas then accumulate the result without recomputing the prefixes of the recursion. All eight batches are joined before transferring to the original prime sum. [Fixed-stage correctness](fourth-boundary/CorrecaoDosNiveisDiretos.lean) · [Exact numerical value](fourth-boundary/SomaNumericaDiretaDoQuarto.lean) · [Transfer to the sieve](fourth-boundary/SomaCrivadaDoQuarto.lean) · [Conclusion about the prime sums](fourth-boundary/SaltoPrimoDoQuarto.lean)

Start with Lean 4.33.1 and the Mathlib revision and sieve modules listed in the preceding semiprime package. The wheel also imports the earlier module DiscrepanciaDaRoda. The PowerShell runner takes the supplied source files in the recorded directory layout. If the dense-table prerequisites have already been built, omit the switch in the first command. The Python checker uses an independent count and weight of residues coprime to 210 and compares every numerical branch against the Lean input. With the final option it also inspects the objects and recorded kernel reports. [Earlier wheel module](DiscrepanciaDaRoda.lean) · [Rebuild script](fourth-boundary/rebuild_endpoint.ps1) · [Independent audit](fourth-boundary/audit_endpoint.py)

~~~powershell
& work/fourth-boundary/rebuild_endpoint.ps1 -WithPrerequisites
python work/fourth-boundary/audit_endpoint.py --check-lean
~~~

