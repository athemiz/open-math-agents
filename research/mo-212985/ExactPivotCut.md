# Testing a triple coincidence at one triangular value

Fix $t\ge2$, put $Y=T(t)$, and suppose the nonprime cut $B$ and prime cut $p$ satisfy $C(B)\ge Y$ and $P(p)\ge Y$. Lean checks that **both sums equal $Y$ if and only if all three conditions hold**:

$$
 C(B-1)<T(t-1),\qquad P(p)<T(t+1),\qquad
 P(p)-P(B)+T(B)-2T(t)\equiv0\pmod B.
$$

The first two inequalities put the excesses $C(B)-Y$ and $P(p)-Y$ in the ranges $[0,B-t)$ and $[0,t]$. Their sum is therefore in $[0,B)$, and the congruence is precisely the assertion that this sum is divisible by $B$. Conversely, exact equality implies both inequalities because $B>t$. The formal theorem also proves that existence of a nonprime $B$ and prime $p$ satisfying the test is equivalent to membership in the official intersection. [Lean theorem](pivot244_CongruenciaDoCorte.lean) · [Compiler and axiom checks](pivot244_CongruenciaDoCorte.log)

The two inequalities can hold at false candidates: at $t=29,442$, both excesses are divisible by 30, but their sum 22,590 is nonzero modulo the actual cutoff $B=31,053$. The growing modulus is essential in the converse. A direct proof that the congruence fails at every later pivot passing the two inequalities remains open. [Genuine controls and local rank patterns](pivot_sieve244_exact.md)

There are global restrictions on repeat coincidences. At a hit let $h$ count nonprimes in $(t,B]$ and $k$ count primes in $(t,p]$. The integers $h+k$ and $2h+k$ each increase strictly through all triple coincidences. If $h$ fails to increase then $k$ must increase. The proofs include effective estimates joined to the known hit at 28. [Ten increasing integer labels](PivotCountLevels.md) · [Tail counts, quadratic inequalities and returns](pivot244_tail_count_forms.md)
