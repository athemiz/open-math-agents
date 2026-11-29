# A shared square root at the two terminal steps

Write $P(p)$ for the sum of the primes through $p$ and $C(B)$ for the sum of the positive nonprimes through $B$, including 1. For a prime $p$, set $Y=P(p)$ and choose the first nonprime $B$ with $C(B)\ge Y$. When $Y\ge B$, write

$$
8(Y-p)+1=d_p a^2,\qquad 8(Y-B)+1=d_B b^2
$$

with positive squarefree coefficients. If $Y=t(t+1)/2$, then $x=2t+1$ satisfies both

$$
x^2-d_p a^2=8p,\qquad x^2-d_B b^2=8B.
$$

Even after freeing the second coordinates $a,b$, requiring the same integral $x$ in both equations can exclude a real prime prefix for which each equation has an integral solution. [Lean proof](SharedTerminalRoot.lean)

## A prime prefix with incompatible roots

The prime prefix through 401 totals 14,288. The adjoining nonprime sums are $C(187)=14{,}131$ and $C(188)=14{,}319$, giving $B=188$. Both square factors are 1. The coefficients are $111097=7\cdot59\cdot269$ and $112801=13\cdot8677$. The first norm has the integral solution $(170593497281,511812993)$. An integral solution for the second norm has a 166-digit first coordinate. Both substitutions are checked exactly. Here $Y-B=C(187)-31$. [Integer coordinates](joint260_integral_example.json) · [Independent Lean import](SharedTerminalRootCheck.lean)

Both jumps are 2 modulo 3 and both coefficients are 1 modulo 3. In either equation this gives $x^2-u^2\equiv1\pmod3$, forcing the second coordinate to be divisible by 3. The first equation then requires $x^2\equiv4\pmod9$, and the second requires $x^2\equiv1\pmod9$. In general, for these residue classes of jumps and coefficients, a shared root forces $p\equiv B\pmod9$. The Lean theorem `equal_steps_mod_nine` proves the implication for all such residues. The target 14,288 itself is already 2 modulo 3, which rules out triangularity directly. The example establishes that independently solving the two norm equations loses a constraint. [Checked statements and proof](SharedTerminalRoot.lean)

## Exact overlaps of the prime and nonprime sums

For the 13 recorded values with $P(p)=C(B)$, both discriminants come from actual preceding prefix sums. For 28, the two squarefree coefficients are 137 and 17 and the common solution is $(x,u,v)=(15,1,3)$. Each of the other 12 has an obstruction in one equation alone. These are the 13 entries of the cited data snapshot. [Prime-sum audit](auditoria_normas_a154587.json) · [Individual certificates](joint260_overlap_witnesses.jsonl)

The short certificates give an odd prime $q$ and a jump $n\in\{p,B\}$. If $q$ divides $8(Y-n)+1$ exactly once and $8n$ is a nonsquare modulo $q$, reduction gives the impossible congruence $x^2\equiv8n\pmod q$. In the other case the discriminant is a nonzero nonsquare modulo $q$ and $v_q(n)$ is odd. The quadratic form $x^2-d u^2$ has even valuation when nonzero, as one sees by removing the common power of $q$ from $x,u$. This yields an obstruction modulo $q^{v_q(n)+1}$. Neither criterion supplies such a prime at every possible new overlap.

Run `python joint260_verify.py` alongside the two certificate files to check the obstructions, both integer solutions, and the prefix sums through 401. The larger prefix sums in the table use the earlier two-algorithm audit. [Python verifier](joint260_verify.py) · [Lean kernel record](SharedTerminalRoot.log) · [Reimport record](SharedTerminalRootCheck.log)
