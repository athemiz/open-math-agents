# A direct obstruction from three differences

The example at \(p=967\) admits a short proof using three factorizations, the signs of real roots, and the primes 2 and 23. It also gives an infinite family of inequivalent spacing ratios for the rational-translation problem.

Let \(o_0<o_1<o_2<o_3\) be multiples of eight. Set \(G_i=(o_3-o_i)/4\) for \(i=0,1,2\). Suppose there are rational squares \(r_i^2=z+o_i\) whose roots are units at 2. Normalize their signs by \(r_i\equiv1\bmod4\), use their common positive reduced denominator \(D\), and let \(E_i\) be the **positive** squarefree part of \(\lvert D(r_i+r_3)/2\rvert\). Every odd prime in \(E_i\) divides \(G_i\), as follows by multiplying the half-sum by the half-difference. The three half-sums all have the sign of \(r_3\).

For every 2-adic integer \(r\equiv1\bmod4\) one has \(r^2+2r\equiv3\bmod32\), since \((r-1)(r+3)\) is divisible by 32. Subtracting this identity at \(r_i\) and \(r_0\) shows that for a **single** odd residue \(\eta\),

\[
 E_i\equiv\eta c_i \pmod8,\qquad
 c_i=1-(o_i+o_3-2o_0)/4.
\]

Indeed, the half-sum modulo eight before taking its absolute value equals \(D(r_0-(o_i+o_3-2o_0)/4)\). The subtracted quantity is even and \(r_0\equiv1\bmod4\), so \(D r_0\) and the common real sign can be absorbed in \(\eta\).

Suppose an odd prime \(q\) satisfies \(G_0\equiv G_2\not\equiv0\bmod q\) and \(G_0\) is a square modulo \(q\). Then \((E_0E_2/q)=+1\). To see this, use the triple \((0,2,3)\) and put \(a=G_0-G_2,\ b=G_0,\ x=(r_0+r_2)(r_0+r_3)/4\). The product \(x(x+a)(x+b)\) is a rational square. If \(v_q(x)\le0\), the quotient \((x+a)/x\) is a local square since it is 1 modulo \(q\). Thus \(x+b\) is a local square. If \(v_q(x)>0\), it is a unit congruent to \(b\), itself a nonzero square. The rational square class of \(x+b\) equals \(E_0E_2\) because the two relevant half-sums have equal signs.

Let \(\chi_0,\chi_2\) be real characters on the odd residues modulo eight. Assume that every odd prime factor \(s\) of \(G_i\) satisfies \((s/q)=\chi_i(s)\) for \(i=0,2\), and every odd prime factor of \(G_1\) belongs to the kernel of \(\chi_0\chi_2\). The three preceding conditions imply the necessary identity

\[
 1=(\chi_0\chi_2)(c_1)\,\chi_0(c_0)\,\chi_2(c_2).
\]

Indeed \((E_0E_2/q)=\chi_0(E_0)\chi_2(E_2)\) and \((\chi_0\chi_2)(E_1)=1\). Substituting the three expressions modulo eight cancels \(\eta\). The condition uses only the differences incident to the largest square.

## The actual prefix at 967

Here \(P(967)=C(414)=71208\). The four offsets are \(0,569664,687240,3744224\) and

\[
G_0=2^3\cdot11^2\cdot967,\qquad
G_1=2^3\cdot5\cdot19841,\qquad
G_2=2\cdot7\cdot79\cdot691.
\]

Take \(q=23\), \(\chi_0(s)=(2/s)\), and \(\chi_2(s)=(-2/s)\), interpreted as the usual characters modulo eight. Both \(G_0\) and \(G_2\) are 2 modulo 23, a square. On the odd prime factors of \(G_0\), the Legendre symbols of \(11,967\) are respectively \(-1,+1\). On those of \(G_2\), the symbols of \(7,79,691\) are \(-1,-1,+1\). The factors \(5,19841\) of \(G_1\) are 1 modulo 4, in the kernel of \(\chi_0\chi_2=(-1/\cdot)\). Finally \(c_0=c_1=1\) and \(c_2=-1\) modulo eight. The required right side is \(-1\), a contradiction.

Each separate triple nevertheless has a rational translate with odd unit roots. All four exact examples appear in the [certificate](square_translate_certificates.json), where each can be checked just by squaring three fractions. A [Lean module](ObstrucaoDoPrimo967.lean) checks the modulus-32 identity with odd denominators, the three factorizations and the incompatibility of the possible positive squarefree parts.

## Varying the spacings

The [full Lean proof](CasoEliptico967.lean) derives the contradiction for arbitrary rational input, including denominators divisible by 23. The [joint theorem](QuatroTriplasDoPrimo967.lean) also checks the four independent triples by integer identities.

Keep \(G_1,G_2\) fixed and replace \(G_0\) by \(G_0\,967^{2n}\) for any integer \(n\ge0\). Recover the four offsets as \(0,4(G_0-G_1),4(G_0-G_2),4G_0\), using the new \(G_0\). Their ordering, the three odd prime supports, and all required residues modulo eight and 23 are preserved because \(967\equiv1\bmod23\). The obstruction holds throughout. The ratio \(G_0/G_1\) strictly increases, so these examples have distinct spacing ratios even up to rational square scaling. The example at \(n=0\) comes from the actual prime prefixes.
