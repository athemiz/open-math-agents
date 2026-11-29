# Small rational denominators for triangular prime prefixes

Use the notation and centered correction from [the integer-scaling proof](NoIntegerScalingOfTriangularPrimePrefixes.md). If two triangular prime prefixes with endpoints \(x<y\) have centered vectors related by the fraction \(a/b>1\) in lowest terms, then

\[
Q(x)=Q(y),\qquad y=(a/b)x+(a/b-1)/2.
\]

Both \(a\) and \(b\) are odd because both centered coordinates are odd. Thus \(a\ge b+2\). In particular \(\log(y/x)>\log(1+2/b)>2/(b+1)\), using the power series of \(\log((1+r)/(1-r))\) at \(r=1/(b+1)\).

## Analytic comparison

Put \(F_c(L)=L^{-1}+(2L^2)^{-1}+(2L^3)^{-1}+cL^{-4}\). For \(y\ge x\ge905{,}238{,}547\), Axler gives \(D(x)>F_{3/10}(\log x)\) and \(D(y)<F_{53/40}(\log y)\). [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Suppose \(x\ge x_0\), \(L=\log x\), \(\log(y/x)\ge s_0>0\). Integrating the first three terms of \(F_c\) and bounding their decreasing derivative magnitudes at \(L+s_0\) gives

\[
L^4(Q(x)-Q(y))>
s_0L^4\left(\frac1{(L+s_0)^2}+
\frac1{(L+s_0)^3}+\frac{3}{2(L+s_0)^4}\right)
-\frac{41}{40}-\frac{9L^4}{4x}.
\]

The first group increases with \(L\), since each \(L^4/(L+s_0)^j\), \(j\le4\), increases. The last error decreases with \(L\) for \(L>4\). If \(L_0<\log x_0<L_1\), evaluate the first group at \(L_0\) and bound the error by \(9L_1^4/(4x_0)\). The following checks use exact fractions. The margins are after subtracting \(41/40\) and before subtracting the centering error.

| \(x_0\) | \(L_0\) | \(L_1\) | Largest odd \(b\) excluded | \(s_0\) | Margin exceeds | Centering error below |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| \(6\cdot10^9\) | \(45/2\) | \(23\) | 1033 | \(1/517\) | 0.00044 | 0.000105 |
| \(2\cdot10^{13}\) | \(153/5\) | \(31\) | 1865 | \(1/933\) | 0.0129 | 0.00000011 |

Thus \(Q(y)<Q(x)\) under the respective cutoff and denominator hypotheses.

## Completing the finite ranges

When \(x<x_0\) and \(y\ge x_0\), one has \(Q(y)<F_{53/40}(L_0)+(4x_0^2)^{-1}\). The two recorded lists below have strictly decreasing centered ratios, and every squared ratio in each list exceeds its respective upper envelope. Those comparisons exclude repeated directions both within the list and between the list and all later endpoints.

- For \(x_0=6\cdot10^9\), the continuous project computation through prime-prefix value \(10^{18}\) gives exactly seven starters. The first prime with sum larger than \(10^{18}\) is \(6{,}649{,}205{,}951>x_0\). This proves the global exclusion for denominators at most 1033 using the existing reproducible range. Every partner of any of the seven starters is excluded, with no bound on the denominator. [Sieve](exhaust.go) · [Range record](exhaust-1e18.json)
- For \(x_0=2\cdot10^{13}\), the corresponding ten starters are complete according to Donovan Johnson's assertion in OEIS A066527. Their endpoint prime sums were already checked by Deléglise–Rivat and Lagarias–Miller–Odlyzko. The global exclusion for denominators at most 1865 over this longer range uses Johnson's separate completeness assertion. [OEIS A066527](https://oeis.org/A066527/internal) · [Checked starters](listed_prime_power_partners.json) · [Endpoint verifier](check_listed_prime_power_partners.py)

Run the following from the directory containing the checker and the two data records.

~~~sh
python3 -B check_scaled_triangular_prime_prefixes.py --rational
~~~

[Executed record](scaled_triangular_prime_prefixes_rational.json)
