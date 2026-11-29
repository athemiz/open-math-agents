# An explicit cutoff window for each reduced fraction

At any second common value put \(g=\gcd(2t+1,B)\), \(m=B/g\), and \(k=(2B-2t-1)/g\), where \(t\) and \(B\) are its triangular index and last nonprime. Then
\[
                       92k<3m .
\]
In particular \(m\ge31\), and every possibility with \(m\le92\) has \(k=1\). Each reduced fraction \(r=k/m\) locates the possible cutoff in a finite window at any height. This restriction holds for every triangular nonprime prefix beyond the search frontier, without using its membership in the prime-prefix sequence. [Search frontier](../contraexemplo/README.md) · [Counting repetitions of a fixed fraction](ContagemPorRaios.md)

## The cutoff window

Write \(P(x)\) for the sum of primes through \(x\) and \(T(x)=x(x+1)/2\). The identity \(T(t)=T(B)-P(B)\) gives
\[
   8P(B)=(2B+1)^2-(2t+1)^2=k(4m-k)g^2+4B+1 .
\]
The integers \(k\) and \(g\) are odd, and \(\gcd(k,2m)=1\). At large cutoffs \(0<k<2m\). With \(v=r-r^2/4\) one obtains
\[
   2P(B)/B^2=v+1/B+1/(4B^2),\qquad
   z=T(B)/P(B)=\frac{1+1/B}{v+1/B+1/(4B^2)}.
\]
For any second triple \(B>45{,}500{,}250{,}000{,}000\). With \(w=\log B\), the explicit prime-sum bounds give \(w-0.52<z<w-0.50\). Since \(0<v<1\), one has \(z<1/v\), so \(v<1/(w-0.52)<25/773\). The last inequality uses \(w>31.44\). At \(r=3/92\) the increasing function \(r-r^2/4\) has value \(1095/33856>25/773\); the cross products differ by 35. Thus \(r<3/92\), proving the first assertion. [Explicit bounds with their derivation from Axler](../../excesso-zero-nov29/sinal-exato/PotenciaPrimaInferior.md) · [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

More precisely,
\[
  0<1/v-z=\frac{(1-v)/B+1/(4B^2)}{v(v+1/B+1/(4B^2))}
          < \frac{2}{Bv^2}.
\]
Since \(v>1/w-1/B-1/(4B^2)>1/(2w)\) by the lower prime-sum inequality, the last expression is less than \(8w^2/B<10^{-8}\) throughout the range. The function \(w^2 e^{-w}\) is decreasing there. We get
\[
       1/v+0.50-10^{-8}<\log B<1/v+0.52.
\]
In particular, for every integer \(M\ge1\), any second common value with \(m\le M\) must have
\[
              B<\exp\!\left(\frac{4M^2}{4M-1}+0.52\right).
\]
Indeed \(k/m\ge1/M\), and \(v\) increases on \((0,2)\). This bound is finite for each given \(M\) but grows exponentially with it.

## An exact restriction on two cutoffs in the same window

When two lower coincidences share the same reduced fraction, put \(h=B'-B>0\), \(n=\pi(B')-\pi(B)\), \(S=P(B')-P(B)\). Then \(h=2md\) for an integer \(d\). Comparison with the midpoint of the prime interval shows that \(|n-vh|\le(h^2+h)/(2B)\). But \(vh=k(4m-k)d/(2m)\). Thus if \(m(h^2+h)<B\), then \(n=vh\), \(4m^2\mid h\), and \(2S-(2B+h)n=h\). For even \(m\) the modulus improves to \(8m^2\) by parity. [Derivation and bounds for different fractions](ContagemPorRaios.md)

The Lean file checks the quadratic identity, the finite-set midpoint inequalities, the divisibility and exact centered sum under their stated hypotheses, and the rational arithmetic that forces \(92k<3m\). Axler's prime-sum inequality and the finite search frontier enter the mathematical argument above. To reproduce the algebra, run `lake env lean FixedRay.lean` in a Mathlib v4.33.1 environment. [Lean source](FixedRay.lean)
