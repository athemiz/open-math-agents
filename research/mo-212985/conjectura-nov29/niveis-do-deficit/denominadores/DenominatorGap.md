# Small reduced denominators at the actual two prefix endpoints

Use the integer levels and the genuine endpoints in [the level theorem](../IntegerLevels.md). Put \(r=j+k=\lceil x_k\rceil\), \(g=B-r\), \(d=2g-1\), \(\ell=C(B)-T(r)\) and \(e=P(p)-C(B)\). The reduced denominator studied here is \(b_0=B/\gcd(B,e)\). It is an ordinary integer defined even when the interpolated ranks are irrational. At every triple \(e=\ell=0\) and \(b_0=1\).

## The norm as a binary quadratic form

At the left and right ends of the nonprime segment, compare the increasing deficit with \(k\). This gives the strict left and weak right inequalities
\[
C(B)-B<T(r-1)<T(r)\le C(B).
\]
Conversely these inequalities put level \(k=r-j\) in the segment, provided \(k\ge1\). In particular \(0\le\ell<g\). With \(z=r-x_k\in[0,1)\), the identity \(T(r-z)=C(B)-Bz\) gives \(2\ell=z^2+dz\) and \(\Delta=d^2+8\ell\). For positive \(\ell\), this odd discriminant lies strictly between consecutive odd squares, hence is nonsquare. Writing \(S=T(x_k)\), the conjugate separation is \(D=B\sqrt\Delta\), and \(0\le Y-S<p\) for \(Y=P(p)\). The norm from the level theorem is
\[
N=(Y-S)(Y-S-D)=e^2-dBe-2\ell B^2,\qquad -B<e<p.
\]

For \(m\ge1\), suppose that \(p^m\mid N\). Since \(p\nmid B\), form the lattice of integer pairs \((a,b)\) with \(aB\equiv be\bmod p^m\). At a false level, every nonzero vector in this lattice satisfies
\[
\max(|a|,|b|)\ \ge\
\min\left(d,\sqrt{\frac{p^m}{1+d+2\ell}}\right).
\tag{1}
\]
Indeed the integral quadratic form \(F(a,b)=a^2-dab-2\ell b^2\) is divisible by \(p^m\) on the lattice, by multiplying by \(B^2\). For \(\ell>0\) the form has no rational zero outside the origin. For \(\ell=0\) at a false level one has \(0<e<p\), so \(p^m\mid e-dB\). Here \(d=\sqrt\Delta<p\). If \(F(a,b)=0\), either \(a=db\), or \(a=0\) and \(p^m\mid b\). All remaining vectors satisfy \(|F|\ge p^m\), giving (1). At a triple the lattice contains \((0,1)\).

The scales are \(d\sim B/\log B\), \(D\sim B^2/\log B\) and \(p\sim B\sqrt{\log B}\). Thus (1) forces a shortest nonzero vector in the maximum norm of size \(\gg(\log B)^{3/4}\) at false first-power survivors, and \(\gg\sqrt B\log B\) at false second-power survivors. The physical rational \(e/B\) supplies another constraint. At a sufficiently large false level \(D>p\) and \(Y>S\), so \(0<|N|<pD\). The latter strict positivity follows because \(Y=S\) forces \(x_k\) rational by the linear interpolation identity, hence integral and a triple. Since \(\gcd(B,e)^2\mid N\) and \(p\nmid B\), a false survivor must satisfy
\[
 b_0>\frac{B}{\sqrt D}p^{(m-1)/2}
      =(1+o(1))\sqrt{\log B}\ p^{(m-1)/2}.
\tag{2}
\]
If also \(|e/B|\le K\) for a fixed \(K>0\), apply \(|F|\ge p^m\) to the reduced pair \((e/\gcd(B,e),b_0)\) directly. It gives \(b_0\gg_K p^{(m-1)/2}(\log B)^{3/4}\), since this vector has \(F=N/\gcd(B,e)^2\ne0\). At a rational false level the stronger condition \(p^2\mid e-dB\) is impossible for large \(B\), since \(p<dB<p^2\). These assertions bound the shape of false survivors. They still allow an isolated true triple with \(e=\ell=0\).

## Exact controls

Through \(B=2{,}000{,}000\), 76,151 levels gave eight with \(b_0^4\le p\). Two levels had \(b_0=1\). At \(k=2\) both errors vanish, giving 28. At \(k=18{,}964\), \(B=440{,}304\), \(p=1{,}565{,}929\) and \(e=B\), so the reduced denominator alone accepts a genuine mismatch. The false prime-norm survivor at \(k=30\) instead had \(e=119\), \(\ell=16\), \(b_0=267\). Its shortest lattice vector at \(p=599\) has maximum norm 13, attained by \((13,4)\). A scan of all relevant integer second coordinates certifies minimality. The checker also tests the extrapolated rank estimate at every level and compares the list of triples against a separate scan of all nonprime endpoints. [Calculation](check_denominators.py) · [Full record](denominators.json) · [Denominator count for large cutoffs](Rarity.md)

The two quadratic form identities and the modular steps for the adjacent-prime and nonsquare tests are kernel-checked in Lean. The endpoint size estimates used to apply them are proved separately in the accompanying notes. [Lean lemmas](EndpointResidues.lean) · [Exact tests on the two residuals](../primos-adjacentes/ResiduosDosPrimosAdjacentes.md)
