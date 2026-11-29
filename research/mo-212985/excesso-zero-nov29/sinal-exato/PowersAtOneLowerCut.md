# Counting triangular nonprime prefixes whose two factors are powers of a common base

Write \(P(B)=\sum_{q\le B,\ q\ \mathrm{prime}}q\), \(C(B)=B(B+1)/2-P(B)\) and \(T(t)=t(t+1)/2\). At a genuine triangular nonprime prefix \(C(B)=T(t)\), put \(h=B-t\) and \(J=B+t+1\). Fix two positive integers \(u,v\). Count the distinct nonprime cutoffs \(B\le N\) that admit
\[
  h=u b^i,\qquad J=v b^j
\]
for some integer \(b\ge2\) and nonnegative integers \(i,j\). As \(N\to\infty\), their number is at most
\[
 \exp\!\left(O_{u,v}\big((\log\log N)^{3/4}(\log\log\log N)^{1/4}\big)\right).
\]
In particular it is \(O_{u,v,\epsilon}((\log N)^\epsilon)\) for every \(\epsilon>0\). The bound counts individual cutoffs, including a cutoff with no other solution in any specified neighborhood.

For any fixed positive integer \(M\) this also bounds the cutoffs with \(P(B)=M\ell^a\) for some prime \(\ell\) and \(a\ge1\). Indeed \(hJ=2P(B)\). Removing the powers of \(\ell\) from both factors leaves positive \(u,v\) with \(uv\mid2M\), so only finitely many pairs arise. If \(a\le A\), the same argument below bounds the number of cutoffs by \(\exp(O_M((\log A)^{3/4}(\log\log A)^{1/4}))\) as \(A\to\infty\). For \(M=1\) the separate explicit calculation excludes every exponent through 10,000 except for the known cutoff 9 and mass 17. [Explicit exclusion](PotenciaPrimaInferior.md)

## Recovering the cutoff from two small rational numbers

Set \(w=\log B\) and \(R=J/h\). Since \(2P(B)=hJ\),
\[
 Z_R=\frac{R+2+1/R}{4}=\frac{(2B+1)^2}{8P(B)}=\frac{T(B)}{P(B)}+\frac{1}{8P(B)} .
\]
The prime number theorem gives \(R\sim4w\) because \(J>h\). Thus \(j>i\) at large cutoffs. Put \(d=j-i\), \(x=b^d=(u/v)R\) and \(s=xd/j\). Here \(x\asymp_{u,v}w\) is an integer. For fixed \(u,v\), the pair \((x,s)\) determines \(B\) even when \(x\) has several representations as a power. In fact \(j/d=x/s\), \(J=v x^{x/s}\), \(h=J/R\), and \(B=(J+h-1)/2\).

Let \(S(w)=e^{2w}/(2\operatorname{li}(e^{2w}))\) and let \(U\) be its inverse on the increasing branch at infinity. The prime-sum estimate gives \(Z_R=S(w)+O(e^{-c\sqrt w})\). On a fixed small complex sector about the positive ray, \(U(z)=z+1/2+O(1/z)\) is holomorphic and has bounded derivative on a smaller sector. The earlier proof derives this from the expansion of the exponential integral, Rouché's theorem and Cauchy's formula. [Prime-sum error and definitions](../../centro-comum-nov29/FullExpansion.md) · [Sector for the inverse](../../centro-comum-nov29/GrowingDegree.md)

Now \(2B+1=v b^j(1+1/R)\). Taking logarithms, define the analytic function
\[
 \Phi(x)=U(Z_R)-\log(v/2)-\log(1+1/R),\qquad R=(v/u)x.
\]
At each observed cutoff,
\[
 (j/d)\log x=\Phi(x)+O(e^{-c'\sqrt x}).
\]
The omitted term \(\log(1+1/(2B))\) is \(O(1/B)\). On a fixed complex neighborhood of the positive ray at large arguments, \(\Phi(x)=vx/(4u)+O_{u,v}(1)\). In particular \(j\ll_{u,v}x\), since \(d\le\log x/\log2\). The rational ordinate \(s\) has denominator at most \(j\). Its smooth approximation is \(F(x)=x\log x/\Phi(x)\), with error \(O(e^{-c''\sqrt x})\) after decreasing the constant. For \(P(B)=M\ell^a\) with \(a\le A\), one has \(j\le A+O_M(1)\) and \(x=\ell^d\). The last displayed estimate and \(d\ge1\) give \(x\ll_M(A+1)\log x\), hence \(x\ll_M A\log(2A)\) as claimed.

## Separating the integer determinants

Consider one octave \(Z\le x<2Z\), and put \(\tau=\log(x/Z)\). There is at most one observed ordinate at any single \(x\) in this octave for large \(Z\). Different reduced rationals of denominator \(O(Z)\) differ by \(\gg Z^{-2}\), whereas each ordinate is within \(O(e^{-c''\sqrt Z})\) of the same value. Distinct abscissas yield \(\tau\)-separations of at least \(1/(2Z)\).

Write \(a=4u/v\) and \(g_Z(\tau)=F(Ze^\tau)-a\log Z\). On a fixed complex neighborhood of \([0,\log2]\) we have \(g_Z(\tau)=a\tau+O_{u,v}((\log Z)/Z)\). Choose degree \(k=\lfloor c_0(\log Z/\log\log Z)^{1/4}\rfloor\), with \(c_0>0\) sufficiently small. Use the \(m\asymp k^2\) columns \(e^{r\tau}g_Z(\tau)^j\) for \(r,j\ge0\), \(r+j\le k\). Put \(D=m(m-1)/2\). Write \(V\) for the product of the positive pairwise differences of \(m\) ordered nodes.

For the model columns \(e^{r\tau}(a\tau)^j\), the determinant divided by \(V\) is at least \(e^{-C m^2\log(m+1)}\) in absolute value. This is the exponential Cauchy–Binet lower bound with confluent integer exponents. It applies to these columns since the powers at each exponent \(r\) start at zero and are consecutive. Successive row divided differences remove precisely \(V\). Cauchy's estimates on the fixed complex neighborhood then bound the change in the divided determinant by \(((\log Z)/Z)\exp(C_{u,v}(m^2+mk+m\log(m+1)))\). With the chosen small degree this is less than half the model lower bound. The same divided-difference bounds give a smooth determinant at most \(V e^{C_{u,v}m^2}\) in absolute value. [Determinant lower bound, perturbation and upper bound](../../centro-comum-nov29/GrowingDegree.md)

Replacing the smooth ordinates by the observed centered ordinates changes the ordinary determinant by at most \(\exp(-c'''\sqrt Z+O_{u,v}(mk+m\log(m+1)))\), from multilinearity. This is smaller than half its smooth lower bound since \(V\ge(2Z)^{-D}\) and \(D\log(2Z)+Cm^2\log(m+1)=o(\sqrt Z)\). Thus the observed determinant is nonzero. Multiplying the column indexed by \((r,j)\) by \(Z^r\) and undoing the constant translation in the ordinate gives the rational determinant of \(x^r s^j\). The translation has determinant one. Multiplying each row by the \(k\)-th power of the ordinate's denominator clears every entry. Consequently the observed normalized determinant has absolute value at least \(e^{-E}\), where \(E=C_{u,v}km\log Z\) suffices.

Within a \(\tau\)-interval of length \(\delta\) the smooth determinant is at most \(\delta^D e^{C_{u,v}m^2}\). Choose \(\delta=\exp(-(E+C'_{u,v}m^2)/D)\). Both this upper bound and the error of replacing the smooth ordinates are less than \(e^{-E}/2\). Each interval therefore contains fewer than \(m\) observations. Covering the octave yields \(O(m\exp(O_{u,v}(1+\log Z/k)))\) cutoffs. Summing the octaves up to \(x\ll_{u,v}\log N\) gives the stated bound. For fixed \(M\) and \(a\le A\), sum instead up to \(x\ll_M A\log(2A)\). The argument leaves open both an isolated cutoff with large exponent and cutoffs with unrestricted factorizations.
