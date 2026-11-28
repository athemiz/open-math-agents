# Quadratic fields at the two outer terms

Write `T(n)=n(n+1)/2`. In a second coincidence let `Y=T(t)=P(p)=C(B)` and `U=P(B)`, so `Y+U=T(B)`. Take

\[
g=\gcd(2t+1,2B+1),\qquad x=(2t+1)/g,\quad y=(2B+1)/g.
\]

The integers `x,y` are positive, odd and coprime. The standard prime-sum estimates give `t/B→1`, so in the range of sufficiently large candidates we have `1<y/x<√2`. In fact positivity of `Y-U` also follows throughout the previously uncovered range from the lower bound `Y/U>29`. The two outer terms of the arithmetic progression become

\[
A_-=\frac{8(Y-U)+1}{g^2}=2x^2-y^2,\qquad
A_+=\frac{8(Y+2U)+1}{g^2}=2y^2-x^2.
\]

Let `d_i` denote the positive squarefree part of `A_-` or `A_+`, respectively, and put `d=d_1d_2`. The problem of bounding `d` concerns the actual integer equalities in these formulas.

## Local obstructions

The linear combinations `2A_-+A_+=3x²` and `A_-+2A_+=3y²` show that `gcd(A_-,A_+)` divides 3. Modulo 3, both terms are 1 if neither of `x,y` is divisible by 3, and both are 2 otherwise. In particular the two terms are coprime and `A_-A_+≡1 (mod 3)`. Modulo 8 each is 1. If an odd prime `ℓ` divides either term, reduction of the respective binary form gives a nonzero square root of 2 modulo `ℓ`. Therefore

\[
d_i\equiv1\pmod8,\qquad d\equiv1\pmod {24},\qquad
\ell\mid d\Longrightarrow \ell\equiv1,7\pmod8.
\]

The squareclass `d=1` would give four nonconstant rational squares in arithmetic progression, impossible by Fermat's four-squares theorem. Hence the smallest locally admissible value is 73. The classical progression `1,25,49,73` also shows that 73 is attained by the primitive two-center equations. [González-Jiménez–Steuding, Theorem 1 and Corollary 1](https://publi.math.unideb.hu/paper/1480/download/10_5486_PMD_2010_4619.pdf)

There are stronger obstructions depending on how the factors of `d` divide between `d_1` and `d_2`. For `ℓ|d_1`, `y²≡2x² (mod ℓ)` gives `A_+≡3x² (mod ℓ)` and `A_+=d_2 v²` with `ℓ∤v`. Thus

\[
 \ell\mid d_1\Longrightarrow \left(\frac{3d_2}{\ell}\right)=1,
 \qquad
 \ell\mid d_2\Longrightarrow \left(\frac{3d_1}{\ell}\right)=1.
\]

For example, all squarefree products of two primes congruent to 7 modulo 24 are excluded. The factors would have to belong to the same `d_i`, since each prime is 7 modulo 8 and each `d_i` is 1 modulo 8. But `(3/ℓ)=-1` for each factor. This excludes 217, 553 and 889 among others. For two primes congruent to 17 modulo 24, the same Legendre symbols for 3 force the primes onto different sides. They must be quadratic nonresidues modulo one another. In particular `17·89=1513` is excluded, since 89 is a square modulo 17 and quadratic reciprocity is symmetric here. These exclusions do not use elliptic-curve computations.

## A rank-zero obstruction independent of the split

Set `r=y/x` and let `z` be the positive rational number with

\[
dz^2=(2-r^2)(2r^2-1).
\]

For example `z=uv/x²` when `A_-=d_1u²` and `A_+=d_2v²`. The following formulas give a rational point on the quadratic twist of `X_0(24)`:

\[
 E_d:\quad W^2=X(X+d)(X+4d),\qquad X=-2dr^2,\quad W=2d^2rz.
\]

This is the same twist as the one in González-Jiménez–Steuding after translating their abscissa by `d`. The displayed point is available even if neither outer term is itself a rational square. In that case the four square roots of the original progression need not all belong to `Q(√d)`. This explicit map avoids that field-of-definition assumption. [González-Jiménez–Steuding, Theorem 1 and Section 5](https://publi.math.unideb.hu/paper/1480/download/10_5486_PMD_2010_4619.pdf)

For every admissible `d>1`, the rational torsion on `E_d` consists of the identity and the three points with `W=0`. Indeed, 5 and 11 are good primes since neither divides `d`, and counting the residues gives respectively 4 or 8 points at 5, and 8 or 16 at 11. Prime-to-residue-characteristic torsion injects into good reduction, so no odd prime can divide the torsion order. The duplication formula at `W≠0` is

\[
 X(2Q)=\frac{(X(Q)^2-4d^2)^2}{4W(Q)^2}.
\]

Thus a point of order four would double to `(0,0)` and have `X=±2d`. Its ordinate squared would be `36d³` or `4d³`, neither a rational square. The point furnished by `r∈(1,√2)` has `W≠0`. Consequently every such coincidence requires positive Mordell–Weil rank on `E_d`.

Certified upper bounds from PARI/GP 2.19.1, using `ellrank` at effort 0, exclude the following additional locally admissible classes up to 1000:

```
97  217  313  337  433  553  577  673  697  721  889  937
```

Among the admissible classes at most 1000 the computations give rank two for `73, 193, 241, 409, 457, 601, 769`. This second list describes only the rank test. It does not assert that each class is attained by the prime sums. The rank-zero claims use the computed upper bounds `R=0`, without assuming BSD or using analytic rank to infer the algebraic rank. [PARI/GP documentation for `ellrank`](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank)

```gp
allowed(d)={my(f=factor(d));if(!issquarefree(d),return(0));for(i=1,matsize(f)[1],if(f[i,1]%8!=1&&f[i,1]%8!=7,return(0)));1};
setrand(1);
forstep(d=1,1000,24,if(allowed(d),E=ellinit([0,5*d,0,4*d^2,0]);v=ellrank(E,0);print([d,v[1],v[2],elltors(E)[1]])));
```

## A stronger lower bound tied to the genuine lower prefix

In a coincidence `8U=g²(y²-x²)`. If `3∤U`, then `3∤g` and exactly one of the primitive centers is divisible by 3. Hence both `A_-` and `A_+` are 2 modulo 3 and both `d_i` are 17 modulo 24. The least eligible `d_i` in that residue class are 17, 41 and 89. Since the `d_i` are coprime, the only products below 1921 are `17·41=697` and `17·89=1513`. The former has rank zero in the table and the latter fails the Legendre test above. Thus **if the genuine `P(B)` is not divisible by 3, then `d≥1921`**. The primitive center pair `(7,9)` attains the number 1921 in the algebraic equations alone, with `A_-=17`, `A_+=113`.

In the specific class 73, each `d_i` is 1 modulo 3, so `3|U`. Also `73≡3 (mod 5)` is a nonresidue. If both centers were 5-adic units, their squares would be equal or opposite modulo 5, and in both cases the product `A_-A_+` would be a nonzero square modulo 5. Since 5 does not divide `d`, this is impossible. Exactly one center is thus divisible by 5, and `v₅(U)=2v₅(g)` is even. More precisely, modulo 5 it is `x` that is divisible by 5 in the split `d_1=1,d_2=73`, and `y` in the opposite split. These extra restrictions involve the actual prime prefix `U` and leave class 73 open when they hold.

## Why class 73 survives a real neighborhood test

Even the specific split `d_1=1,d_2=73` admits primitive odd centers with `y/x→1` from above. Consider the intersection of quadrics

\[
 u^2-2x^2+y^2=0,\qquad -x^2+2y^2-73v^2=0
\]

in projective space. It is a smooth genus-one curve. In the pencil the coefficients of `u,x,y,v` vanish at four distinct projective values. Equivalently a dependence of the two gradients would force all but one coordinate to vanish, which is inconsistent with the equations. A smooth intersection of two quadrics in projective three-space has genus one. Choose the rational point `O=(1,5,7,1)` as the origin.

Applying the preceding map with `r=y/x` and `z=uv/x²` gives a nonconstant morphism to `E_73`. The image of `O` is a point with nonzero ordinate. The rational point `(-1,5,7,1)` maps to its negative. After translating the image of `O` to the identity the morphism is an isogeny. It carries the second point to the negative of twice a nontorsion point, so the source curve has a rational nontorsion point as well.

Some positive multiple of that point lies in the real identity component and in a 2-adic open subgroup of the identity on which `y/x` is a unit. The real component group is finite, and the 2-adic group is compact with a basis of open subgroups at the identity. The real multiples of a nontorsion point in its identity circle are dense and its 2-adic multiples remain in the chosen subgroup. The positive branch of the real arc, given in the chart `x=1` by

\[
1<r<\sqrt2,\qquad u=\sqrt{2-r^2},\qquad
v=\sqrt{(2r^2-1)/73},
\]

lies in the real component containing `O`. It comes arbitrarily close to `r=1`. Thus there are rational points on that arc approaching 1 from above, with `r` a 2-adic unit. For reduced `r=y/x` the integers `x,y` are consequently both odd. Rescaling from the chart gives rational `u,v` whose squares times 1 and 73 are integers. Since 73 is squarefree, the two rational denominators are 1. This gives the claimed primitive integer equations. The argument may preserve any fixed finite collection of local neighborhoods met by `O` by taking a further multiple.

This density statement leaves a quantitative height condition. A genuine coincidence has `r−1∼1/(2 log B)` and `y≤2B+1`. For the point on `E_d` with this abscissa, the reduced numerator and denominator of `X=-2dy²/x²` have logarithmic height `2 log y+O_d(1)`. Its Néron–Tate height is therefore `log y+O_d(1)`. Every sequence of such coincidences in a fixed class satisfies

\[
 (r-1)\widehat h(Q)\le \tfrac12+o(1).
\]

At `r=1` the limiting point `(-2d,2d√d)` has order four by duplication. After translating by a rational point of order two on the bounded oval, the local real elliptic logarithm thus has a torsion target. The abscissa has nonzero derivative there as a function of `r`. A uniform lower bound at the required inverse-height scale on this real distance could constrain the remaining classes. The general lower bound of David for a fixed curve and generators has the form `exp(-C log M (log log M)^k)` in the coefficient size `M`. It does not dominate the `M^-2` scale corresponding to inverse canonical height. The positive-rank construction here proves there is no fixed positive real gap from `r=1`; it does not prove that the approaching points satisfy the inverse-height inequality or any prime-prefix identities. In particular class 73 is still open for the original sums. [David, *Minorations de formes linéaires de logarithmes elliptiques*](https://www.numdam.org/item/MSMF_1995_2_62__1_0/)

## Packing directions in a logarithmic interval

Fix an admissible `d>1` and write `R_d` for the Mordell–Weil rank of `E_d`. For coincidences in the interval `L≤log B≤2L`, there are at most

\[
 O_d\!\left((L/\log L)^{R_d/2}\right)
\]

distinct directions `r=y/x`. Indeed the prime-sum estimate in `T(B)-T(t)=P(B)` gives, with `w=log B`,

\[
 t/B=1-1/(2w)+O(w^{-2}),\qquad r=1+1/(2w)+O(w^{-2}).
\]

Associate to each direction the point `Q=(X,W)` on `E_d` with `X=-2dr²` and `W>0`. Uniformly in the logarithmic interval, `X=-2d+O_d(1/L)` and `W` tends to `2d√d`, so `W` is bounded below by a positive constant depending on `d`. For distinct directions the abscissas differ. The secant through `Q₁` and `-Q₂` has slope `(W₁+W₂)/(X₁-X₂)`, up to an overall sign. The addition formula gives

\[
 X(Q_1-Q_2)=\left(\frac{W_1+W_2}{X_1-X_2}\right)^2-5d-X_1-X_2\gg_d L^2.
\]

The rational logarithmic abscissa height is at least `2 log L−O_d(1)`. Thus `ĥ(Q₁−Q₂)≥log L−O_d(1)`. On the other hand `ĥ(Q)=log y+O_d(1)≤2L+O_d(1)` for every point in the interval. The positive definite height pairing on `E_d(Q)` modulo torsion now puts the projected points in a Euclidean ball of radius `O_d(√L)` and separates them by `≫_d √log L`. In particular distinct directions cannot have the same projection once `L` is large. Disjoint Euclidean balls of radius a fixed fraction of `√log L` centered at these points fit in an enlarged ball of radius `O_d(√L)`. Comparing `R_d`-dimensional volumes proves the bound. Rank-zero classes are already excluded by torsion.

Inverting the displayed estimate for `r` gives `log B=1/[2(r−1)]+O(1)`, with a uniform constant. A fixed direction can therefore meet at most `O(1)` of the intervals `2^k≤B<2^(k+1)`. The same holds for octaves in `p`, since `log p=log B+(log log B)/2+o(1)`. In particular the seven rank-two classes through `d=1000` occupy at most `O(L/log L)` out of the `O(L)` octaves in the logarithmic interval. The count concerns occupied octaves. A coincidence in one of the remaining octaves is compatible with this estimate.

For a reproducible rank record, run `gp -q -f verify_twist_ranks_upto1000.gp` from this directory. The recorded output is `twist_ranks_upto1000.txt` and lists both the lower and the upper rank bound for every locally admissible class through 1000.

## Elliptic logarithms strengthen the separation

For fixed admissible \(d>1\) of rank \(R=R_d>0\), the number of occupied octaves in \(L\le \log B\le 2L\) is
\[
 O_d\!\left(
 L^{R/2}\exp\!\left[-c_d\frac{\log L}{(\log\log L)^{R+2}}\right]
 \right)
\]
for some \(c_d>0\). The same bound holds for the number of distinct directions in that interval and for the count of occupied octaves in \(p\) among those coincidences. In rank two this gives \(O_{d,A}(L/(\log L)^A)\) for every fixed \(A>0\).

For distinct directions take the points \(Q_1,Q_2\) on the branch \(W>0\), so \(X_i=-2d+O_d(1/L)\) and \(W_i\to 2d\sqrt d\). Both lie on the same short arc of the bounded oval. Their difference lies in the real identity component. Its elliptic logarithm modulo the least positive real period \(\omega\) is the integral of the invariant differential \(dX/W\) from \(Q_2\) to \(Q_1\) on the short arc. On this arc \(W\) is bounded away from zero, so this real representative is \(O_d(1/L)\). Here the common positive sign of the ordinates places both points near the same point on the curve. The difference is nontorsion for large \(L\) by the secant estimate above.

Fix lifts \(G_1,\ldots,G_R\) of a basis of \(E_d(\mathbf Q)\) modulo torsion and write \(Q_1-Q_2=\sum_i m_iG_i+\tau\), with \(\tau\) torsion. Doubling kills \(\tau\), since the torsion here has exponent two. It also puts every \(2G_i\) in the real identity component, since the real component group has order two. Fix real elliptic logarithms \(u_i\in[-\omega/2,\omega/2]\) of the rational points \(2G_i\). The small real logarithm of \(2(Q_1-Q_2)\) then has the expression
\[
 \Lambda=\sum_i m_i u_i-m_0\omega,\qquad
 0<|\Lambda|\le K_d/L,\qquad
 |m_0|\le (R/2)\max_i|m_i|+1
\]
for an integer \(m_0\). The nonvanishing follows from the nontorsion of \(Q_1-Q_2\).

With these fixed logarithms, David's lower bound, in the form of equation (14) and the appendix of Stroeker–Tzanakis, gives
\[
 \log|\Lambda|\ge
 -C_1\log(M+C_2)\bigl(\log\log(M+C_2)+C_3\bigr)^{R+2},
 \qquad M=\max(2,\max_i|m_i|).
\]
The constants depend on the fixed curve, chosen generators and periods. In the appendix one can take \(u_0=\omega\), a logarithm of the identity, and \(t=1\). Its coefficient parameter may be taken to be a fixed multiple of \(M+C_2\) because of the bound for \(m_0\). The translation \(X=x-5d/3\) gives the required rational short model and preserves \(dX/W\). The lower bound applies to the displayed nonzero linear form in logarithms of rational points, regardless of denominators of the original points \(Q_i\). [Stroeker–Tzanakis, *Acta Arithmetica* 67 (1994), equation (14)](https://matwbn.icm.edu.pl/ksiazki/aa/aa67/aa6725.pdf#page=7), [Appendix](https://matwbn.icm.edu.pl/ksiazki/aa/aa67/aa6725.pdf#page=19).

The positive definite height pairing and \(\widehat h(Q_i)\le 2L+O_d(1)\) give \(M\ll_d\sqrt L\). For large \(L\), combining the two bounds on \(\log|\Lambda|\) thus gives
\[
 \log(M+C_2)\gg_d \frac{\log L}{(\log\log L)^{R+2}}.
\]
The distance between the two projected lattice points in the norm \(\sqrt{\widehat h}\) is bounded below by a positive constant times \(\max_i|m_i|\), by the least eigenvalue of the fixed height pairing. It is therefore at least \(\exp(c'_d\log L/(\log\log L)^{R+2})\) for a suitable \(c'_d>0\) and all sufficiently large \(L\). Pack balls of half this separation in the \(R\)-dimensional ball of radius \(O_d(\sqrt L)\). This gives the stated bound after absorbing constants in \(c_d\). The constants and the large-\(L\) threshold can be determined from the fixed generators, heights, local differential bounds and effective prime-sum estimates. For the seven rank-two classes through 1000 the constants can be taken uniformly by taking extrema over the finite list. Each direction meets \(O(1)\) octaves by the preceding inversion.
