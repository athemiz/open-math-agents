# An arithmetic exclusion when one outer discriminant is square

Let \(T(v)=v(v+1)/2\), \(P(v)=\sum_{q\le v,\ q\ {\rm prime}}q\), and \(C(v)=T(v)-P(v)\), with 1 counted among the positive nonprimes. Consider a **genuine overlap** \(Y=P(p)=C(B)\) at prime \(p\) and nonprime \(B\). Put \(U=P(B)\) and form the progression

\[
N_-=8(Y-U)+1,\qquad D=8Y+1,\qquad (2B+1)^2,\qquad N_+=8(Y+2U)+1.
\]

If either \(N_-\) or \(N_+\) is an integer square and \(D\) is a square, then the normalized lower prime sum \(U/g^2\) has at least three distinct prime divisors. Here \(g\) is the gcd of \(2B+1\) and a positive root of the square outer term. In particular, \(D\) is nonsquare at every genuine overlap in this branch whose actual \(P(B)\) has at most two distinct prime divisors. There is no height restriction. The square on the left is equivalent to triangularity of the actual sum \(P(p)-P(B)\) when \(p>B\). The square on the right is equivalent to triangularity of \(T(B)+P(B)\). [MathOverflow question](https://mathoverflow.net/questions/212985) · [Earlier conditions on both outer terms](../OuterTermsOfThePrimeSums.md)

There are also quantitative restrictions on \(V=U/g^2\). Let \(r<s\) be the positive extreme roots of the three-term progression of squares provided by the chosen outer square. For the left term \((r^2,s^2)=(N_-,(2B+1)^2)\). For the right term \((r^2,s^2)=(D,N_+)\). Put

\[
M=\left\lfloor\frac{s+r}{s-r}\right\rfloor+1.
\]

For any prime \(\ell\) and any distinct primes \(q_1,q_2\),

\[
 \frac{V}{\ell^{v_\ell(V)}}\ \ge\ \frac{M(M-1)}{2},
 \qquad
 \frac{V}{q_1^{v_{q_1}(V)}q_2^{v_{q_2}(V)}}\ \ge\ \frac{M-1}{2}.       \tag{1}
\]

These give exact exclusions without taking a square root of \(D\). For an integer \(j\ge1\) the test \((s+r)/(s-r)\ge j\) is equivalent to \((j+1)^2 r^2\ge(j-1)^2 s^2\). The gcd \(g\) also uses only roots already known to be integral. In either case the inequalities are asymptotically at least \((2-o(1))(\log B)^2\) and \((1-o(1))\log B\), respectively. If \(B>36{,}200{,}000{,}000{,}000\), the explicit lower bounds in (1) are 1770 and 30. Existing finite coverage treats every smaller \(B\). [Finite coverage](../ContinuousCoverage36200.md)

## Primitive factorization

If \(D\) is a square, the three squares under consideration are \(r^2,a^2,s^2\) with consecutive difference \(8U>0\). Their roots are odd and positive. Any gcd of two of \(r,a,s\) divides the third, since \(r^2+s^2=2a^2\) and every such gcd is odd. Thus \(g=\gcd(r,s)\). The positive integers \(A=(s+r)/(2g)\) and \(L=(s-r)/(2g)\) are coprime and have opposite parity. They satisfy

\[
 A^2+L^2=(a/g)^2,\qquad AL=4U/g^2.
\]

In particular, \(g^2\mid U\). The primitive Pythagorean parametrization gives \(m>n\ge1\) coprime and of opposite parity with \(\{A,L\}=\{m^2-n^2,2mn\}\). It follows from factoring the hypotenuse squared minus the odd leg squared. The half-sum and half-difference of the hypotenuse and odd leg are coprime and multiply to the square of half the even leg, so they are \(m^2,n^2\).

The identity \(V=mn(m-n)(m+n)/2\) divides by two only in the even factor among the four pairwise coprime factors \(m,n,m-n,m+n\). This gives \(3\mid V\), since either \(3\mid mn\) or \(m\equiv\pm n\pmod 3\).

Both legs are at most \(2m(m-1)\) and at least \(2m-1\). Hence

\[
 \frac{s+r}{s-r}=\frac A L\le\frac{2m(m-1)}{2m-1}<m.
\]

Writing \(\rho=A/L\) also gives \(V=AL/4\ge \rho(2m-1)^2/4\). Consequently \(V\ge(8-o(1))(\log B)^3\) and \(g\le(1+o(1))B/(4(\log B)^2)\) when \(B\) grows along this branch. The scaled \(n=m-1\) model below attains this limiting bound for \(V\) as well as the one-prime cofactor bound.

After deleting one prime power, at least three unaltered factors of the normalized product remain. Every triple product of the unnormalized factors is at least \(m(m-1)\), by \(n(m-n)\ge m-1\), \(m+n\ge m+1\), and \(m-n\ge1\). After deleting the powers of two specified primes, at least two unaltered factors remain. Every pair of unnormalized factors has product at least \(m-1\). The division by two can reduce either bound by at most a factor of two. This proves (1). The argument includes the prime 2 among the deleted primes, since at most one of the four factors is even.

## At least three distinct prime divisors at every height

If \(V\) has at most two distinct prime divisors, at most two normalized factors can exceed one. For \(n=1\) and \(m\ge4\), the factors \(m/2,m-1,m+1\) exceed one. For \(n\ge2\), if \(m-n>1\), then the factors coming from \(m,m-n,m+n\) exceed one. If \(m-n=1\) and \(n>2\), the three factors from \(m,n,m+n\) exceed one. The remaining cases are exactly

| \((m,n)\) | \(V\) | Primitive roots \((r/g,a/g,s/g)\) | Possible \(2B+1\) |
|---|---:|---|---|
| \((2,1)\) | 3 | \((1,5,7)\) | \(5g,7g\) |
| \((3,2)\) | 15 | \((7,13,17)\) | \(13g,17g\) |

For \(B\ge3\) the elementary bound \(6P(B)\le B^2+4B+30\) follows by counting 2, 3 and the integers congruent to 1 or 5 modulo 6 other than 1. If \(B=6k+j\), the complete blocks give at most \(6k^2+4\) to \(P(B)\), with \(6k+1\) added when \(j\ge1\) and \(6k+5\) when \(j=5\). The stated inequality follows in each residue. The same bound is used in the existing kernel-checked proof. [Elementary bound and formal use](../NoIntegerScalingOfTriangularPrimePrefixes.md)

For \((m,n)=(2,1)\) and odd \(g\ge5\), the bound at \(B\le(7g-1)/2\) gives \(24P(B)\le49g^2+42g+113<72g^2\), whereas \(U=3g^2\). At \(g=1\) both proposed cutoffs are prime. At \(g=3\), \(B=7\) is prime and \(P(10)=17\ne27\). For \((m,n)=(3,2)\) and odd \(g\ge3\), the bound at \(B\le(17g-1)/2\) gives \(24P(B)\le289g^2+102g+113<360g^2\), whereas \(U=15g^2\). For \(g=1\) the proposed cutoffs are 6 and 8, where the actual prime sums are 10 and 17. This eliminates every row at genuine cutoffs.

## Size and precision

Both extreme roots satisfy \(r,s\sim2B\), since \(U\sim B^2/(2\log B)\). Their squared difference is \(16U\), giving \((s+r)/(s-r)=(s+r)^2/(16U)\sim2\log B\). This yields the asymptotic bounds stated above. For \(B>36{,}200{,}000{,}000{,}000\), one has \(\log B>156/5\), as \((2719/1000)^{156}<(36{,}200{,}000{,}000{,}000)^5\) and \(e<2719/1000\). Axler's Theorem 1.1 therefore gives

\[
 \frac{U}{T(B)}
 < \frac1w+\frac1{2w^2}+\frac1{2w^3}+\frac{53}{40w^4}
 <\frac{59}{1800},\qquad w=\frac{156}{5}.
\]

Set \(c=8U/(2B+1)^2<U/T(B)\). In the left-square case \(r^2/s^2=1-2c\), and in the right-square case it is \((1-c)/(1+c)>1-2c\). Thus \(r^2/s^2>(29/30)^2\), giving \(M\ge60\) and the stated integral bounds. [Axler, Theorem 1.1 and equation (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

The coefficient 2 in the asymptotic bound after deleting one prime is sharp for the primitive arithmetic together with the smooth prime-sum approximation. To see this, take arbitrarily large primes \(q=2m-1\) and \(n=m-1\). The largest primitive root is \(s_0=2m^2-1\), and \(V=m(m-1)(2m-1)/2\), whose cofactor after deleting \(q\) is exactly \(m(m-1)/2\). Choose a large real \(b_*\) with \(\operatorname{li}(b_*^2)/T(b_*)=8V/s_0^2\). Such a choice exists by continuity on \([\exp(m/3),\exp(m)]\), and \(\log b_*\sim m/2\). Choose an integer \(g\) within \(O(1)\) of \((2b_*+1)/s_0\) in the residue class modulo four making \(B=(g s_0-1)/2\) even. Define the model lower mass \(U_*=g^2 V\) and \(Y_*=T(B)-U_*\). The primitive progression scaled by \(g^2\) makes both \(Y_*\) and \(Y_*-U_*\) triangular. Also \(B-b_*=O(m^2)\) and

\[
U_*=\frac{8V}{s_0^2}\bigl(T(B)+1/8\bigr)
     =\operatorname{li}(B^2)+O(Bm^2).
\]

Here the error follows by differentiating \(T\) and the logarithmic integral on the short interval between \(B\) and \(b_*\). Axler's equation (1.3) then gives \(U_*-P(B)=o(B^2(\log B)^{-A})\) for each fixed \(A>0\). An actual upper prime can also be chosen with \(Y_*-P(p)=o(p^2(\log p)^{-A})\) simultaneously for each fixed \(A\). Take the first prime at or above the real \(p_*\) for which \(\operatorname{li}(p_*^2)=Y_*\). By Axler's equation (1.2), for every fixed \(K>0\) there is a prime in \([p_*,p_*+p_*/(\log p_*)^K]\) for all sufficiently large \(p_*\). Equation (1.3) and the derivative of the logarithmic integral then give the claimed error. This construction has exact algebraic identities for the model and agreement with the genuine sums to all fixed logarithmic orders. The constructed sums are approximate values of the genuine prefixes. [Axler, equations (1.2)–(1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

## Scope and exact controls

The earlier four-term argument excludes two square outer terms by Fermat's theorem. The present test applies even when only one outer term is square and uses the arithmetic of the actual lower prime sum. The companion verifier checks the explicit constants, the small genuine cutoffs in the proof, and both outside-square tests for the archived 13 overlaps. Of these, only \(Y=5\) has either outer term square. It has \(B=4,p=3,U=5\), so the outside values are 1 and 121 and the upper discriminant is 41. At 28 both outer terms are nonsquare. The archive does not exhibit a positive triangular sum \(P(p)-P(B)\) at a genuine overlap. The other branches of the original conjecture remain open. [Archived genuine overlaps](../auditoria_normas_a154587.json)

Lean 4.33.1 checks the primitive parametrization, the explicit identification of \(g\) as the gcd of the two observed roots, and the all-height exclusion for a lower prime sum with at most two distinct prime factors after normalization. The proof uses mathlib's Pythagorean classification and the earlier wheel bound on the genuine prime sum. A fresh module imports the compiled proof and applies the normalized theorem at \(Y=5\). The asymptotic estimates and the sharp example are written arguments. [Lean source](OneOuterSquare.lean) · [Build and axiom audit](OneOuterSquare.log) · [Independent import](OneOuterSquareAudit.lean) · [Import log](OneOuterSquareAudit.log)

Run from this repository with Python 3.10 or newer.

~~~text
python work/prime-nonprime-nov29/check_one_outer_square.py
~~~
