# Two constraints on the prime sum between the endpoints

At a coincidence write \(Y=P(p)=T(t)=C(B)\), \(U=P(B)\), where \(B\) is the nonprime endpoint and \(p\) the prime endpoint. The two outside terms in the progression

\[
 N_-=8(Y-U)+1,\qquad 8Y+1,\qquad 8(Y+U)+1,\qquad N_+=8(Y+2U)+1
\]

provide an arithmetic test independent of knowing the two middle square roots. In particular, \(Y-U\) is just the sum of primes in \((B,p]\). Both outside terms are positive at 28 and at every possible new coincidence, since the verified range and the prime-sum bounds give \(p>B\) in the remaining range. [Bounds on the endpoints](PrimitiveCofactor.md)

Let \(g=\gcd(2t+1,2B+1)\), \(x=(2t+1)/g,\ y=(2B+1)/g\). The normalized outside terms are

\[
 A=N_-/g^2=2x^2-y^2,\qquad D=N_+/g^2=2y^2-x^2.
\]

Here \(x,y\) are coprime and odd. The identities \(2A+D=3x^2,\ A+2D=3y^2\) imply that any common prime divisor of \(A,D\) would be 3. Modulo 3 both forms equal \(-x^2-y^2\), which is nonzero. Consequently \(\gcd(N_-,N_+)=g^2\), so \(g\) can be recovered using only the two sums. If \(\ell\) divides \(A\) or \(D\), both \(x,y\) are units at \(\ell\) and 2 is a square modulo \(\ell\). Every such prime is \(1\) or \(7\bmod8\). The gcd and the obstruction at a prime where 2 is a nonsquare are verified in Lean. [General norm theorem](NormasDoIntervaloPrimo.lean) · [The original prefix definitions and a complete check at 59](NormasDosPrefixosOficiais.lean)

Write \(A=d_1u^2,\ D=d_2v^2\) with \(d_1,d_2\) positive and squarefree. Then \(d_1,d_2\) are coprime and equal to 1 modulo 8. Also \(d=d_1d_2\equiv1\bmod24\), since \(AD\equiv1\bmod3\). If \(d=1\), the four displayed terms are four distinct squares in arithmetic progression, contradicting Fermat's theorem. The least remaining possibility is 73. [Van der Poorten's proof of Fermat's theorem](https://arxiv.org/abs/0712.3850)

## Which primes can occur together

For every \(\ell\mid d_1\) the number \(3d_2\) is a nonzero square modulo \(\ell\), because \(D\equiv3x^2\bmod\ell\). For \(\ell\mid d_2\), \(3d_1\) is a nonzero square modulo \(\ell\). These tests determine which assignments of the prime factors to \(d_1,d_2\) can work. For example, \(d\) cannot be the product of two distinct primes \(7\bmod24\). Those primes must occur together since both factors \(d_i\) are \(1\bmod8\). But 3 is a nonsquare at each of them.

The actual lower prime sum restricts both factors further. Put \(s=\operatorname{sf}(U)\), the positive squarefree part of \(U\), and \(V=U/g^2=(y^2-x^2)/8\). This is an integer as both roots are odd. We have \(\gcd(s,d)=1\). More precisely:

* At every odd \(q\mid V\), the two \(d_i\) are nonzero squares modulo \(q\). Indeed \(x^2\equiv y^2\not\equiv0\bmod q\), so both normalized forms are congruent to \(x^2\). This applies to every odd prime of odd valuation in \(P(B)\), including a prime that divides \(g\).
* At every \(\ell\mid d_1\), \(s\) is a nonzero square modulo \(\ell\). At every \(\ell\mid d_2\), \(-s\) is a nonzero square. In the first case \(8V\equiv x^2\bmod\ell\); in the second \(8V\equiv-y^2\bmod\ell\). The factor 8 is a square at \(\ell\) and \(V\) has squarefree part \(s\).

Thus for a prime \(7\bmod8\) dividing \(d\), the quadratic character of the known \(s\) decides on which side that prime must appear. For example, in class \(d=73\), every odd prime \(q\) at which 73 is a nonsquare must have even valuation in the true sum \(P(B)\). The allocation and the modulo-3 test also imply that \(3\mid P(B)\) in this class. The further size restriction when \(3\nmid P(B)\) is \(d\ge1921\). [Allocation, rank and the surviving class 73](QuadraticFieldsAtFourTerms.md)

## An elliptic-curve obstruction on the outside product

Put \(r=y/x\) and \(z=uv/x^2\). Then \(d z^2=(2-r^2)(2r^2-1)\), with \(1<r<\sqrt2\). This produces the rational point

\[
 (X,W)=(-2dr^2,\,2d^2 r z),\qquad W^2=X(X+d)(X+4d).
\]

It has infinite order. Indeed, at 5 and 11 all the possible \(d\)'s are units, and direct counting on the base curve gives 8 points over each field. The corresponding twists have 8 or 4 points at 5, and 8 or 16 at 11. Good reduction therefore excludes all odd torsion, using 11 also for the prime 5. The duplication formula has \(X(2Q)=((X(Q)^2-4d^2)/(2W(Q)))^2\). A point of order four could double only to \((0,0)\), since the other two roots are negative. This forces \(X(Q)=\pm2d\), where \(W(Q)^2\) equals \(36d^3\) or \(4d^3\); neither is a square when \(d>1\) is squarefree. All remaining torsion points have ordinate zero, while \(W>0\).

Translating \(X\) by \(d\) gives the curve \(w^2=v(v-d)(v+3d)\) associated with the \(\pi/3\)-congruent number problem. In Yoshida's convention it is \(E_{-d}\). For \(d\equiv1\bmod24,\ d>1\), its positive rank requires equality of the numbers of integer representations of \(d\) by the two forms

\[
 i^2+12j^2+15k^2+12jk,\qquad 3i^2+4j^2+13k^2+4jk.
\]

The required implication is unconditional. Indeed, Yoshida's central-value formula and the analytic-rank-zero theorem imply vanishing of the central value. The sign of this curve's functional equation is \(+1\) in this residue class, so its analytic rank is at least two. The point above proves algebraic rank at least one. [Yoshida I, Table 3](https://www.jstage.jst.go.jp/article/kyushujm/55/2/55_2_387/_pdf) · [Yoshida II, Theorems 2.1 and 3.2–3.3](https://www.jstage.jst.go.jp/article/kyushujm/56/1/56_1_147/_pdf) · [The two forms in the \(\pi/3\) convention](https://publi.math.unideb.hu/paper/1480/download/10_5486_PMD_2010_4619.pdf)

Through 45,000 there are 923 positive squarefree \(d\equiv1\bmod24\) supported on primes \(1,7\bmod8\), including 1. Of these, 701 allow at least one allocation, 189 give equal representation counts and **181** pass both checks. The entry for 1 is rejected separately by Fermat's theorem and also has unequal counts. These counts concern possible values of \(d\); they do not count prime endpoints. [All 923 rows](yoshida_45000.json) · [Reproduction script](yoshida_intervalo.py)

Three examples distinguish the restrictions.

* At 28 we have \(p=11,\ B=9,\ U=17\), hence \(N_-=89,\ N_+=497=7\cdot71\) and \(d=44233\). Both forms have 160 representations.
* At the genuine prime \(p=61\), \(Y=501,\ B=36,\ U=160\). The outside terms 2729 and 6569 are prime. They pass the allocation and the lower-sum residue restrictions. But their product \(17\,926\,801\) has **4560** representations by the first form and **4368** by the second. This excludes the endpoint by the rank test.
* The integer \(d=2329=17\cdot137\) gives 64 representations by each form, and the curve has the infinite-order point \((-5202,247962)\). An allocation is impossible: since 3 is a nonsquare at both primes, the primes must be separated, but \(137\equiv1\bmod17\). Thus even positive algebraic rank leaves a genuine additional arithmetic condition on \(d\).

## Reproducing the counts

Run the following from this directory. It enumerates signed integer triples in the two original forms, checks a count after completing the squares, and checks the divisor formula below.

~~~sh
python yoshida_intervalo.py --verify-all --output regenerated.json
~~~

For the divisor check set \(n=d-12k^2>0\) and write \(R(n)\) for the number of representations \(n=a^2+3b^2\). Here \(n\equiv1\bmod3\) and is odd. Then \(R(n)=2\sum_{m\mid n}\chi_{-3}(m)\). Indeed the Eisenstein integers are Euclidean; splitting the prime powers of \(n\) and choosing a unit gives \(6\sum_{m\mid n}\chi_{-3}(m)\) elements of norm \(n\). Modulo 2 these elements are units of \(\mathbb F_4\); multiplication by a cube root of unity cycles all three nonzero residues. Exactly one of these residues lies in \(\mathbb Z[\sqrt{-3}]\), yielding the factor 2.

Completing the two original forms gives \(i^2+3(2j+k)^2+12k^2\) and \(3i^2+(2j+k)^2+12k^2\). For either parity of \(k\), \(n\) is 1 or 5 modulo 8, so in \(a^2+3b^2=n\) the coefficient-3 variable \(b\) must be even and \(a\) odd. The first form counts exactly the slices with even \(k\), the second those with odd \(k\). Each slice has \(R(d-12k^2)\) points. This proves the independent divisor count.
