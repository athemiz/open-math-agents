# The adjacent lower moduli and the last prime of an interval

Write \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\text{ prime}}q\), and \(C(B)=T(B)-P(B)\). Let \(B\) be the last nonprime in a lower prefix and \(p>B\) a prime. Set

\[
N=B(B+1),\qquad S=P(p)-P(B),\qquad R=P(p-1)-P(B)=S-p.
\]

Thus \(R\) is the actual interval sum with the last prime deleted. At a triple \(P(p)=C(B)=T(t)\), put \(h=B-t\). Necessarily

\[
 S=2T(t)-T(B),\qquad (2t+1)^2=4S+1+2N.
\tag{1}
\]

## A local obstruction using the actual preceding interval

For **every** divisor \(n\) of \(\gcd(2N,4R)\), the integer \(4p+1\) must be a square modulo \(n\). Indeed (1) gives \((2t+1)^2-(4p+1)=2N+4R\). The criterion for a prime power \(\ell^e\) is explicit. Write \(v=v_\ell(4p+1)\). If \(e\le v\), the residue is zero. If \(e>v\), then \(v\) must be even and \((4p+1)/\ell^v\) must be the square of a unit modulo \(\ell^{e-v}\). For odd \(\ell\) the last condition is equivalent to being a square modulo \(\ell\), by successive Hensel lifts. For \(\ell=2\) the required unit residue is 1 modulo \(2^{\min(e-v,3)}\). These tests also apply directly to the full square condition for \(4S+1\) modulo \(2N\).

In particular consider the odd parts of \(\gcd(N,R,p+1)\) and \(\gcd(N,R,p-1)\). They must be supported as follows.

| Divisor of the first interval sum \(R\) | Required discriminant | Admissible odd prime powers |
|---|---:|---|
| Divides \(N\) and \(p+1\) | \(-3\) | Primes \(1\pmod3\) at any exponent, and \(3\) only to exponent one |
| Divides \(N\) and \(p-1\) | \(5\) | Primes \(\pm1\pmod5\) at any exponent, and \(5\) only to exponent one |

Indeed \(4p+1\) reduces to \(-3\) or \(5\) on the indicated modulus. For the first row, at any odd prime other than 3, \(-3\) is a square exactly when \(X^2+X+1=0\) has a root, or equivalently when a nontrivial cube root of unity exists modulo the prime. The second row follows by quadratic reciprocity for 5. Each ramified prime in the table has valuation one in the displayed discriminant, so its square is forbidden as a modulus. These statements classify the admissible local moduli. A forbidden prime or prime power in either gcd excludes a triple at the actual endpoints regardless of the height.

## How large primary factors can occur in the two adjacent moduli

At a triple, let \(q\) be an odd prime power dividing \(\gcd(B,S)\), and let \(r\) be an odd prime power dividing \(\gcd(B+1,S)\). Then

\[
 qr\text{ divides one of }h,\ t,\ t+1,\ B+t+1,
 \qquad qr\le B+t+1\le2B.
\tag{2}
\]

To see this, for an odd modulus dividing \(B\) the residue of \(S\) is \(h(h-1)\), and for one dividing \(B+1\) it is \(h(h+1)\). A prime power divides one of the two consecutive factors. Because \(q,r\) are coprime, the choices \((h,h)\), \((h,h+1)\), and \((h-1,h)\) put their product in \(h\), \(t\), and \(t+1\), respectively. For the last choice, both \(2B-(h-1)\) and \(2(B+1)-(h+1)\) equal \(B+t+1\), so their product of coprime divisors divides that integer. In particular two odd primary factors greater than \(\sqrt{2B}\) from opposite endpoints cannot both occur in the actual sum \(S\).

There is a separate restriction on the product \(SR\). Suppose \(\log t\ge28\). If \(q\mid B\) and \(r\mid B+1\) are prime powers, possibly powers of two, and \(qr\ge T(B)\), then

\[
 qr\nmid S(S-p).
\tag{3}
\]

In particular (3) rules out divisibility by \(B(B+1)\) when the adjacent endpoints are both prime powers. More generally it applies when the product of the two cofactors \((B/q)((B+1)/r)\) is at most 2.

Here are the size details. For \(w=\log B\ge28\), Axler's upper bound gives \(2P(B)/B^2<1/w+0.6/w^2<0.04\). The lower-prefix identity gives \(t^2=B^2-2P(B)+h\), so \(0<h<0.03B\). Also \(h\ge2\), since \(h=1\) would give \(P(B)=B\), whereas Axler gives \(P(B)>B^2/(2w)>B\). Put \(L=\log t\), \(w_p=\log p\). The lower bound on \(P(p)\) yields \(w_p-L<\tfrac12\log w_p+1/(2t)\), so \(w_p<2L\) and \(p<2B\sqrt w\). The upper bound on \(P(p)\) gives \(p>5t>B+1\). Thus \(0<R<S<T(B)\), since \(R/B^2>1/2-0.04-2\sqrt w/e^w>0.45\). The last estimate uses \(2\sqrt w/e^w<0.01\) for \(w\ge28\). [Axler, Theorems 1.1–1.2](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf)

The product hypothesis on \(q,r\) implies \(q\ge B/2\), \(r\ge(B+1)/2\), so both are greater than \(2(h+1)\). Neither can divide \(S\). The odd case follows from the two consecutive-factor congruences just proved. For a power \(2^a\) dividing \(N\), the congruence is \(S\equiv h(h\pm1)-T(B)\pmod{2^a}\), with the sign chosen by the endpoint containing the power. The even member of \(h,h\pm1\) is positive and below \(2^{a-1}\), so its valuation is less than \(a-1\), whereas \(v_2(T(B))\ge a-1\). Thus \(2^a\) cannot divide \(S\) either. Since \(\gcd(S,R)\mid p\) and \(p>B+1\), every primary factor of \(N\) dividing \(SR\) belongs wholly to one of the two sums. Divisibility by \(qr\) would force both powers into \(R<T(B)\le qr\), a contradiction. The continuous uniqueness range puts every second triple in the stated logarithmic range. [Continuous coverage](ContinuousCoverage.md)

If each endpoint \(B,B+1\) divides one of \(S,R\) as a whole, the two assignments must instead be different, since both sums lie strictly between 0 and \(N\). Under the same size hypotheses all four quotients \(S/B,S/(B+1),R/B,R/(B+1)\) lie between \(B/3\) and \(2B/3\). Writing \(p=Ba-(B+1)b\), or \(p=(B+1)a-Bb\) in the opposite assignment, shows that \(p\) has distance greater than \(B/3\) from any multiple of either \(B\) or \(B+1\). Thus when \(p\equiv\pm1\) modulo either endpoint, some endpoint must divide neither of the actual adjacent interval sums.

## A cofactor bound without a restriction on the factorization of the endpoints

Let \(n=N/d\) be any divisor of \(N\) satisfying \(n\mid SR\). Put \(g_0=\gcd(n,S)\) and \(g_1=\gcd(n,R)\). Since \(\gcd(S,R)\mid p\) and \(p>B+1\), the two gcds are coprime and \(g_0g_1=n\). With \(U=P(B)\), the two positive deficits from half-integers are exactly

\[
\frac{d g_0}{2}-\frac{R}{g_1}=\frac{d g_0(2U+p)}{N},\qquad
\frac{d g_1}{2}-\frac{S}{g_0}=\frac{d g_1\,2U}{N}.
\]

Each is at least \(1/2\), since the quotient subtracted on the left is an integer. If \(dg_i\) is even, the corresponding deficit is at least 1. Thus

\[
d g_0\ge\frac{N}{2(2U+p)},\qquad d g_1\ge\frac{N}{4U},
\tag{4}
\]

with the right-hand side doubled in the relevant even case. The size bounds above imply \((2U+p)/N<1.04/w\) for \(w=\log B\ge28\), since \(2U/N<1/w+0.6/w^2\) and \(wp/N<2w^{3/2}/e^w\le240/w^{7/2}<0.01\). Therefore both \(dg_i>(25/52)\log B\), with \(25/26\) in the even cases. For every fixed removal cofactor \(d\) and fixed one of the two gcds, this gives an explicit upper height for the class with \(n\mid SR\). In particular complete endpoint divisibility \(N\mid S(S-p)\) at a second triple forces both gcds to be at least 15, and at least 30 for whichever gcd is even. The size floor \(\log B>31\) follows from the same coverage, since \(B>t>3\cdot10^{13}>e^{31}\).

## Genuine controls and the scope of the square screen

There is a genuine prime/nonprime overlap with \(B=414\), \(p=967\), \(Y=71,208\), \(P(B)=14,697\), and \(S=56,511\). It passes the square test at the full modulus \(2B(B+1)=343,620\), since \(28,475^2\equiv226,045=4S+1\pmod{343,620}\). But \(8Y+1=569,665\) lies strictly between \(754^2\) and \(755^2\). The modular test rejects ten of the thirteen recorded prime/nonprime overlaps. The passing values are \(5,28,71,208\). The classification uses the already recorded exact large prime sums, with an independent sieve for the displayed example. [Recorded overlap sums](auditoria_normas_a154587.json)

At the canonical cuts for \(t=107\), the two observed endpoints are \(B=121,p=241=2B-1\). They satisfy \(C(B-1)<T(t-1)\) and \(P(p)<T(t+1)\). The actual interval sum is \(S=4,237\), and \(3,627^2\equiv4S+1\pmod{2B(B+1)}\). The excesses are 10 and 52. Thus even the full square screen together with these two narrow inequalities and \(B\mid p+1\) can leave a false candidate. The exact congruence with the particular root \(2t+1\) is a different, stronger condition. [Exact pivot test](ExactPivotCut.md)

The independent sieve also verifies examples where the preceding-interval test does reject genuinely occurring canonical cuts. At \((t,B,p)=(23,27,43)\) it rejects at 3 in the \(p-1\) row, and at \((949,1030,2609)\) it rejects at 5 in the \(p+1\) row. The ramification cutoffs are witnessed at \((1645,1775,4651)\) modulo 25 and \((2076,2232,5939)\) modulo 9. The unrestricted existence question at arbitrary height remains open. [Verifier](cross248_controls.py) and [data](cross248_controls.json)

```text
python work/cross248_controls.py --record outputs/auditoria_normas_a154587.json --out work/cross248_controls.json
```
