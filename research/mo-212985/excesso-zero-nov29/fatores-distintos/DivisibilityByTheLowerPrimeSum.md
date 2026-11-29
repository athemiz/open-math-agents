# Five distinct prime divisors when the lower prime sum divides the gap from 28

Write \(P(x)\) for the sum of the primes through \(x\), \(T(t)=t(t+1)/2\), and \(C(B)=T(B)-P(B)\). Consider an actual coincidence \(Y=P(p)=C(B)=T(t)\), where \(p\) is prime and \(B\) is the last nonprime summand. Set \(U=P(B)\), \(h=B-t\), and \(J=B+t+1\).

**If \(Y\ne28\) and \(U\mid P(p)-28\), then \(\gcd(h,J)=15\) and \(U\) has at least five distinct prime divisors, including 3 and 5.** Thus 28 is the only coincidence at which the genuine lower prime sum divides the gap from 28 and has at most four distinct prime divisors. This includes semiprimes of arbitrary height. At 28, \(U=17\) divides the zero difference. [Original problem](https://mathoverflow.net/questions/212985) · [Continuous coverage of small cutoffs](../../ContinuousCoverage36200.md)

## Descent from the exact residue

The lower equality gives \(hJ=2U\), and \(8Y+1=(J-h)^2\). Therefore the assumed divisibility yields
\[
 h^2+J^2-225=n hJ,\qquad n=4\frac{P(p)-28}{U}+2\equiv2\pmod4.
\]
Put \(g=\gcd(h,J)\). Then \(g^2\mid225\), so \(g\in\{1,3,5,15\}\). For \(x=h/g\), \(y=J/g\) and \(s=15/g\) we have
\[
 x^2+y^2-s^2=nxy,\qquad 0<x<y,\quad \gcd(x,y)=1.
\]
The endpoints have opposite parity, since \(h+J=2B+1\) and \(g\) is odd. When \(x>s\), replace \((x,y)\) by \((nx-y,x)\). The new first coordinate \((x^2-s^2)/y\) lies strictly between zero and \(x\). The substitution preserves the equation, coprimality, and opposite parity. Thus it stops at \(x\le s\).

If \(s>1\), the endpoint \(x=s\) would imply \(y=ns\), contrary to coprimality. Hence the final pair satisfies \(1\le x<s\), \(x\le y\), and \(y\mid s^2-x^2\). Enumerating those bounded seeds gives the following complete list of allowed \(n\ge2\) with \(n\equiv2\pmod4\).

| \(s\) | Possible \(n\) |
| --- | --- |
| 3 | 2 |
| 5 | 2, 10 |
| 15 | 2, 110 |

The table can be checked by taking each \(1\le x<s\) and each positive divisor \(y\ge x\) of \(s^2-x^2\), keeping coprime pairs of opposite parity, and testing \((x^2+y^2-s^2)/(xy)\) for the two requirements on \(n\).

In the range of a possible second coincidence, continuous coverage gives \(B>36.2\cdot10^{12}\), so \(w=\log B>31\). The explicit prime-sum inequalities give \(w-0.52<T(B)/U<w\) and \(U>B^2/(2w)\). In particular \(112/U<1\) and
\[
 n=4T(B)/U-2-112/U>4(31-0.52)-3>118.
\]
Thus \(n\ge122\), which forces \(s=1\) and \(g=15\). In this case the descent ends at \((1,n)\). Reversing its steps shows that the original normalized pair is \((F_k,F_{k+1})\), where
\[
 F_0=0,\quad F_1=1,\quad F_{j+1}=nF_j-F_{j-1}.
\]
Both terms are larger than \(n\). In fact \(J\le2B\) gives \(h/15>B/(30w)\), and \(B/(30w)>4w>n\) for \(w>31\). The middle inequality follows already from \(e^w>w^5/120\) and \(w^3>14{,}400\). Therefore \(k\ge3\). [Explicit prime-sum inequalities used here](../sinal-exato/PotenciaPrimaInferior.md) · [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

## Odd-index terms have a prime divisor above 5

The identity \(F_{a+b}=F_aF_{b+1}-F_{a-1}F_b\) follows from the recurrence and gives \(F_a\mid F_j\) when \(a\mid j\). For an odd \(j\ge3\), any factor 3 of \(F_j\) requires \(3\mid j\). Indeed for \(n\equiv0\pmod3\) the odd terms alternate between \(1\) and \(-1\). For \(n\equiv\pm1\pmod3\) the zeros are precisely the indices divisible by 3, by the period-six recurrence at \(n=1\) and \(F_j(-n)=(-1)^{j-1}F_j(n)\).

Suppose \(F_j\) has only the primes 3 and 5 and is divisible by 3. Then \(F_3=n^2-1=(n-1)(n+1)\) divides it. The two factors are coprime odd integers greater than one. Since \(n\equiv2\pmod4\), they must be \(n-1=5^b\) and \(n+1=3^a\) with \(a\) odd. Reduction modulo 8 makes \(b\) even, because \(3^a\equiv3\pmod8\) and \(5^b+2\equiv7\pmod8\) if \(b\) is odd. The equation \((5^{b/2})^2+2=3^a\) has only \(5^{b/2}=5,a=3\) in the relevant range \(a>1\), by Nagell's theorem. It would give \(n=26\), contrary to \(n\ge122\). [Sury, proof of Nagell's theorem for \(X^2+2=Y^a\)](https://www.isibang.ac.in/~sury/x2%2B2%3Dy%5En.pdf)

It remains to exclude a pure power of 5. If \(n\equiv0\pmod5\), no odd-index term is divisible by 5. If \(n\equiv\pm1\pmod5\), divisibility requires \(3\mid j\), and \(F_3\) has the two coprime factors above. If \(n\equiv\pm2\pmod5\), then \(F_j(2)=j\) and the sign formula imply \(5\mid j\). Consequently \(F_5=n^4-3n^2+1\) divides \(F_j\). At \(n\equiv\pm2\pmod5\) this polynomial is \(5\pmod{25}\), by substitution of \(\pm2+5r\), and it is greater than 5. It cannot divide a pure power of 5. Since \(n\) is even, the odd-index terms are odd. This proves the claimed prime divisor above 5 for each odd index \(j\ge3\).

## The even-index endpoint has two more distinct primes above 5

Let the even index be \(j=2^e m\) with \(m\) odd and \(e\ge1\). Define \(L_i=\alpha^i+\alpha^{-i}\), where \(\alpha=(n+\sqrt{n^2-4})/2\). These are integers by \(L_0=2,L_1=n,L_{i+1}=nL_i-L_{i-1}\). The identities
\[
 F_{2i}=F_i L_i,\qquad L_i^2-(n^2-4)F_i^2=4
\]
follow from \(F_i=(\alpha^i-\alpha^{-i})/(\alpha-\alpha^{-1})\). They show that each doubling introduces a factor coprime to the previous factor at every odd prime. Also \(L_i\equiv2\pmod4\) for all \(i\), since \(n\equiv2\pmod4\).

For odd \(i\ge3\), \(L_i\) has a prime divisor above 5. For \(\ell=3,5\), \(\ell\mid L_i\) requires \(\ell\mid n\), since the recurrence at \(n=\pm1\) takes only the values \(\pm1,\pm2\), and at \(n=\pm2\) it gives \(2(\pm1)^i\). If \(\ell\mid n\), then
\[
 v_\ell(L_i)=v_\ell(n)+v_\ell(i).
\]
For this calculation work in \(\mathbb Z[\alpha]\) and put \(z=-\alpha^2\). We have \(z-1=-\alpha n\) and \(z^i-1=-\alpha^i L_i\) for odd \(i\). Raising a unit of the form \(1+\ell^a u\), with \(a\ge1\) and \(u\) invertible modulo \(\ell\), to a power coprime to \(\ell\) preserves the exact exponent \(a\) in its difference from 1. Raising to \(\ell\) increases that exponent by one. Both assertions follow from the binomial theorem since \(\ell\) is odd. The ring is free over \(\mathbb Z\) with basis \(1,\alpha\), so this divisibility agrees with integer divisibility for \(L_i\). If all prime divisors of \(L_i\) were at most 5, the valuations and \(L_i\equiv2\pmod4\) would give \(L_i\le ni\). This contradicts \(L_i>(n-1)^i>ni\) for \(n\ge122\), \(i\ge3\).

If \(m\ge3\), the even endpoint contains \(F_mL_m\), so the odd-index theorem and the preceding paragraph yield two distinct primes above 5 dividing it. The case \(m=1\) requires examination of the first companion factors \(L_1,L_2,L_4,\ldots\). Since the even endpoint exceeds \(F_2=n\), here \(e\ge2\). Each \(L_{2^r}\) for \(r\ge1\) has a prime above 5. Indeed \(L_{2i}=L_i^2-2\), which is divisible by neither 3 nor 5 if \(i\) is a power of 2 with \(i\ge2\). Modulo 3, \(L_2=n^2-2\) is nonzero for any \(n\) and the map \(u\mapsto u^2-2\) preserves nonzero residues. Modulo 5, \(u^2-2\) is never zero. Together with \(L_{2^r}\equiv2\pmod4\) and \(L_{2^r}>2\), this proves the claim for every \(r\ge1\), including \(L_2\). Thus if \(e\ge3\), both \(L_2\) and \(L_4\) contribute distinct odd primes above 5.

For the sole remaining even index \(j=4\), the pair is \((F_3,F_4)\) or \((F_4,F_5)\), so \(2B+1=15(F_k+F_{k+1})<30F_5<30n^4\). But \(B>15(4\log B)^4>15n^4\) in the relevant range. The first inequality follows from the increase of \(e^w/w^4\) for \(w>4\) and \(e^{31}>31^{13}/13!>15(4\cdot31)^4\). This rules out those two pairs.

The two odd primes above 5 in the even endpoint are distinct from the prime above 5 in the odd endpoint, since consecutive terms are coprime. Finally \(225\mid U\) because \(g=15\). Thus 3, 5 and at least three other distinct primes divide \(U\). The result applies to an isolated hypothetical coincidence and leaves open the case where the gap from 28 is not divisible by \(U\), as well as the case with five or more distinct factors.
