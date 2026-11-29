# A characterization of 28 by the last prime below a triangular nonprime prefix

Let \(B\ge4\) be a nonprime, let \(q\) be the last prime below \(B\), and suppose the genuine nonprime sum \(C(B)\) is triangular. Then
\[
                 q\mid C(B)\quad\Longleftrightarrow\quad B=9.
\]
In this case \(C(9)=28\) and \(q=7\). Also \(q\) never divides \(P(B)\) at any such \(B\). Consequently a second solution of the original three-sequence problem would have its common value **and** its lower prime sum both coprime to the last lower prime. No upper bound on the values is assumed. The case where both sums are coprime to this prime remains open.

## An entire interval of primes

Write \(Y=T(t)=C(B),\ U=P(B),\ h=B-t,\ J=B+t+1\). Thus \(2U=hJ\). One has \(2t\ge B\): if \(B=2m\), the even nonprimes \(4,6,\ldots,2m\) together with 1 contribute \(m(m+1)-1\ge T(m)\) for \(m\ge2\). If \(B=2m+1\) is odd and composite, \(m\ge4\), and the same lower bound is at least \(T(m+1)\).

For each prime \(r\) with \(t+1<r\le B\), one has all three conclusions
\[
       r\nmid T(t),\qquad r\nmid T(B),\qquad
       \bigl(r\mid P(B)\ \Longleftrightarrow\ 2r=J\bigr).
\]
Indeed \(r>h\) and \(r<J<3r\), so the only possible multiple of \(r\) in the factorization \(2U=hJ\) is \(J=2r\). Conversely \(J=2r\) gives \(U=hr\) and even shows \(r^2\nmid U\). The two triangular numerators have factors \(t,t+1<r\) and \(r<B,B+1<2r\) respectively. Thus among **all primes** from \(t+2\) to \(B\), there is at most one divisor of any of \(T(t),T(B),P(B)\), and its exact value is prescribed. The two arithmetic lemmas giving these conclusions were checked by Lean. [Lean source](PrimosNoFimDoIntervalo.lean)

For such \(r\), the least nonnegative \(i\) with \(T(i)\equiv Y\pmod r\) is exactly \(r-1-t\). The two roots modulo \(r\) are \(t\) and \(r-1-t\), by the factorization \(2(T(i)-T(t))=(i-t)(i+t+1)\). They satisfy \(0<r-1-t<t\) since \(r\le B\le2t\). The prime number theorem implies \(h\sim B/(2\log B)\), from \(hJ=2P(B)\), \(P(B)\sim B^2/(2\log B)\) and \(J\sim2B\). The strip therefore contains \((1+o(1))B/(2(\log B)^2)\) primes along any sequence of growing such cutoffs. The short-interval prime number theorem, or the cited effective Chebyshev estimates, justifies taking the difference of counts on this scale. [Axler, estimates for the Chebyshev function](https://math.colgate.edu/~integers/s52/s52.pdf)

## Why the last prime detects 28

For \(q\ge6{,}034{,}256\), effective inequalities give \(h>2(B-q)+1\). Hence \(q>J/2\) and \(q>t+1\), so \(q\) lies in the strip and cannot be the exceptional midpoint. This proves \(q\nmid YU\) for all such lower triangular cutoffs. The detailed constants follow from Axler's bound on the distance to the next prime and Dusart's bound on the Chebyshev function. [Detailed proof and constants](isolated_arithmetic_lower_prime.md) · [Axler, Theorem 4](https://math.colgate.edu/~integers/s52/s52.pdf) · [Dusart, Theorem 4.2](https://doi.org/10.1007/s11139-016-9839-4)

The first prime at or above that cutoff is 6,034,393. A direct Eratosthenes sieve starting from 1 checked every nonprime \(4\le B\le6{,}034{,}392\), maintaining \(q,P(B),C(B)\). It tested triangularity by an exact integer square root of \(8C(B)+1\). There were eleven triangular values; only \(C(9)\) was divisible by its last prime and none had \(q\mid P(B)\). This covers the entire last gap below the analytic threshold. [Verifier](check_terminal_prime_strip.py) · [All eleven small records](terminal_prime_strip.json)

As a further control, both prime-counting algorithms and complete factorizations of \(h,J,t,t+1,B,B+1\) were checked at the 20 recorded genuine lower triangular cutoffs with \(B\ge4\). In the largest example \(B=19{,}124{,}668{,}901{,}030\), \(t=18{,}804{,}014{,}192{,}964\), the strip contains **10,488,006,324 primes**, none dividing any of the three sums. No actual midpoint exception appeared in the 20 recorded cases. For the bare factor identity the exception is necessary: \(B=12,t=9,h=3,J=22\) gives \(hJ/2=33\) divisible by the midpoint 11. The genuine value \(P(12)\) is 28. [Original lower pairs](cobertura_36t.json) · [Factor and count records](terminal_prime_strip.json)

Run the following commands in this research directory to reproduce the finite checks.

~~~text
python isolated_arithmetic_checks.py
python check_terminal_prime_strip.py --primecount PATH_TO_PRIMECOUNT
~~~
