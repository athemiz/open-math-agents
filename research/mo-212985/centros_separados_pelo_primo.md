# Changing the separation to the terminal prime

Write \(p\) for an odd prime and \(0<x<y<p\). Two positive integers have the same rational square class exactly when their product is a square.

For \(0<x<y<p/2\), the classes of \(x(p-x)\) and \(y(p-y)\) are distinct. If their product were square, \(x(p-y)=g u^2\) and \(y(p-x)=g v^2\) with \(g\) their gcd and \(v>u>0\). Neither \(g,u,v\) is divisible by \(p\). Subtracting gives \(p\mid(v-u)(v+u)\). Cauchy–Schwarz gives
\[
 u+v\le\sqrt{x(p-y)}+\sqrt{y(p-x)}\le p.
\]
Equality in the last step requires \(x=p-y\), excluded by \(x+y<p\). Hence both nonzero factors are smaller than \(p\), impossible.

The same separation applies to \(x(p+x)\) and \(y(p+y)\) when \(0<x<y\le b+1,\ p>5b,\ b\ge23\). The crossed products \(x(p+y),y(p+x)\) again differ by \(p(y-x)\) and avoid \(p\). This time we use
\[
 (u+v)^2\le4(b+1)(p+b+1)<p^2 .
\]
At \(p=5b+1\) the difference is \(b^2-22b-7>0\) and increases with \(p\). None of these individual classes is trivial: if \(x(p+x)\) were square then \(\gcd(x,p+x)=1\) would give \(x=r^2,\ p+x=s^2\). Thus \(s-r=1,\ s+r=p,\ x=((p-1)/2)^2>b+1\).

For a hypothetical second common value let \(Y=T(t)=C(b)=P(p),\ U=P(b),\ V=C(p)\). Four of the associated factors are
\[
 A=t(p-t),\quad B=(t+1)(p+t+1),\quad C=b(p-b),\quad D=(b+1)(p+b+1).
\]
They satisfy \(AB=4YV,\ CD=4(Y+U)(V-U)\). Regardless of \(p+1\), \(A\) and \(C\) have different square classes, and \(B,D\) have independent positive classes. For \(p\equiv3\bmod4\), \(A\) and \(C\) have quadratic character \(-1\) at \(p\), whereas \(B,D\) have character \(+1\). In this case \(A,B,D\) are independent in \(\mathbb Q^\times/\mathbb Q^{\times2}\). Adding \(p\) is independent as well, since it divides none of these numbers. When \(p\equiv3,5\bmod8\), 2 is a nonresidue and \(B,D\) both have character \(+1\), so deleting the valuations at 2 still leaves \(B,D\) nontrivial and distinct.

This uses the separations of the sign choices at the two outer roots. It is a different pair of products from \(|\alpha_i|(p+1-\alpha_i)\); their square-class distinctions in the published result for \(M\le79\) do not alone imply these ones. Distinction of \(A,C\) and of \(B,D\) does not prove \(AB\) and \(CD\) distinct. An additional relation among all four could persist.

## A primitive sum of two squares from a prefix product

For \(i,j\in\{t,b\}\) put \(J=i+j+1\), \(X=i(p+j+1)\), \(Z=(j+1)(p-i)\). A putative equality between the positive square classes of \(i(p-i)\) and \((j+1)(p+j+1)\) makes \(XZ\) square. The gcd of \(X,Z\) is exactly
\[
 g=\gcd(i,J)\gcd(p-i,J)=\gcd(i(p-i),J).
\]
To verify the first equality prime by prime, a common prime can occur only across \(i,j+1\) or across \(p+j+1,p-i\): the other two pairings have gcd one. A prime cannot occur across both, since it would divide \(i,p-i\). Its valuation is consequently the minimum of the valuations in its unique pair. The gcds in the first formula are coprime. Writing \(X=g u^2,\ Z=g v^2\) gives
\[
 u^2+v^2=p\,J/g,\qquad \gcd(u,v)=1 .
\]
Thus \(p\equiv1\bmod4\), \(v_2(J/g)\le1\), and **every** prime power \(\ell^e\Vert J\) with \(\ell\equiv3\bmod4\) must divide \(i(p-i)\). A prime of that residue cannot divide a primitive sum of two squares even to even exponent.

In particular, if the actual prefix product \(YV\) is square, the entire part of \(2t+1\) supported on primes \(3\bmod4\) divides \(2p+1\). In the same way a square \((Y+U)(V-U)\) forces this divisibility for \(2b+1\). Indeed in the same-index case \(g=\gcd(2i+1,2p+1)\). These conditions concern the actual prefix products and are unconditional in the size of \(p\).

If both crossed equalities \(A\sim D,\ C\sim B\) hold, every odd prime power \(\ell^e\Vert b+t+1\) with \(\ell\equiv3\bmod4\) must divide \(p+1\) or \(2p+1\). For each orientation \(i\in\{t,b\}\) the primitive condition makes \(i=0\) or \(p\) modulo \(\ell^e\), since \(\ell\nmid p\). The sum \(t+b=-1\bmod\ell^e\) excludes the two zero choices and gives the stated alternatives.

## Two genuine adjacent prime prefixes

There is also a consequence using only genuine prefixes. Write \(Y'=P(p-1)=Y-p\), \(V=C(p)=C(p-1)\). At a second solution \(p\nmid Y\) and \(0<Y'<Y<(p+1)^2/4\). Thus \(\gcd(Y,Y')=1\). If \(YY'\) were square, both factors would be squares differing by the prime \(p\). Their positive square roots would have difference 1 and sum \(p\), giving the excluded value \(Y=(p+1)^2/4\). Hence \(YV\) and \(Y'V\) are distinct square classes at *every* second solution. For \(p\equiv3\bmod4\), both have character \(-1\) at \(p\), since \(Y'\equiv Y,\ V\equiv-Y\bmod p\), so they are independent positive classes. The square class of \(T(p)\), of valuation one at \(p\), is independent of both. These estimates involve only the two adjacent actual prime prefix sums and their shared actual nonprime prefix.
