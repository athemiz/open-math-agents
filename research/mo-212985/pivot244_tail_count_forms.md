# A quadratic inequality for the two tails at the triangular index

Let \(T(t)=t(t+1)/2\), \(P(x)=\sum_{r\le x,\ r\text{ prime}}r\), and \(C(x)=T(x)-P(x)\) at integer cuts. Consider \(C(B)=T(t)=P(p)\) with a nonprime endpoint \(B\) and a prime endpoint \(p\). Write

\[
L=\log t,\quad d=B-t,\quad a=\pi(t),\quad h=d-\pi(B)+a,\quad k=\pi(p)-a,\quad J=a+k.
\]

Here \(h\) counts the nonprimes in \((t,B]\) and \(k\) counts the primes in \((t,p]\). Their actual sums are \(P(t)\) and \(C(t)\), respectively. Both counts are positive for \(t\ge2\). The two quadratic expressions are

\[
E_0=2th-J^2,\qquad E=2th-(k+2h)^2.
\]

For every such coincidence with \(L\ge28\), both quadratic expressions are strictly positive. More precisely,

\[
\frac{9t^2}{200L^2}<E_0<E,
\qquad E_0<\left(\frac12\log L-\frac{99}{100}\right)\frac{t^2}{L^2},
\qquad E<\left(\frac12\log L-\frac{64}{100}\right)\frac{t^2}{L^2}.
\tag{1}
\]

Consequently, the reduced denominators of \(J^2/(2th)\) and \((k+2h)^2/(2th)\) exceed \(L/(\tfrac12\log L-0.99)\) and \(L/(\tfrac12\log L-0.64)\), respectively. In particular they are at least 42 and 28 for \(L\ge28\), and at least 43 and 29 for \(L\ge31\). The continuous coverage already goes beyond \(T(3\cdot10^{13})>T(e^{31})\), so every second coincidence falls in the latter range. If \(h\mid t\) and \(h\mid k\), the positive integer \(2(t/h)-(k/h+2)^2\) is asymptotic to \(2\log L\). The known coincidence has \(t=7,B=9,p=11\), \((h,k)=(2,1)\), and \(E_0=E=3\), so both reduced denominators there equal 28. [Continuous coverage](ContinuousCoverage.md)

The stronger simultaneous constraint is on the least common denominator \(D_{\mathrm{joint}}\) of the two squared ratios. Let \(W=k+2h\) and \(\delta=J-W=a-2h\). Since \(\gcd(J,W)\mid\delta\),

\[
D_{\mathrm{joint}}=\frac{2th}{\gcd(2th,J^2,W^2)}\ge\frac{2th}{\delta^2}>\frac{27}{20}L^3\quad(L\ge28).
\tag{2a}
\]

The effective bound follows from \(2h/t>1/L\) and \(0<\delta/t<0.86/L^2\), proved below. Asymptotically the bound on the right is \((16/9+o(1))L^3\). At least one individual denominator is therefore \((4/3+o(1))L^{3/2}\) or larger, and at least 201 in every second coincidence. The reduced denominator of the unsquared ratio \(W/J\) is at least \(J/\delta>(9/8)L^{3/2}\), using \(J/t>1/\sqrt{1.062L}\) from (5). This is at least 195 for every second coincidence.

## Explicit inequalities

Define \(V(x)=2P(x)/x^2\) and \(z=1/\log x\). For \(\log x\ge28\), the cited bounds give

\[
\begin{split}
z+\tfrac12z^2+\tfrac12z^3 &< V(x)< z+\tfrac12z^2+\tfrac12z^3+1.325z^4< z+0.52z^2,\\
z+z^2+2z^3 &<\pi(x)/x<z+z^2+2.334z^3.
\end{split}
\tag{2}
\]

These bounds have thresholds below \(e^{28}\). All decimals in the explicit proof are exact rational numbers. The bounds for the prime sum come from Axler's Theorems 1.1 and 1.2. The bounds for the prime count come from Dusart's Theorem 6.9, (6.7). [Axler](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf) and [Dusart](https://arxiv.org/pdf/1002.0442#page=9)

**Lower tail.** The exact identity \(t^2=B^2(1-V(B))+(B-t)\) implies

\[
 B/t<(1-1/L-0.6/L^2)^{-1/2}<1+0.55/L.
\]

For the last comparison, the coefficient of \(z\) in \((1+0.55z)^2(1-z-0.6z^2)-1\) is \(0.1\), and the remaining coefficients are \(-1.3975,-0.9625,-0.1815\). Substituting \(z\le1/28\) after dividing by \(z\) proves positivity. For \(r=\pi(B)-\pi(t)\), (2) then gives

\[
 0\le r/t<0.55/L^2+0.884/L^3+0.55\cdot2.334/L^4<0.585/L^2.
\]

Let \(A_N\) be the sum of the offsets from \(t\) of the \(h\) actual nonprimes in \((t,B]\). The \(i\)-th offset lies between \(i\) and \(i+r\), because the only omissions are the \(r\) actual primes. Hence \(T(h)\le A_N\le T(h)+hr\), and the exact sum is \(P(t)=th+A_N\). In particular \(h/t<P(t)/t^2<0.52/L\). The upper bound on \(A_N\) now yields

\[
\frac{2h}{t}>\frac1L+\frac{0.2296-0.1084/L-0.52L/t}{L^2}>
\frac1L+\frac{0.225}{L^2},
\]

where \(L/t\le120/L^4\) follows from \(e^L\ge L^5/5!\). In the other direction, \(A_N\ge T(h)\) and the bound just obtained give

\[
\frac{2h}{t}<V(t)-(h/t)^2<\frac1L+\frac{0.25+0.5/L+1.325/L^2}{L^2}<\frac1L+\frac{0.27}{L^2}.
\tag{3}
\]

In particular \(\delta=a-2h>0\), and \(\delta/t<(0.775+2.334/L)/L^2<0.86/L^2\).

**Upper tail.** Since \(P(t)<T(t)\), the prime \(p\) is greater than \(t\). Set \(w=\log p\). The exact identity \((p/t)^2 V(p)=1+1/t\) and (2) imply

\[
 \frac12\log L-\frac{0.26}{L}<w-L<\frac12\log w+\frac1{2t}.
\tag{4}
\]

The left inequality follows from \(wV(p)<1+0.52/w\), \(w>L\), and \(\log(1+x)<x\) for \(x>0\). It implies \(w>L+1.6\), since \(\log28>13/4\). For the right inequality use \(wV(p)>1\). It first gives \(w<2L\), since \(w/2>\tfrac12\log w+1/(2t)\) for \(w\ge2L\). Thus \(w<L+\tfrac12\log L+0.4<1.08L\). Feeding this last comparison back into (4) gives \(w<L+\eta\), where \(\eta=\tfrac12\log L+0.05\), and \(w<1.062L\). These ratios follow by evaluating the respective quotients \((\tfrac12\log L+c)/L\) at \(L=28\), since they decrease for \(L\ge28\).

For \(z=1/w\le1/28\), the inequalities

\[
\frac{(1+z+2.334z^2)^2}{1+0.5z+0.5z^2}<1+1.5z+5z^2,
\qquad
\frac{(1+z+2z^2)^2}{1+0.52z}>1+1.48z
\]

follow by multiplication. In the first difference, after division by \(z^2\), the coefficients are \(0.582,-1.418,-2.947556\). In the second numerator the linear coefficients cancel, and the coefficient of \(z^2\) and the higher coefficients are positive. Combining with (2) and (4) gives

\[
\begin{split}
\frac{J^2}{t^2}
 &<(1+1/t)(1/w+1.5/w^2+5/w^3)\\
 &<(1+1/t)\left(\frac1L+\frac{3/2+5/28-56/37}{L^2}\right)
 <\frac1L+\frac{0.18}{L^2},\\
\frac{J^2}{t^2}
 &>1/w+1.48/w^2>\frac1L+\frac{1.31-\eta}{L^2}.
\end{split}
\tag{5}
\]

In the first comparison, \(1/w<1/(L+1.6)\) subtracts at least \((56/37)/L^2\) from \(1/L\), since \(1.6/(1+1.6/28)=56/37\). Also \(3/2+5/28-56/37<1/6\), and \((1+1/(6L))L/t\) is less than \(0.18-1/6\). In the second comparison use \(1/w>1/L-\eta/L^2\) and \(1.48/(1.062)^2>1.31\).

The conclusions for \(E_0\) in (1) now follow from (3) and (5). Moreover \(k+2h=J-\delta>0\), so

\[
0<E-E_0=\delta(2J-\delta)<2\cdot0.86\cdot1.01\frac{t^2}{L^{5/2}}<0.35\frac{t^2}{L^2},
\]

using \(J/t<1.01/\sqrt L\) from (5). This proves (1). For each reduced proper positive ratio \(v/D\) of square to budget, \(1-v/D\ge1/D\). Its numerator in (1) is the difference from the budget. Since \(2th>t^2/L\), this proves the denominator bounds. The quotient \(L/(\tfrac12\log L-c)\) increases on \([28,\infty)\) for \(c\in\{0.64,0.99\}\). The lower bounds at \(L=28,31\) use \(\log28<3.34\) and \(\log31<3.44\). The accompanying verifier checks the rational comparisons. [Verifier](pivot244_controls.py)

## What happens when the lower tail count does not increase

Suppose two exact lower crossings \(C(B_i)=T(t_i)\), \(t_1<t_2\), have lower tail counts \(h_1,h_2\). Set \(x=t_1\), \(L_1=\log x\), \(\Delta=t_2-t_1\), and \(q=\pi(t_2)-\pi(t_1)\). The pivot intervals cross \(m=\Delta-q\) nonprime ordinals. Write \(c_j\) for the \(j\)-th positive nonprime and \(j=t_1-\pi(t_1)\). When \(h_1=h_2=h\), the two lower endpoints have ordinals \(j+h\) and \(j+h+m\). Taking the difference of their tail masses gives the exact identity

\[
P(t_2)-P(t_1)=\sum_{i=1}^m(c_{j+h+i}-c_{j+i}).
\tag{6}
\]

If \(L_1\ge28\), consecutive nonprimes throughout this sum are at most two apart, because every even integer greater than 2 is nonprime. The summands on the left are \(q\) genuine primes greater than \(t_1\). Thus \(q t_1\le 2hm\). At equal \(h\), both \(q,m\) are positive, since vanishing of one forces vanishing of the other in (6). If \(h_2<h_1\), replace \(h\) by \(h_1\) on the right of (6), thereby adding \(h_1-h_2\) nonprime terms to the second tail. The result is an upper bound for the left of (6). Therefore whenever \(h_2\le h_1\),

\[
\frac{q}{\Delta}<\frac{2h_1}{t_1+2h_1}<\frac{1.01}{L_1}.
\tag{7}
\]

Also \(t_2<2t_1\). Otherwise (3) at the two points, and monotonicity of \(t/\log t\), would give \(h_2>t_1/(L_1+\log 2)>t_1(1+0.27/L_1)/(2L_1)>h_1\).

Suppose now both crossings are triples. The upper ordinal difference \(Q=\pi(p_2)-\pi(p_1)\) satisfies

\[
Qp_2\ge P(p_2)-P(p_1)=\frac{\Delta(t_2+t_1+1)}2>\Delta t_1.
\]

From (2) and \(\log p_i<1.062\log t_i\) one has \(p_i/t_i<1.04\sqrt{\log t_i}\). Hence \(Q/\Delta>1/(2.08\sqrt{L_1+0.7})\). In combination with (7), for \(L_1\ge28\) this yields

\[
k_2-k_1=Q-q>\frac{\Delta}{4\sqrt{L_1}}.
\tag{8}
\]

Indeed \(1/(2.08\sqrt{1+0.7/28})-1.01/\sqrt{28}>1/4\). The known triple has \(h=2\), and (3) gives \(h>2\) for every second triple by the previous coverage. Therefore the map from **all triples to \((h,k)\) is injective**. More generally, two triples in increasing order of value cannot have both counts nonincreasing.

There is also an explicit upper bound for the number of triples at prescribed \(h\ge2\). Define \(f_-(t)=t(1+0.225/\log t)/(2\log t)\), and define \(f_+(t)\) with coefficient \(0.27\) in its place. On \([t_1,2t_1]\), the derivative of \(f_-\) exceeds \(0.46/L_1\), since it is at least \((1-1/L_1)/(2(L_1+0.7))\). The identity of the counts and (3) yield

\[
\frac{0.46\Delta}{L_1}<f_-(t_2)-f_-(t_1)<f_+(t_1)-f_-(t_1)=\frac{0.0225t_1}{L_1^2},
\qquad \Delta<h/10.
\]

For two triples, \(p_1>0.99t_1\sqrt{L_1}\) from \(V(p_1)<(1+0.52/\log p_1)/\log p_1\), so \(Q\le\Delta(t_2+t_1+1)/(2p_1)<1.53\Delta/\sqrt{L_1}\). Taking the first and last triples at a fixed \(h\) and using (8), their number is at most \(1+h/(6\sqrt{\log h})\). This bound also covers \(h=2\). Finiteness of each fiber follows already from \(h>t/(2\log t)\) at large \(t\).

For a stronger asymptotic bound on its diameter, the expansion for \(h_1/t_1\) below sharpens the right-hand side of (7) to \(1/L_1-3/(4L_1^2)+O(L_1^{-3})\). For \(t_1^{17/30+\epsilon}\le\Delta\le t_1^{0.99}\), Guth–Maynard's Corollary 1.3 gives \(q/\Delta=1/L_1+O_\epsilon(\exp(-L_1^{1/4}))\), a contradiction. For \(t_1^{0.99}<\Delta<t_1\), split the interval into equal lengths between \(t_1^{0.98}/2\) and \(t_1^{0.98}\). For any fixed \(0<\epsilon<0.1\), every subinterval satisfies the hypotheses of the same corollary at its own left endpoint in \([t_1,2t_1]\). Summing gives \(q/\Delta\ge1/(L_1+\log 2)-O_\epsilon(\exp(-L_1^{1/4}))\), which still contradicts (7) because \(\log 2<3/4\). Thus all sufficiently large exact lower crossings with \(h_2\le h_1\) satisfy \(\Delta<t_1^{17/30+\epsilon}\). This last step uses only the lower equality. For the triples in a fixed fiber, it gives \(O_\epsilon(h^{17/30+\epsilon})\) using the upper count bound and \(t_1\asymp h\log h\), with a smaller epsilon inside the diameter estimate. [Guth–Maynard, Corollary 1.3](https://arxiv.org/html/2405.20552v2#S1)

## The count \(2h+k\) is strictly increasing on triples

Use the same notation for two triples. First suppose \(t_2\ge1.5t_1\) and \(L_1\ge28\). From (3), monotonicity of \(t/\log t\), and \(\log1.5<0.7\),

\[
h_2>\frac{0.75t_1}{L_1+0.7}>\frac{t_1(1+0.27/L_1)}{2L_1}>h_1.
\]

At either pivot with \(L=\log t\ge28\), (2), (4), and (5) give \(a/t<1.04/L\) and \(1/\sqrt{1.062L}<J/t<1.01/\sqrt L\). Thus \(0.77/\sqrt L<k/t<1.01/\sqrt L\). Since \(t/\sqrt{\log t}\) is increasing, \(k_2>1.155t_1/\sqrt{L_1+0.7}>1.01t_1/\sqrt{L_1}>k_1\). Both counts rise in this case.

Now let \(t_2<1.5t_1\). If \(D=h_2-h_1\ge0\), subtract the two equalities for the lower tail mass, shifting a block of \(h_1\) nonprimes by \(m\) ordinals and then appending \(D\) terms at most \(B_2\). The right of (6) is at most \(2h_1m\) before appending. Hence \(qt_1\le2h_1m+B_2D\). Since \(B_2<(1+0.55/L_2)t_2<1.53t_1<2(t_1+2h_1)\), it follows that \(q-2D<1.01\Delta/L_1\). If \(D<0\), the same comparison removes \(-D\) nonprimes all greater than \(t_2\). Hence \(qt_1-Dt_2\le2h_1m\), and \(q-2D\le4h_1\Delta/t_1<2.02\Delta/L_1\). In both cases, the exact upper prime sum gives \(Q/\Delta>1/(1.56\sqrt{L_1+0.7})\). Therefore

\[
(2h_2+k_2)-(2h_1+k_1)=Q-q+2D>\frac{\Delta}{5\sqrt{L_1}},
\]

using \(1/(1.56\sqrt{1+0.7/28})-2.02/\sqrt{28}>1/5\). The known triple has \(2h+k=5\), below the lower bound for this count at any second triple from (3). Thus every integer value of \(2h+k\) can occur at most once among the triples.

## Asymptotic signs, scale, and exact controls

For the expansions let \(z=1/L\). The prime number theorem with classical remainder gives, by integration by parts, \(\pi(x)/x=s+s^2+O(s^3)\) and \(V(x)=s+s^2/2+O(s^3)\) for \(s=1/\log x\). The error in replacing \(\pi(x)\) by \(\operatorname{li}(x)\) is smaller than any fixed power of \(s\) times \(x\). It therefore also gives \(\pi(B)-\pi(t)=\int_t^B dx/\log x+O(tL^{-3})\) when \(B/t\to1\). The explicit count bounds (2) alone also suffice for this last estimate to precision \(O(tL^{-3})\). [Axler, equations (1.2)–(1.4)](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf)

The lower equality gives \(\log B=L+O(z)\), and then \(B/t=1+z/2+5z^2/8+O(z^3)\). Thus \((\pi(B)-\pi(t))/t=z^2/2+O(z^3)\) and

\[
 h/t=z/2+z^2/8+O(z^3),\qquad (a-2h)/t=3z^2/4+O(z^3).
\]

On the upper side, the prime sum implies \(w=L+\tfrac12\log L+O(\log L/L)\), and \(J^2/t^2=w^{-1}+3/(2w^2)+O(w^{-3})\). In terms of \(L\) this is \(z+(3/2-\tfrac12\log L)z^2+O((\log L)^2z^3)\). Subtract these expansions and use \(2hd/t^2=z^2/2+O(z^3)\) to obtain

\[
 \frac{E_0}{2hd}=\log L-\frac52+O\!\left(\frac{(\log L)^2}{L}\right),\qquad
 \frac{E}{2hd}=\log L-\frac52+\frac3{\sqrt L}+O\!\left(\frac{(\log L)^2}{L}\right).
\]

This proves in particular that each reduced denominator is at least \((2+o(1))L/\log L\). Compare this with the quadratic form \(t^2-j^2-J^2\) using the full nonprime count \(j=B-\pi(B)=t-a+h\). Subtracting \(E_0\) gives \(2t(a-2h)-(a-h)^2=(5/4+o(1))t^2/L^2\). The two positivity assertions therefore impose different margins.

The asymptotic calculations remain valid for the two first actual cuts reaching \(T(t)\), for every sufficiently large integer \(t\). The lower and upper equalities then have errors at most \(B\) and \(p\), respectively. The prime number theorem first gives \(B\sim t\), \(p\sim t\sqrt L\) by monotonicity and the respective asymptotic sums. Dividing the errors by \(t^2\) therefore absorbs them in every fixed inverse power of \(L\). At the canonical upper prime \(p\) and its genuine predecessor \(p^-\), with the lower cut held fixed, the exact change of \(E\) from its value at \(p^-\) to its value at \(p\) is

\[
 E(p^-)-E(p)=2(k+2h)-1,\qquad
\frac{E(p^-)-E(p)}{2hd}\sim\frac{4L^{3/2}}{t}.
\]

Thus all inverse-logarithm orders in the count comparison leave the transition between the actual neighboring upper prefixes unresolved. The exact sum changes by \(p\) between these neighbors. Resolving whether that jump lands precisely on \(T(t)\) would require finer arithmetic input than these count expansions.

The controls recompute both tail counts and both pivot sums for seven previously known exact lower crossings, including the genuine triple \(28\). The upper endpoints and their predecessors are real primes. The upper residual and exact one-prime change are recorded separately. Each prime sum was computed by Deleglise–Rivat and Lagarias–Miller–Odlyzko, and each count by Deleglise–Rivat and Gourdon. [Verifier](pivot244_controls.py) and [data](pivot244_controls.json)

```text
python work/pivot244_controls.py --record outputs/cobertura_36t.json --primesum path/to/primesum --primecount path/to/primecount --out work/pivot244_controls.json
```
