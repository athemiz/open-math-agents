# A lower bound on the upper complement after removing the common scale

Write \(T(t)=t(t+1)/2\), let \(P(x)\) sum the primes through \(x\), and put \(C(x)=T(x)-P(x)\). At any solution write \(T(t)=C(B)=P(p)\), with \(p\) the last prime and \(B\) the last nonprime. Set
\[
 G=\gcd(2p+1,2t+1,2B+1),\qquad M=C(p)/G^2 .
\]
At 28 the three indices are \(p=11,t=7,B=9\), giving \(G=1\) and \(M=38\). **Every second solution requires \(M>50{,}000{,}000\).** Equivalently a second solution must have \(G<\sqrt{C(p)/50{,}000{,}000}\). The test enumerates integer directions and covers every common scale. [Direction enumeration](primitive_50m.json) · [Prime sums on the four remaining directions](real/README.md) · [Problem](https://mathoverflow.net/questions/212985)

## Two exact prime-sum constraints on a common scale

Put \(d=(2t+1)/G,\ s=(2p+1)/G,\ h=(B-t)/G,\ c=d+2h\). These are positive integers, \(s,d,c\) are odd, and \(\gcd(d,h,s)=1\). In fact \(G\mid B-t\) because \(G\) is odd. The two equations give
\[
 8P(B)=G^2(c^2-d^2),\qquad 8P(p)=G^2d^2-1,\qquad
 M=(s^2-d^2)/8.
\]
At the genuine endpoints these fix the normalized prime sums \(K_B=1-d^2/c^2\) and \(K_p=d^2/s^2\). More precisely \(K_B=8P(B)/(2B+1)^2\) and \(K_p=(8P(p)+1)/(2p+1)^2\). Each differs from \(2P(x)/x^2\) by less than \(3/x\) at its respective endpoint. Writing \(w_B=\log B,w_p=\log p\), we also have
\[
 0<w_p-w_B-\log(s/c)<1/B.
\]
The search through prime endpoint \(265393791432226\) leaves only 28. At the lower anchor \(47175000000000\) the sum \(C\) is below the common-value frontier, so every new solution also exceeds that lower endpoint. [Unrestricted frontier and lower anchor](../cruzamentos-triangulares-primos/README.md)

For \(w=\log x\ge31\), Axler's estimates give \(w-.52<T(x)/P(x)<w-.50\). At the lower cut \(T(B)/P(B)=(1-(2B+1)^{-2})/K_B\), and at the upper cut \(T(p)/T(t)=1/K_p+(1/K_p-1)/(8T(t))\). Each log therefore belongs to \((1/K+.49,1/K+.521)\) in the ranges tested here. For example the initial upper correction is less than \(\log(p)/(8P(p))\), which is less than \(10^{-13}\) by Axler and the frontier. At the lower endpoint the correction is exactly \(1/(8P(B))\). [Reciprocal bounds](../../PrimitiveCofactor.md) · [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0/)

The lower anchor and the upper frontier imply \(s^2/d^2>32\), hence \(31d^2<8M\). Also \(d/(4h)>w_B-2>29\). One can check the latter inequality from \(1/K_B=d/(4h)+3/4+h/(4(d+h))\) and the reciprocal bounds. Thus we can enumerate \(d\le\sqrt{8M/31}\), \(h<d/116\), and the odd integers \(5d<s\le\sqrt{8M+d^2}\). Each tested direction represents all its possible scales.

There is an effective bound on the height for any primitive mass. With \(v=\log p>33\) and \(R=s^2/d^2<v\), the log difference above gives \(w_B>v-\tfrac12\log v-10^{-13}\). Thus
\[
 M>2h^2(v-1.521)(v-\tfrac12\log v-2.001)^2>\tfrac75 h^2v^3.
\]
For the last inequality, \(v-1.521>.95v\) and \(v-\tfrac12\log v-2.001>.88v\) for \(v\ge33\), as follows at 33 and by differentiation. The leading constant is asymptotically 2 since \(R=v+O(1)\) and \(d/(4h)=v+O(\log v)\). Consequently any bound on \(M\) gives a finite height test even when the common scale has many unrelated prime factors.

Lean 4.33.1 checks the three centered identities from the defining equations and the equality \(2P(B)=h(d+h)G^2\) used in the direct prime-sum checks. The analytic enclosures and the enumeration are separate computations. [Lean lemmas](PrimitiveCenters.lean)

## Enclosures for the genuine prime sums

The rational model is \(F(w)=\sum_{k=0}^{11}k!/(2^k w^{k+1})\). The error between \(F(w)\) and \(2\operatorname{li}(x^2)/x^2\) is at most \(2\cdot12!/(2^{12}w^{13})+4/x\). This follows by integrating from \(x\) to \(x^2\) and bounding the twelve-term geometric remainder. The check includes both this term and the centering error. Axler's quartics provide an alternative error \(2/w^4+3/x\) relative to \(F\): the cubic terms agree and the remaining terms of \(F\) after its quartic contribute less than \(2/w^5\) for \(w\ge31\). [Integral estimate](../../excesso-zero-nov29/cofatores/CofatoresDaSomaInferior.md)

For \(1500\le z\le10^{19}\), Büthe gives \(0<z-\vartheta(z)\le1.95\sqrt z\). Partial summation with the weight \(z/\log z\) shows that the endpoint term and the integral have opposite signs. This bounds the normalized error around \(2\operatorname{li}(x^2)/x^2\) by \(3.9/(w\sqrt x)+2\cdot10^7/x^2\) through \(10^{19}\). For \(x\ge10^{19}\), Table 14 of Broadbent et al. and Büthe on the earlier interval bound \(\sup_{1500\le z\le x}|z-\vartheta(z)|\) by \(2\cdot10^{-8}x\). The corresponding normalized error is \(8\cdot10^{-8}/w+2\cdot10^7/x^2\). For \(a=45,50,60,70\) and \(w\ge a\), the same supremum divided by \(x\) is bounded by \(\max(2\cdot10^{-8} e^{a-w},\epsilon_a)\) with \(\epsilon_a=1.12\cdot10^{-8},1.14\cdot10^{-9},1.24\cdot10^{-11},2.8\cdot10^{-12}\) respectively. Starting the integral instead at \(2^{87}\in(e^{60},e^{61})\) gives the additional bound \(5\cdot10^{-11}/w+8 e^{2(61-w)}\). The initial constant has absolute value less than \(4(2^{87})^2\). [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2) · [Broadbent et al., Table 14](https://arxiv.org/pdf/2002.11068#page=31)

For intervals wholly below \(w=59\), Johnston's finite-range bound \(|\pi(x)-\operatorname{li}(x)|<\sqrt x\log(x)/(8\pi)\) gives a separate error of \(5w/(36\sqrt x)+2\cdot10^8/x^2\) for the normalized prime sum around the integral. Integrating the count error from 3000 adds at most two thirds of the endpoint bound, and the displayed constant covers the initial endpoint. All comparisons take place inside the unconditional range of each estimate. The verifier encloses logs by an integer series for twice the inverse hyperbolic tangent. Powers of two and the positive cubic Taylor polynomial for the exponential give its upper bounds on \(e^{-w}\). [Johnston, Corollary 3.3](https://arxiv.org/abs/2109.02249) · [Rational implementation](check_scales.py)

## Finding the integer directions

For each \((d,h)\) the verifier encloses \(w_B\) by inverting \(F\) with its uniform error. The condition on \(w_p-w_B\) bounds \(w_p\) once \(s\) is given. To exclude whole ranges of odd \(s\), it uses the monotonicity of \(s^2(F(v+\log(s/c))\pm\epsilon)\), where \(v\) and the error bound \(\epsilon\) are held fixed. Its derivative divided by \(s\) is \(2F+F'\pm2\epsilon\), and
\[
 2F(w)+F'(w)=2/w-12!/(2^{11}w^{13})>1/w.
\]
All discarded ranges have \(29<w<10000\) and \(2\epsilon<1/10000\). The code uses floating point to propose where to start testing integers, then expands the interval until rational inequalities certify both ends or the enumeration reaches its integer bounds. Directions that survive can also be tested by inverting the two endpoint models separately and subtracting the two log intervals. [First enumeration](three_centers.py) · [Larger enumeration](primitive_50m.json)

The ten-million run starts with 4,940 pairs \((d,h)\) and excludes every direction analytically. An independent enumeration in the reverse order checks 1,786,530 pairs \((d,s)\), determines candidate \(h\) by integer square roots and also finds zero. At fifty million, the main scan starts with 25,800 pairs \((d,h)\). The two separate endpoint intervals exclude 24 of the final 28 directions. For the remaining four, outward rounding gives a finite interval of odd scales on each. Direct prime summation at all 2,452,715 scales finds \(P(B)\ne h(d+h)G^2/2\) throughout. This includes every scale in the four intervals, irrespective of the primality of its putative upper endpoint. [Ten-million run](primitive.json) · [Independent reverse enumeration](auditoria/reverse_centers.py) · [Four exact scans](real/real_50m.json)

A second fifty-million run starts with 8,932,670 pairs \((d,s)\). Its broader envelopes leave eleven directions. A separate implementation refines their two endpoint intervals and excludes eight. The remaining three are among the four directions covered by the exact prime sums. [Reverse audit](auditoria/AuditoriaPrimitiva.md) · [Refinement](auditoria/refined-50m.json)

## How much of an upper factor can also divide the lower center

Let \(g\) be any positive common divisor of \(p-t\) and \(p+t+1\). It is odd. Suppose \(p-t=xg,\ p+t+1=yg\) and \(k=xy/2=C(p)/g^2\le1000\). Define \(D=g/\gcd(g,B-t)=g/\gcd(g,2B+1)\). At a second solution we obtain
\[
 D\ge6359 .
\]
If \(g=\gcd(p-t,p+t+1)\), the result for this class is \(M=kD^2\ge12{,}495{,}915{,}117\). For a balanced prime-power factor \(g=q^i\) with \(q\nmid xy\), let \(j=v_q(2B+1)\). Necessarily \(j<i\). From \(8P(B)=(2B+1)^2-(2t+1)^2\) and \(q^i\mid 2t+1\) we then obtain \(v_q(P(B))=2j<2i=v_q(C(p))\). These conclusions hold at all heights in the specified class.

Indeed \(x<y<3x/2\) because \(p>5B\) and \(t<B\) in the remaining range. Write \(a=y-x,\ b=x+y,\ u=(B-t)/g\). Then \(2t+1=ag,\ 2p+1=bg,\ 2B+1=(a+2u)g\), and \(D\) is the reduced denominator of \(u\). For each possible \((x,y)\), the upper centered share \(a^2/b^2\) first bounds \(\log p\). The lower centered share is \(1-a^2/(a+2u)^2\), increasing in \(u\), while \(F(\log p+\log((a+2u)/b)+\eta)\) decreases for a fixed \(\eta\). The correction satisfies \(-1/B<\eta<0\). These comparisons enclose \(u\) in a rational interval. There are 177 shapes with opposite parities, \(xy\le2000\), and \((b/a)^2+.521>32.84\). The check determines the smallest possible denominator of any rational in each interval, then scans odd reduced denominators through 100,000. Thirteen shapes already have exact lower windows with no triangular nonprime sum. For the 164 others the least surviving odd denominator is 6359. The mass bound takes the minimum of \(kD^2\) over these individual lower bounds. [All 177 intervals](scales.json) · [Eight excluded directions](../../janelas_da_razao_terminal.json) · [Five excluded directions](../../janelas_da_razao_terminal_segunda.json)

The earlier thirteen windows can be reconstructed from the two JSON files with the archived code and its prime-sum enclosures. [Window computation](../../janelas_da_razao_terminal.py) · [Enclosures](../../razoes_dos_extremos.py)

Run the following from this directory in the published research tree.

~~~sh
python -B check_scales.py
python -B three_centers.py --limit 10000000 --check primitive.json
python -B three_centers.py --limit 50000000 --check primitive_50m.json
~~~
