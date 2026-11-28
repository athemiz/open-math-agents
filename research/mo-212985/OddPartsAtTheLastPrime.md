# Excluding equal square classes for specified odd parts of \(p+1\)

Let \(p\) be the last prime at a hypothetical second solution of the three-prefix problem. For \(i=t,b\), set \(\alpha_i=i+1\) for even \(i\) and \(\alpha_i=-i\) for odd \(i\). **If the largest odd divisor of \(p+1\) is at most 79, the positive squarefree parts of \(\lvert\alpha_i\rvert(p+1-\alpha_i)\) are distinct, and each is greater than one.** There is no upper bound on \(p\) in this result. Thus two independent quadratic square classes are required within this entire family. The result permits a second solution with that independence.

Write \(L=p+1=2^j M\), where \(M\) is odd. The cases considered here have \(M\le79\). By [the geometric argument](SquareClassesAtTheLastPrime.md), equality requires a common sign \(\epsilon=\operatorname{sgn}(\alpha_t)=\operatorname{sgn}(\alpha_b)\). Put \(a=|\alpha_t|\), \(c=|\alpha_b|\), \(h=b-t\),

\[
 X=a(L-\epsilon c),\quad Z=c(L-\epsilon a),\quad g=\gcd(X,Z).
\]

Then \(X=gu^2,\ Z=gv^2\) with coprime odd \(v>u>0\). For \(A=(v-u)/2,\ B=(v+u)/2\), the identity \(4gAB=Lh\) holds. Since \(g\) is odd and \(h\) is even, \(2^{j-1}\mid AB\). The two factors are coprime.

The earlier continuous coverage gives \(b>36\cdot10^{12}\). At such a solution \(p>5b,\ t>b/2,\ h<b/\log b,\ \log b>31\). Then \(X>(b/2)\,4b\), \(gB\ge\sqrt{gX}\), and

\[
 A=\frac{Lh}{4gB}<\frac{L}{124\sqrt2}<\frac{L}{2M}.
\]

It follows that \(2^{j-1}\mid B\). In particular, for \(x=a/L,\ y=c/L\), the real number

\[
 W=M^2\big(\sqrt{x(1-\epsilon y)}+\sqrt{y(1-\epsilon x)}\big)^2
\]

equals \(g\,(B/2^{j-1})^2\). It must be a positive integer with even 2-adic valuation. This quantization uses the actual spacing of the two indices.

## A finite set of exponents covers every height

There is no need to consider \(j\ge64M^4\). Write \(z_d=T(d)/P(d)\). The [explicit estimates](PrimitiveCofactor.md) give \(z_b>30\) and \(z_p>\log p-0.52\), from \(b>36\cdot10^{12}\). Since \(b(b+1)=pL/[z_p(1-1/z_b)]\),

\[
 \frac{b+1}{L}<\sqrt{\frac{30}{29z_p}}+\frac1L,\qquad
 W\le 4M^2\frac{(b+1)(p+b+2)}{L^2}
      <5M^2\left(\sqrt{\frac{30}{29z_p}}+\frac1L\right).
\]

Now \(\log p>\log L-10^{-13}\) and \(\log 2>2/3\). For \(j\ge64M^4\) this gives \(z_p>42M^4\). The last bound on \(W\) is strictly less than 1 for the entire stated range of \(M\). At the other end, \(p\le180\cdot10^{12}\) is impossible for a second solution by \(p>5b\).

## Enclosing both actual prefix sums

For \(w=\log d,\ v=1/w\), define \(F_c(w)=v+v^2/2+v^3/2+cv^4\). At the relevant arguments Axler's estimates give \(F_{3/10}(w)<2P(d)/d^2<F_{53/40}(w)\). [Axler, theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

The verifier encloses \(e=2P(p)/L^2\) from \(\log L=j\log2+\log M\), using an outward upper bound for \(1/L\) on each interval. From \(t(t+1)/L^2=e\) it encloses \(a/L\) within \(1/L\) of \(\sqrt e\). For \(\beta=b/L\) use the exact relation

\[
 \beta^2=\frac{e}{1+1/b-2P(b)/b^2}.
\]

Start from \(t/L\le\beta<1/5\) and enclose \(\log b=\log L+\log\beta\). Evaluating the bounds for \(P(b)\) three times and intersecting the intervals gives an enclosure for \(c/L\). All square roots use integer square roots. Multiplication and division round outward on a grid of spacing \(10^{-36}\). The logarithm uses rational bounds returned on a \(10^{-18}\) grid, with a geometric tail bound for its defining series. The calculation needs no prime table to these heights.

The program evaluates entire closed intervals of integer exponents. If the interval for \(W\) contains no positive integer of even 2-adic valuation, the entire interval is excluded. Otherwise it bisects until an individual exponent is reached. At that stage a prime factor \(q\le10000\) with \(2^j M\equiv1\bmod q\) also excludes the endpoint, since \(p>q\). For exponents up to 12000 it also checks compositeness by Fermat's theorem in base two. The [program](squareclass_odd_parts.py) uses conventional integer arithmetic. An empty list in its last column means that it excluded the complete range.

Across all forty odd parts from 1 to 79, the verifier processed 322,098 intervals. Eighteen individual tuples remained after interval exclusion. Fifteen had small prime factors and the other three failed Fermat's test. The [complete output](odd_parts_through_79.json) records all eighteen. An [independent JavaScript calculation](auditar_classes_M3.js) for \(M=3\) evaluated all 5,910 sign and exponent combinations in a slightly expanded safe range. Its smallest certified distance from an integer exceeded \(0.00001478816\).

## Each class is nontrivial

Fix \(i\). With \(a=|\alpha_i|\), \(m=L-\alpha_i\), put \(d=\gcd(a,m)=\gcd(a,L)\). The divisor \(d\) is odd and divides \(M\). If \(am\) were a square then \(a=du^2,\ m=dv^2\) for coprime odd positive \(u,v\). Here \(L>180\cdot10^{12}\) and \(M\le79\), so \(4\mid L\). For positive \(\alpha_i\), \(L/d=u^2+v^2\) is 2 modulo eight, inconsistent with divisibility by four. For negative \(\alpha_i\), \(v>u\) and \((v-u)(v+u)=L/d\). The two even factors have gcd two, so one must be divisible by \(2^{j-1}=L/(2M)\). But \(a\le b+1,\ p>5b\) give \(v+u<2\sqrt L\), whereas \(L>16M^2\) gives \(L/(2M)>2\sqrt L\).

## Reproduction

The Python files should be in the same directory as the earlier exact logarithm helper \(\texttt{cofator_binario_do_prefixo.py}\) and its import \(\texttt{prime_power_prefix_check.py}\). With Python 3.10 or later, run the following from that directory.

~~~sh
python -c "import sys,subprocess; subprocess.run([sys.executable,'squareclass_odd_parts.py',*map(str,range(1,80,2)),'--json','recomputed.json'],check=True)"
~~~

Compare the parsed JSON with the published file. Run the independent \(M=3\) check with \(\texttt{node auditar_classes_M3.js}\).

The elementary proof that either individual class is nontrivial also compiles in Lean. Its hypotheses are \(p+1=2^jM\), \(16M^2\le p+1\), \(5b<p\), and an odd signed index of absolute value at most \(b+1\). It rules out a rational square for that factor. [Individual square-class theorem](ClasseIndividualDosCentros.lean).
