# An integer gap for every possible second triple

At a common value let \(i\) count the prime summands, \(j\) the positive nonprime summands, and \(t\) the triangular index. Define
\[
 d=2t+1-2j,\qquad g=\gcd(i,j,d),\qquad (m,n,k)=(i/g,j/g,d/g).
\]
At 28, all three reduced indices equal 1. At **every possible second triple**, without an upper cutoff,
\[
              nk-m^2\ge513,\qquad m\ge88,\qquad n\ge487 .
\]
Equivalently, the integer \(jd-i^2\) must be at least \(513g^2\). The final two bounds follow from \(nk/m^2<16/15\) and \(n/m>5.5288\). The argument below uses unconditional bounds for counts and sums of primes and an exact finite computation. [Product inequality](ThreeRankProduct.md) · [Bound on the ratio of summand counts](BoundedRankRatios.md)

## Reducing the problem to eleven numerators

Let \(K=nk-m^2\), \(M=m/k\), \(N=n/k\), and \(D=K/k^2=N-M^2\). By the product inequality \(K\) is a positive integer. Also \(k\) is positive and odd, \(M>5.27\) and \(N>233/8\). Let \(b\) be the last nonprime, \(q\) the last prime, \(L=\log b\), \(\ell=\log q\), and \(x=(2t+1)/2\). The lower and upper rank estimates give
\[
 \begin{aligned}
 &N+9/4+1/L<L<N+9/4+2/L,\qquad L<\ell<1.07L,\\
 &\big|x^2/i^2-(\ell-1.5)\big|<4/\ell,\qquad
 |\ell-L-\tfrac12\log\ell|<0.81/L .
 \end{aligned}
\]
The first line follows by substituting \((2t+1)/j=2+1/N\). None of the estimates requires \(M,N\) to be integers. In particular, \(N<L<N+2.32<1.08N\). Replacing \(\log\ell\) by \(\log L\) costs at most \(\log(1.07L)/(4L)\) in the last estimate, and replacing \(\frac12\log L\) by \(\frac12\log N\) costs at most \(1.16/N\). Finally \(x^2/i^2=(N+1/2)^2/M^2=N+D+1+(D+1/2)^2/M^2\). Thus necessarily
\[
  \left|F\right|<E,\qquad
  F=D+\tfrac14+(D+1/2)^2/M^2-\tfrac12\log N,\qquad
  E=(9+0.3\log N)/N.                                    \tag{1}
\]
Indeed \(4+2+0.81+1.16+0.25\log(1.07L)<9+0.3\log N\). [Lower-rank window](RankMonotonicity.md) · [Derivation of the upper-rank estimates](PrimitiveUnitExcess.md) · [Value of the projected rank at the search frontier](../direcao-3-16/ThreeSixteenths.md)

If \(k\ge23\) and \(K\le512\), then \(D<1\), \(N>29\) and \(M^2=N-D>28\). Accordingly
\[
 F<5/4+9/112-\tfrac12\log29<-0.35,\qquad
 E<(9+0.3\log29)/29<0.35 .
\]
This rules out all such \(k\) at once. It remains to treat \(k=1,3,\ldots,21\).

## Enumerating integer possibilities

At fixed \(k,K\), \(F-E\) and \(F+E\) decrease strictly for \(M\ge5.27\). Indeed \(-\partial F/\partial M\ge M/N\), while \(|\partial E/\partial M|<2M(9+0.3\log N)/N^2<M/N\) for \(N\ge5.27^2\). The verifier chooses two trial integers near \(k\exp(D+1/4)\), certifies the exterior signs of (1), and tests every integer \(m\) between the resulting endpoints. It retains only integers \(n=(m^2+K)/k\) satisfying the rank bounds and \(\gcd(m,n,k)=1\). Outward rational bounds for \(\log\) determine each sign. The approximate exponential only selects the initial search window. The same procedure includes every \(1\le K\le512\).

For each candidate the verifier encloses \(L\) in the interval
\[
 [z_0+1/(z_0+2/z_0),\,z_0+2/z_0],\qquad z_0=N+9/4.
\]
Write \(J_r(w)=r e^{-rw}\sum_{p\le e^w}p^{r-1}\) for \(r=1,2\). Given an interval for \(L\), set \(Z=1-J_2(L)+e^{-L}+e^{-2L}/4\). The exact nonprime identity requires \(Z/(1-J_1(L))^2=(1+1/(2N))^2\). At the upper prime,
\[
 \ell=L+\tfrac12\log\!\left(\frac{Z}{J_2(\ell)+e^{-2\ell}/4}\right),\qquad
 \frac{J_2(\ell)+e^{-2\ell}/4}{J_1(\ell)^2}=\left(\frac{2n+k}{2m}\right)^2 .
\]
An interval is excluded whenever either identity fails throughout it. Intersecting successive enclosures for \(\ell\) and bisecting intervals for \(L\) improves the tests. For \(w>31\), \(e^{-w}<10^{-6}w^{-4}\) because \(e^{31}>2.7^{31}>10^6\,31^4\) and \(e^w/w^4\) increases. The first pass uses Axler's degree-eight count bounds and degree-four sum bounds. [Prime counts, Propositions 3.6 and 3.11](https://arxiv.org/pdf/1703.08032) · [Prime sums, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

| Primitive numerator \(k\) | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Candidates from (1) | 3 | 34 | 89 | 183 | 273 | 418 | 493 | 396 | 331 | 114 | 16 |
| After the polynomial interval test | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 1 | 0 | 0 |

## The three remaining intervals

The remaining \((m,n,k,K)\) are \((220,4430,11,330)\), \((81,458,15,309)\) and \((116,819,17,467)\). To bound the same \(J_r\) more closely, write \(v=w-4\), \(\theta(s)=\sum_{p\le s}\log p\), and
\[
 f_r(w)=\sum_{j=0}^{11}\frac{j!}{r^j w^{j+1}} .
\]
For each \(v\ge28\), choose the last applicable upper bound \(\epsilon\) for \(|\theta(s)-s|/s\) at all \(s\ge e^v\) from the following rows, rounded upward. [Fiori, Kadiri and Swidinsky, Definition 5 and Tables 1–2](https://arxiv.org/pdf/2206.12557) · [Authors' detailed tables](https://www.cs.uleth.ca/~fiori/Docs/PrimeCountingTables.pdf)

| Lower bound for \(v\) | 28 | 30 | 46 | 48 | 60 |
| --- | ---: | ---: | ---: | ---: | ---: |
| \(\epsilon\) | \(1.7\,10^{-6}\) | \(6.0\,10^{-7}\) | \(7.1\,10^{-9}\) | \(2.9\,10^{-9}\) | \(1.2\,10^{-11}\) |

With \(c_1=1.06\) and \(c_2=3.01\) one has
\[
 |J_r(w)-f_r(w)|<
  \frac{2}{50^r v^4}+\frac{12!}{r^{12}v^{13}}+\frac{c_r\epsilon}{v}.       \tag{2}
\]
To see this, first compare \(J_r(v)\) with \(f_r(v)\) using Axler's polynomials. Their coefficients agree through order 3. Summing the absolute coefficient differences at orders 4 through 12, weighted by \(28^{4-j}\) at order \(j\), gives less than 2 for either endpoint and either \(r\). The verifier checks all four rational sums. This initial error propagates with factor \(e^{-4r}<50^{-r}\). The smooth integral from \(e^v\) to \(e^w\) uses the weight \(r s^{r-1}/\log s\). The identity \(f'_r+r f_r=r/w-12!/(r^{11}w^{13})\) and integration against \(e^{-r(w-h)}\) give the second term in (2).

For the remaining error, integrate the weight against \(d(\theta(s)-s)\) by parts and divide by \(e^{rw}\). For \(r=1\), the two boundary terms and the derivative integral have total absolute value at most \((1+1/50+1/v)\epsilon/v<1.06\epsilon/v\). For \(r=2\), the weight derivative is positive and bounded by \(2/\log s\). The three terms are then at most \((2+2/2500+1)\epsilon/v<3.01\epsilon/v\). On an interval for \(w\), evaluating the radius at its lower endpoint bounds its value everywhere. The polynomial \(f_r\) decreases. All three candidates fail the same lower and upper rank identities under these enclosures, completing the integer gap calculation.

Run `python3 -B primitive_determinant.py` in this directory to check all eleven numerators, the unrestricted large-numerator inequality and the polynomial constants. It requires only the Python standard library. A remaining interval makes the program exit with an error. Lean separately checks the rescaling identity, the algebraic large-numerator contradiction and the consequences for the two reduced counts. The prime estimates and interval enumeration are justified above. [Verifier](primitive_determinant.py) · [Exact logarithm routines](verify_primitive_unit.py) · [Lean lemmas](PrimitiveDeterminant.lean)
