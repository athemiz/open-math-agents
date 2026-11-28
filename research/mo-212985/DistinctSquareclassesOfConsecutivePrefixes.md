# Long runs of genuine prime prefixes with different squarefree parts

At each prime \(p_n\), put \(Y_n=P(p_n)\) and let \(B_n\) be the least positive integer with \(C(B_n)\ge Y_n\). Consider the two sequences of positive odd integers
\[
 D_n=8Y_n+1,\qquad E_n=8(Y_n+P(B_n))+1.
\]
At a triple coincidence both are squares. Write \(\operatorname{sf}\) for the positive squarefree part. Fix \(L=\log Z,\ H=L^{3/5}(\log L)^{-1/5}\). For any fixed constants \(0<4\delta<a<0.212579\), put \(K=\lfloor\exp(\delta H)\rfloor\).

In every sufficiently large band \(p_n\in[Z,2Z]\), except for a fraction at most \(\exp(-(a-4\delta-o(1))H)\) of its primes, **the next \(K+1\) values starting at \(n\) all have different squarefree parts in each sequence separately**. This covers every squarefree part, even if it grows without bound. The sets of classes occurring in the two different sequences may overlap.

In particular any fixed squareclass, including the trivial class of squares, occurs in at most a fraction
\[
 O\!\left(e^{-\delta H}+\exp(-(a-4\delta-o(1))H)\right)
\]
of that band's primes in either sequence. Two occurrences of that class starting at good primes are more than \(K\) indices apart. For the first sequence alone \(4\delta\) can be replaced by \(3\delta\). For example the fraction of square terms is \(O(e^{-0.04H})\) in either sequence and \(O(e^{-0.05H})\) in the first one (take \(a=0.21\) and respectively \(\delta=0.041,0.051\)). The same bound on the number of true triple coincidences follows from the first sequence. These estimates permit individual hits.

## A repeat forces an integer in a narrow interval

If \(D_i=d u^2,\ D_j=d v^2\) with \(i<j\), \(u,v\) are odd; in particular \((\sqrt{D_j}-\sqrt{D_i})^2/4\) is an integer \(d((v-u)/2)^2\). The same holds with \(E\) in place of \(D\). This observation can be used without prior knowledge of \(d\).

Let \(p=p_n,\ w=\log p\), and work with any \(n\le i<j\le n+K,\ k=j-i\). Put \(I(x)=\operatorname{li}(x^2)\). For every \(a_1<0.212579\) the prime counting theorem with Bellotti's remainder and partial summation give \(P(x)=I(x)+O(x^2 e^{-a_1 H})\) for \(x\asymp Z\) or \(x\asymp Z/\sqrt L\), with a small decrease of the coefficient when needed. Also all \(K+1\) primes under consideration are within \(O(Z e^{-a_1H})\) of \(p\): apply the prime counting theorem with a larger coefficient at the two endpoints of that interval. The expected number is \(\asymp Ze^{-a_1H}/L\), much larger than \(K\). The constants below use \(a_1>a\) with enough margin to absorb fixed powers of \(L\). [Bellotti, page 3](https://arxiv.org/pdf/2306.10680#page=3)

In the first sequence \(\Delta Y=kp(1+O(e^{-a_1H}))\). Rationalizing the difference of the roots now gives
\[
 \frac{(\sqrt{D_j}-\sqrt{D_i})^2}{4}
 =\frac{16(\Delta Y)^2}{(\sqrt{D_j}+\sqrt{D_i})^2}
 =k^2 f(w)+O(k^2 e^{-aH}),\qquad f(w)=\frac{p^2}{2I(p)}.
\]
The reciprocal \(1/f=2e^{-2w}\operatorname{li}(e^{2w})=1/w+1/(2w^2)+O(w^{-3})\) has derivative exactly \(2/w-2/f\). Hence \(f'(w)=1+O(1/w)\). As \(w\) traverses the band of length \(\log2\), the smooth term passes within the stated error of at most \(O(k^2)\) integers. The preimage of each such integer neighborhood has width \(O(e^{-aH})\) in \(w\). Summing over \(1\le k\le K\) gives at most \(O(K^3)\) intervals, each of width \(O(Ze^{-aH})\) in \(p\).

For the second sequence let \(b=b_0(p)\) solve \(T(b)-I(b)=I(p)\) on its increasing large-argument branch. We have \(b\asymp Z/\sqrt L\), and all the actual cutoffs \(B_i\) are \(b(1+O(L^C e^{-a_1H}))\) for a fixed \(C\). This follows by inverting \(T-I\), whose derivative there is asymptotic to \(b\); the overshoot \(0\le C(B_i)-Y_i<B_i\) is absorbed. Let \(m=\pi(B_j)-\pi(B_i)\). Each lower prime in that difference is within the same relative bounds about \(b\). Also \(m=O(k\sqrt L+1)\): the nonprimes strictly between the cutoffs have total less than \(Y_j-Y_i\), and among every two consecutive integers in this range one is even. Thus the change in \(Y+P(B)\) is \(kp+mb\) up to a relative \(O(L^C e^{-a_1H})\).

Since \((2B_i-1)^2<E_i\le(2B_i+1)^2\), the squared root displacement for this sequence becomes
\[
 \frac{(\sqrt{E_j}-\sqrt{E_i})^2}{4}
 =(k r(w)+m)^2+O(k^2 e^{-aH}),\qquad r(w)=p/b .
\]
Here \(r\sim\sqrt w,\ r'\sim1/(2\sqrt w)\). To check the derivative, write \(Q=T-I\). Then \(\frac{2Q(b)}{b Q'(b)}=1+O(w^{-2})\) by two terms of integration by parts in \(I\). From \(Q(b)=I(p)\) it follows that \(d(\log b)/dw=1-1/(2w)+O(w^{-2})\). Thus the derivative of \((kr+m)^2\) is bounded above and below by positive constants times \(k^2\), uniformly over the possible \(m\). There are \(O(k^2)\) integer neighborhoods for each \(m\) and \(O(k\sqrt L)\) possible \(m\)'s. Summing gives \(O(K^4\sqrt L)\) intervals of width \(O(Ze^{-aH})\). This argument includes changes of the lower prime sum within a block.

The number of integer points in these exceptional intervals is bounded by their total length plus their number. Divide by \(\pi(2Z)-\pi(Z)\sim Z/L\) to obtain the claimed fraction of exceptional prime starts.

There are also restrictions within the exceptional intervals. At spacing \(k\), any repeated first squareclass satisfies \(d\le(1+o(1))k^2 L\), since \(h=(v-u)/2\) is a positive integer. In the second family the analogous upper bound is \(O(k^2 L)\). At spacing one, the first family has no repetition for **any** prime. Indeed a common class at \(p\) would give \(d(x^2-y^2)=8p\), hence \(d=1\) or \(d=p\). For all sufficiently large \(p\) the two discriminants both lie strictly between \(p\) and \(p^2\), incompatible with either factorization. The formal proof checks all small primes as well. [Lean theorem for all consecutive prime steps](ClassesDeSaltosConsecutivos.lean)

## Separation of two actual triple coincidences

Suppose both endpoints of a pair are triple coincidences and write \(k\) for their distance in the list of primes. Both positive half-differences of square roots are integers. Subtract the second half-difference from the first and add the number \(m\) of lower primes crossed. For \(k=O(\sqrt w)\), the estimates above give an integer equal to
\[
 k(\sqrt f-r)+o(w^{-1/2}),\qquad w=\log p.
\]
Indeed \(r^2/f=2I(p)/b^2=1+1/b-2I(b)/b^2\) and \(2I(b)/b^2\sim1/\log b\sim 1/w\). It follows that \(\sqrt f-r\sim1/(2\sqrt w)\). The integer is strictly positive for all sufficiently large \(p\), so it is at least one. Hence two genuine hits must be separated by **at least \((2-o(1))\sqrt{\log p}\) prime indices**, even when the lower cutoff crosses primes. Larger \(k\) already satisfies the bound. This controls pairs of hits and leaves open the possibility of a single later hit.

There is a separate obstruction when \(m=0\). If both squareclasses repeat within their respective families, the *squares* of the two half-differences are integers. Their difference minus \(k^2\) is \(k^2(f-r^2-1)+O(k^2e^{-aH})\). Here \(\log b=w-\tfrac12\log w+O(1)\), \(f=w+O(1)\) and \(2I(b)/b^2=1/\log b+O(1/(\log b)^2)\). Substitution gives \(f-r^2-1=(\log w)/(2w)+O(1/w)\). For each fixed \(0<\varepsilon<\sqrt2\), at spacings \(1\le k\le(\sqrt2-\varepsilon)\sqrt{w/\log w}\) the indicated difference would be an integer strictly between zero and one. This rules out simultaneous repeats at these spacings even at exceptional prime starts when no lower prime is crossed.

## An exact check on 303,607,101 consecutive prime sums

Between the prime endpoints \(201648873037097\) and \(201658873037097\) (inclusive as an integer range), the earlier computation recorded every prime sum and found no triangular one. The same boundary records already prove, by integer inequalities alone, that every 13 consecutive \(D\)'s in this interval have distinct squarefree parts. Every six consecutive \(E\)'s also have distinct squarefree parts, allowing the lower prime cutoff to change.

For any pair of positions let \(S\) be the exact difference of the underlying sums. If their discriminants belong to \([D_{\min},D_{\max}]\) and \(S_{\min}\le S\le S_{\max}\), the candidate integer \(N=d h^2\) lies between \(4S_{\min}^2/D_{\max}\) and \(4S_{\max}^2/D_{\min}\). After removing the power of two from \(N\), its odd part must be \(1\bmod8\); the removed exponent must be even. Moreover \(d h b'=2S\), where \(h=(v-u)/2,\ b'=(v+u)/2\) have opposite parity. If \(h\) is even and \(S\) odd, \(v_2(h)=1\); if \(h\) and \(S\) are both even, \(v_2(h)\ge2\). For \(E\), \(S\) has the parity of \(k+m\). The finite checker uses the wheel modulo 2310 to bound \(m\) for a given \(k\). For all spacings \(k=1,\ldots,12\) in the first sequence and \(k=1,\ldots,5\) in the second, these intervals contain no eligible integer. The first spacings not ruled out by these bounds are 13 and 6 respectively. [Finite verifier](check_consecutive_squareclasses.py) · [Input data from the previous search](ciclos_e_fronteira_36001.json)
