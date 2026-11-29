# How the counts change between exact prime and nonprime sum overlaps

At any positive overlap \(P(p)=C(B)\), write \(k=\pi(p)\), \(j=B-\pi(B)\), with \(p\) the last prime and \(B\) the last nonprime. The value may be triangular or nontriangular. Put \(\theta=17/30\).

Consider three overlaps ordered by \(B_0<B_1<B_2\). Put \(H=B_2-B_0\), \(J_i=j_i-j_{i-1}\), and \(K_i=k_i-k_{i-1}\). For each fixed \(\delta>0\), uniformly for \(B_0\) sufficiently large and \(H\ge B_0^{\theta+\delta}\), the following strict inequality holds:
\[
 \frac{K_1}{J_1}>\frac{K_2}{J_2}.                                      \tag{1}
\]
There is no upper restriction on \(B_2/B_0\). Either segment may be very short. Moreover, along any such sequence with \(H=o(B_0)\),
\[
 \frac{K_1}{J_1}-\frac{K_2}{J_2}
  =(1+o(1))\frac{H}{4 B_0(\log B_0)^{3/2}}.                            \tag{2}
\]
Thus three collinear rank pairs \((j,k)\) with large first cutoff must have total span below \(B_0^{17/30+\delta}\), for every fixed \(\delta>0\). Even two disjoint secants of the same slope between overlaps, possibly on distinct parallel lines, must have their four endpoints within such a span. These statements constrain spacing between overlaps and leave the existence of an isolated triangular overlap open.

## Upper prime sums bend in the opposite direction

Let \(p_i\) be the \(i\)-th prime and \(t_i=T^{-1}(P(p_i))\), with the nonnegative real inverse of \(T(t)=t(t+1)/2\). On a fixed multiplicative band \([X,cX]\), every outer prime span \(H_p\ge X^{\theta+\delta}\) puts **every interior upper index below the chord** in the prime count. The corresponding real index for the nonprime sums lies above the chord in the nonprime count. [Lower-curve theorem and short-interval approximation](ShortSpansForTriangularNonprimePrefixes.md)

For the prime case start at the outer left prime \(s\), set \(w=\log X\), \(\eta(x)=1/\log x\), and define
\[
 U(x)=\pi(s)+\int_s^x\eta(v)\,dv,\quad V(x)=P(s)+\int_s^x v\eta(v)\,dv,
 \qquad f(U(x))=T^{-1}(V(x)).
\]
For every fixed \(A\), uniformly on all prefixes of the outer span, \(\pi(x)-U(x)=o(H_p/w^A)\) and \(P(x)-V(x)=o(XH_p/w^A)\). Partition the span into integer cells of length \(\lfloor X^{\theta+\delta'/2}\rfloor\), where \(0<\delta'\le\min(\delta,1/10)\). Each complete cell has the count given by Guth–Maynard with exponentially small relative-to-length error. The error in replacing the constant reciprocal logarithm by its integral is \(O(Y^2/(Xw^2))\) in a cell of length \(Y\); the final cell costs \(O(Y)\). Partial summation gives the weighted estimate. [Guth and Maynard, Corollary 1.3](https://arxiv.org/html/2405.20552v2#S1)

With \(z=f(U(x))+1/2\), differentiation gives
\[
 f'(U(x))=x/z,\quad f''(U(x))=\frac{z^2-x^2\eta(x)}{\eta(x)z^3}.
\]
The numerator starts at \((1/2+o(1))s^2/(\log s)^2\) by the two-term prime-sum expansion and increases at rate \(x/(\log x)^2\). The second derivative is therefore \(\gg\sqrt w/X\) on the band, and is uniformly \((1+o(1))\sqrt{\log s}/(2s)\) when \(H_p=o(s)\). [Prime-sum expansion](ThreeWayCurvatureBound.md)

For each prime step,
\[
 t_i-t_{i-1}=2p_i/(t_i+t_{i-1}+1)=f'(i)+o(H_p/(Xw^3)).
\]
Indeed the step is \(O(\sqrt w)\), \(t_i\asymp X/\sqrt w\), and the anchored count and sum estimates give \(U^{-1}(i)-p_i=o(H_p/w^A)\) and \(f(i)-t_i=o(H_p/w^A)\) for every fixed \(A\), after absorbing powers of \(w\). The term arising from replacing the previous triangular index by the current one is \(O(w^{3/2}/X)\). No bound on the previous prime gap enters this expression. For a split into \(K_1,K_2\) steps, the mean positions in the two pieces differ by \((K_1+K_2)/2\). The curvature bound gives a positive difference of their mean slopes, of order at least \((K_1+K_2)\sqrt w/X\). Since \(K_1+K_2\sim H_p/w\) on a fixed band, the error in the individual slopes preserves the sign. This proves the upper chord assertion. For \(H_p=o(s)\) the upper chord minus the true middle ordinate equals
\[
 (1+o(1))\frac{K_1K_2\sqrt{\log s}}{4s}.                              \tag{3}
\]
The factor \(K_1K_2/(K_1+K_2)\) converts the difference of the two mean slopes into a difference of ordinates. This also proves the asymptotic uniformly for unbalanced splits.

## Outer spans crossing several octaves

For either source, the true one-step slope at a cutoff \(b\) differs from a smooth slope \(g(b)\) by \(o((\log b)^{-A})\) for every fixed \(A\). Here \(g(b)=b/\sqrt{2\int_3^b v\eta(v)\,dv+1/4}\) with \(\eta=1/\log\) for primes and \(\eta=1-1/\log\) for nonprimes. This follows from the global prime number theorem with remainder, partial summation, and the exact local step formula. The earlier curvature calculation gives \(g'(b)\sim1/(2b\sqrt{\log b})\) for primes and \(g'(b)\sim-1/(2b(\log b)^2)\) for nonprimes. [Global remainder and lower curvature](ShortSpansForTriangularNonprimePrefixes.md)

When the outer cutoff ratio is at least two, write \(M\) for the middle cutoff and consider pairs of step endpoints \(x\le M<y\) across the split. Give slopes the orientation in which \(g\) increases, negating the lower slopes. The signed slope gain from \(x\) to \(y\) is \(\gg(\log M)^{-2}\) if \(x\le0.9M\) or \(y\ge1.1M\). To see this, the slope at \(x\) is bounded above by the oriented smooth slope at \(1.01x\), and that at \(y\) is bounded below by the smooth slope at \(0.99y\). In each case the change over a fixed proportional distance dominates the error at that endpoint. The remaining interval between \(1.01x\) and \(0.99y\) contains a fixed proportional segment adjacent to \(M\). For the other pairs both endpoints are comparable to \(M\), and the adverse gain is at most \(o((\log M)^{-3})\). Either the left or the right piece has cutoff ratio at least \(\sqrt2\), so a fixed positive fraction of all pairs meet the first condition by the prime number theorem, or by counting nonprimes in a fixed proportional band. For example if the right endpoint is at least \(\sqrt2 M\), the fraction of right steps beyond \(1.1M\) is bounded below already at \(\sqrt2 M\) and increases thereafter. Averaging proves the oriented sign at every split. This argument covers arbitrarily large cutoff ratios.

## Passing from the two shapes to the rank inequality

At the three overlaps put \(t_i=T^{-1}(P(p_i))=T^{-1}(C(B_i))\), \(J=J_1+J_2\), and \(K=K_1+K_2\). If the lower cutoffs stay within a factor of two, then the higher cutoffs stay within a fixed multiplicative band because \(p\sim B\sqrt{\log B}\). The true sum increments have means comparable to \(B_0\) and \(p_0\), giving \(K\asymp J/\sqrt{\log B_0}\). Thus the upper prime span is at least \(K\gg H/\sqrt{\log B_0}\) and meets the required power bound with margin \(\delta/2\) (reducing \(\delta\) as necessary). For \(B_2\ge2B_0\), the upper span has at least a fixed proportional size by the same asymptotic and the eventual increase of \(B\sqrt{\log B}\). The chord tests therefore apply to both sequences.

Writing \(\Delta t=t_2-t_0\), the two signed errors give
\[
 t_0+(J_1/J)\Delta t < t_1 < t_0+(K_1/K)\Delta t.
\]
This proves (1). For any four ordered overlaps with sufficiently long outer span, the first secant of \(k\) in \(j\) has slope greater than the outer slope and the last secant has slope smaller than it, by applying the three-point result to the two possible interior cuts. This gives the disjoint-secant assertion. The determinant transfer and the weighted identity for the four-point assertion are checked in Lean. [Lean source](OrientacaoDasDuasContagens.lean)

For (2), \(H=o(B_0)\) entails \(p_2/p_0\to1\). Let \(L=\log B_0\). The exact means in each piece give \(K_i/J_i\sim B_0/p_0\sim1/\sqrt L\) uniformly. The anchored lower proof gives a true ordinate minus lower chord of \((1+o(1))J_1J_2/(4B_0L^2)\): its initial curvature is \(-(1+o(1))/(2B_0L^2)\) and varies by a relative \(o(1)\) across this span. The upper chord deficit (3) is \((1+o(1))J_1J_2/(4B_0L)\). Adding the deficits yields \((K_1/K-J_1/J)\Delta t\). Since \(\Delta t\sim J\sim H\) and \(K\sim H/\sqrt L\), division gives (2).

## A finite test and the opposite end of the span range

Set \(A=p_2-p_0\), \(p=p_0\), \(D=K_1J_2-K_2J_1\) and \(d=\gcd(K,J)\). For any three exact overlaps at positive increasing cutoffs,
\[
 -\frac{J^2H}{4p}< D <
 \frac{J^2 B_2 A}{4p p_2},\qquad d\mid D.                            \tag{4}
\]
In fact let \(b_i',p_i'\) be the means of the added nonprimes and primes in piece \(i\). Then \(K_i/J_i=b_i'/p_i'\) by equality of the sums. The difference of the two ratios is
\[
 b_1'(1/p_1'-1/p_2')-(b_2'-b_1')/p_2'.
\]
Both terms being subtracted are positive; they are bounded above respectively by \(B_2A/(p p_2)\) and \(H/p\). Multiply by \(J_1J_2\le J^2/4\), and use \(D=K_1J-KJ_1\). Thus (4) can force an *exactly collinear* intermediate rank pair using only the two outer cutoffs and ranks. Along a collinear chord the intermediate nonprime-count increment must be a multiple of \(J/d\).

Uniformly along sequences of noncollinear rank triples with \(p\to\infty\),
\[
 A^3\ge (1/54-o(1))\,d p(\log p)^{3/2}.
\]
When \(D>0\), the stronger constant \(1/9-o(1)\) holds. It suffices to consider the ratio of the two sides without the coefficient bounded above. Since \(d\le K\le A\), this implies \(A=o(p)\). The two outer lower cutoffs are then asymptotic by the prime number theorem and equality of sums. With \(w=\log p\), the equality of the mean-summand ratios gives \(J\sim K\sqrt w\) and \(B_2\sim p/\sqrt w\). Moreover \(H\sim J\): we have \(J\gg\sqrt w\) and the proportion of primes in any interval of increasing length tends uniformly to zero by Brun–Titchmarsh. If \(A\le p^{1/4}\), (4) and \(K\le A\) give \(|D|=o(1)\). If \(p^{1/4}<A<p^{1/3}\), use \(K\le2A/\log A\le8A/w\) in (4) to reach the same conclusion. Thus \(A\ge p^{1/3}\) on noncollinear triples eventually, and \(K\le6A/w\). Now (4) yields
\[
 -(54+o(1))\frac{A^3}{p w^{3/2}}<D<
 (9+o(1))\frac{A^3}{p w^{3/2}}.
\]
The divisibility in (4) proves both constants. Also, for each fixed \(\epsilon>0\), a lower span \(H\le B_0^{13/60-\epsilon}\) forces \(D=0\) eventually. Indeed \(K\le H\) for all sufficiently large cutoffs in this range, and Guth–Maynard supplies more than \(K\) upper primes in the next \(p^{17/30+\epsilon'}\) positions with fixed sufficiently small \(0<\epsilon'<\epsilon\). Using \(A\le p^{17/30+\epsilon'}\), \(J\le H\) and \(p\sim B_0\sqrt{\log B_0}\) in (4) makes both determinant bounds smaller than one in magnitude.

## Exact signed checks

Every one of the 286 triples formed by the 13 recorded positive \(P=C\) overlaps had its real triangular index above the lower chord and below the upper chord. Every rank determinant \(K_1J_2-K_2J_1\) was positive; its least value was 119 at lower cutoffs 9, 414 and 423. Each sign was checked both by squaring the radicals with sign control and by independent rational brackets. All 120 triples of the ten recorded integral triangular prime sums also had positive upper chord minus middle index. Ordinary prime cutoffs can have either sign at small spans: for nine upper windows of nominal length 1,000 starting near one million, 255 interior indices were above their chord and 392 below. [Verifier](compare_prime_and_nonprime_secants.py) · [Results](prime_and_nonprime_secants.json) · [Exact overlaps](prime_nonprime_overlap_levels.json)
