# The joint prime moment excludes the remaining low intervals for defect 4096

For either start of the ranks, let \((n,k,w)\) be the primitive direction, with \(n\) the primitive difference of the triangular and nonprime ranks. Consider the integer defect \(h=2n(w-n)-k^2\). For \(31\le\log B\le120\) and \(h\le4096\), the existing rank calculation for \(11\le n\le31\) leaves 261 closed intervals. They merge into 13 closed intervals, one per direction. **Every one of the 13 intervals is excluded by the joint prime moment.** The certificate uses 12 cells at the lower cut \(B\) and six at the upper cut \(p\). The smallest separation between the analytic enclosure and the required interval is greater than \(3.1718308055\cdot10^{-10}\). The separate result for \(n\le10\) on this band applies to both starts. [Input cells](../direcoes-do-encontro/defect-low.json), [joint-moment identities and first ten directions](JointPrimeMoment.md), [certificate](small-defect-moment.json)

## Bounding the count and first moment together

Write \(L=\log x\), \(E(x)=\pi(x)-\operatorname{li}(x)\), and \(I(x)=x^{-2}\int_2^x E(y)\,dy\). Integration of \(\pi\) gives \(H(x)=\pi(x)/x-P(x)/x^2\). Since \((\operatorname{li}(x^2))'=x/\log x\), partial summation gives the exact relations
\[
\begin{aligned}
 H(x)&=\frac{\operatorname{li}(x)}x-\frac{\operatorname{li}(x^2)}{x^2}+I(x)+\frac{c}{x^2},\\
 \frac{P(x)}{x^2}&=\frac{\operatorname{li}(x^2)}{x^2}+\frac{E(x)}x-I(x)-\frac{c}{x^2},\qquad
 c=\operatorname{li}(4)-2\operatorname{li}(2).
\end{aligned}
\]
The pointwise error \(E(x)/x\) cancels in \(H\). For the smooth functions use the series
\[
 A(v)=\log v+\sum_{m\ge1}\frac{v^m}{m\,m!},\qquad \operatorname{li}(e^v)=\gamma+A(v),\qquad 0<\gamma<1.
\]
The constant error is below \(20/x^2\) in the mass and lies between \(-20/x^2\) and \(1/x+20/x^2\) in the moment. Indeed \(|c|<11\) follows by using the same series at \(v=\log2,\log4\), with \(\sum_{m\ge1}v^m/(m\,m!)\le e^v-1\) and \(|\log v|<1\). For \(2\le y\le2657\), this estimate gives \(0<\operatorname{li}(y)<y+3\), so \(\int_2^{2657}|E(y)|\,dy<2\cdot10^7\). Positivity follows from \(A(\log 2)>0\) and monotonicity.

For \(L\le43.5\), Büthe gives \(E(x)<0\) and
\[
 -E(x)/x\le x^{-1/2}\sum_{j=1}^3 b_j/L^j,
 \qquad (b_1,b_2,b_3)=(1.95,3.9,19.5).
\]
On \([1500,x]\), differentiation of \(y^{3/2}/\log^j y\) gives a bound on the integral since \(\log1500>7\). Hence
\[
 -I(x)\le 2\cdot10^7/x^2+x^{-1/2}\sum_{j=1}^3\frac{b_j}{(3/2-j/7)L^j},\qquad I(x)\le0.
\]
The cutoff is safe since \(e^{43.5}<10^{19}\). [Büthe, Theorem 2, (1.9) and (1.10)](https://arxiv.org/pdf/1511.02032#page=2)

For intervals above this first band, use \(|E(x)|\le a\sqrt{x}\log x\). Set \(a=1/24\) when the entire interval lies below \(e^{59}\), since Johnston gives \(1/(8\pi)<1/24\) through \(1.101\cdot10^{26}\) for \(x\ge2657\). The other intervals use \(a=1\) from Johnston's Theorem 4.1 and Table 2, which cover \(x\le e^{62}\). Integration gives
\[
 |I(x)|\le 2\cdot10^7/x^2+(2/3)a L x^{-1/2}.
\]
The early integral bound also covers any portion below the lower threshold of the pointwise estimate. All radii decrease for \(L\ge31\). [Johnston, Corollary 3.3 and Theorem 4.1 and Table 2](https://arxiv.org/pdf/2109.02249#page=8)

## Checking the closed intervals

The smooth functions \(U(v)=e^{-v}A(v)\), \(M(v)=e^{-2v}A(2v)\), and \(U(v)-M(v)\) decrease for \(v\ge31\). The inequality \(A(v)>e^v/v\) starts at 31 by the series check and persists because the difference has derivative \(e^v/v^2\). This proves monotonicity of \(U\) and \(M\). For the difference, \(e^vA(v)-2A(2v)\) starts positive at 31, and its derivative is \(e^v(A(v)-e^v/v)>0\). Thus \((U-M)'=2M-U<0\). The verifier evaluates these functions at the endpoints. In the series for \(A\), all terms after \(\log v\) are positive. The tail after 400 terms is less than twice the first omitted term since all arguments are at most 124. Arithmetic is directed at 46 decimal digits. The elementary logarithm and exponential use the adjacent representable numbers around their correctly rounded values. Subsequent interval calculations use fractions and integer square roots.

For each direction the verifier uses the two exact quadratic expressions for \(H(B)\) and \(H(p)\) and their respective anchor errors from the preceding joint-moment note. Mass intervals give \(t/B\) and bound \(q=p/B\) by six outward substitutions in \(q^2,2P(p)/p^2=1+1/B-2P(B)/B^2\), starting from \(1<q<10\). This brackets \(t/p\) through \(((t+1/2)/p)^2=2P(p)/p^2+1/(4p^2)\). The corrections using \(1/B\) and \(1/p\) are bounded with \(1/B<10^{-13}\) for \(\log B\ge31\). Each direction is excluded once the two moment enclosures are disjoint at either cut. Every successful interval includes both endpoints. [Prior exact identities](JointPrimeMoment.md), [verifier](check_small_defect_moment.py)

Run `python -B work/conjectura-nov29/raios-dos-postos/check_small_defect_moment.py` from the repository root to replay the saved certificate. Pass `--write` to regenerate it.
