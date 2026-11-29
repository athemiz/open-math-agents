# A power bound for repeated sums of logarithmic indices

Write \(T(t)=t(t+1)/2\), let \(P(u)\) be the sum of primes through \(u\), and put \(C(B)=T(B)-P(B)\). At a genuine lower coincidence \(C(B)=T(t)>0\), with \(B\ge4\) nonprime, take the first prime \(p\) for which \(P(p)\ge T(t)\). Define
\[
r=\frac{2p+1}{2t+1},\qquad f_0=\frac{2t+1}{4(B-t)}.
\]
Fix an integer \(H\ge1\), and count only pairs \((r,f_0)\) for which the two reduced denominators are at most \(H\). The total number of distinct pairs with \(r\le R\) is
\[
O_H\bigl((1+\log R)^{2/3}\bigr),
\]
and the total number of distinct pairs arising with \(p\le X\) is \(O_H((1+\log\log X)^{2/3})\) as \(X\to\infty\). The result applies to first crossings whether or not the prime sum attains the target. A pair can arise at several cutoffs. [Earlier qualitative bound](SidonWindows.md) · [Smooth expansion at genuine cutoffs](FullExpansion.md)

## The third term of the integer expansion

Put \(Q=\operatorname{lcm}(1,\ldots,H)\), \(s=Q^2\), and \(k=s(r^2-f_0)\). Both \(k\) and \(z_k=Qr\) are integers. The full expansion gives
\[
\frac{k}{s}=\log r+\frac34-\frac{A}{r^2}-\frac{B\log r+C}{r^4}
   +O\left(\frac{(1+\log r)^2}{r^6}\right),
\qquad A=\frac7{16},\quad B=\frac3{16},\quad C=\frac7{32}.
\]
Here \(B,C\) in the coefficient display are constants of the expansion, distinct from the lower cutoff and the nonprime sum. Let \(x_k=\exp(k/s-3/4)\). Exponentiating gives
\[
x_k=r-\frac A r+\frac{A^2/2-B\log r-C}{r^3}
       +O\!\left(\frac{(1+\log r)^2}{r^5}\right).
\]
In particular \(r-x_k=A/x_k+O((1+\log x_k)/x_k^3)\). Substitute this in the reciprocal and logarithm of \(r\) in the last display to obtain
\[
z_k=Q\left(x_k+\frac A{x_k}+\frac{B\log x_k+C_*}{x_k^3}
             +O\!\left(\frac{(1+\log x_k)^2}{x_k^5}\right)\right),
\qquad C_*=C-\frac{3A^2}{2}=-\frac{35}{512}.              \tag{1}
\]
The error is uniform over the actual pairs. For sufficiently large occupied \(k\), \(z_k\) is the unique integer within the stated distance of \(Qx_k\), and therefore determines both \(r\) and \(f_0\). A bounded range of \(k\) contains only finitely many pairs, since the expansion gives \(k=s(\log r+O(1))\) when \(r\) is large and \(r^2\sim\log p\) as \(p\) grows.

## The determinant excludes three rows and three columns

There is a constant \(c_H>0\) such that, for all sufficiently large \(k\), an occupied set cannot contain all nine positions
\[
k+a_i+b_j\qquad(1\le i,j\le3),
\quad 0\le a_1<a_2<a_3\le W,\quad 0\le b_1<b_2<b_3\le W,
\quad W\le c_H k.                                      \tag{2}
\]
The offsets are integers. Different pairs of offsets are allowed to give the same position. Consider the integer determinant of \(M_{ij}=z_{k+a_i+b_j}\), and abbreviate \(x=x_k\). For a real exponent \(\lambda\) let \(u_\lambda=(\exp(\lambda a_i/s))_i\) and \(v_\lambda=(\exp(\lambda b_j/s))_j\). Write \(u'_{-3}=(a_i e^{-3a_i/s})_i\), \(v'_{-3}=(b_j e^{-3b_j/s})_j\). With \(L_x=B\log x+C_*\), (1) gives the matrix expansion
\[
\frac{M}{Q}=x u_1v_1^\top+A x^{-1}u_{-1}v_{-1}^\top
 +x^{-3}\left(L_xu_{-3}v_{-3}^\top+\frac B s(u'_{-3}v_{-3}^\top+u_{-3}(v'_{-3})^\top)\right)
 +\mathcal E,                                          \tag{3}
\]
where every entry of \(\mathcal E\) is \(O_H(x^{-5}(1+k+W)^2)\). This follows directly from the error in (1) at \(x\exp((a_i+b_j)/s)\). The positive offsets do not enlarge the inverse fifth power.

Put \(D_a=\det[u_1,u_{-1},u_{-3}]\) and \(D'_a=\det[u_1,u_{-1},u'_{-3}]\), and define \(D_b,D'_b\) correspondingly. By multilinearity in the columns of (3), any term with two columns from the first rank-one summand, or two from the second, is zero. The only terms of order \(x^{-3}\) use one column from each of the orders \(x,x^{-1},x^{-3}\). The other nonzero terms use a remainder entry or have combined order at most \(x^{-5}\). Applying the rank-three determinant identity to each of the three pieces of order \(x^{-3}\) yields
\[
\det M =Q^3 A x^{-3}D_aD_b\left[L_x+
   \frac B s\left(\frac{D'_a}{D_a}+\frac{D'_b}{D_b}\right)\right]
   +O_H\left(x^{-5}(1+k+W)^6 e^{C_H W}\right) .           \tag{4}
\]
For the error bound, every entry of any of the finite rank-one pieces after removing its power of \(x\) is \(O_H((1+k+W)^2e^{C_H W})\). The determinant of each remaining choice of three columns is bounded by six times the product of these entry bounds. This also controls terms with more than one remainder column.

For the lower bound on the principal term, set \(w_i=e^{-2a_i/s}\). Factoring \(e^{a_i/s}\) from row \(i\) expresses \(D_a\) as the Vandermonde of the \(w_i\), times \(\exp(\sum_i a_i/s)\). Since the \(a_i\) are distinct integers in \([0,W]\), every absolute difference of \(w_i\) is at least \((e^{2/s}-1)e^{-2W/s}\). Consequently \(|D_aD_b|\gg_H e^{-12W/s}\). The upper bound \(|D_aD_b|\ll_H e^{C_H W}\) follows from the entries.

The ratio \(D'_a/D_a\) is the order-two divided difference at the \(w_i\) of \(G(w)=-(s/2)w^2\log w\), by the same row factors and by replacing the last Vandermonde column. The mean-value formula gives \(G''(\xi)/2=-(s/2)\log \xi-3s/4\), for \(\xi\) between the extreme nodes. Thus
\[
a_1-3s/4\le D'_a/D_a\le a_3-3s/4,
\]
with the identical assertion for \(b\). It follows that the bracket in (4) is at least \(B\log x+C_*-3B/2\), and is \(O_H(1+k+W)\). In particular it is positive of order at least \(k\) for sufficiently large \(k\). This uses the positive logarithmic coefficient \(B=3/16\) in (1).

As \(\log x=k/s-3/4\), choosing \(c_H>0\) sufficiently small makes the remainder in (4) smaller than half the absolute principal term for every \(W\le c_Hk\). Explicitly their ratio is \(O_H((1+k+W)^6e^{-2k/s+(C_H+12/s)W})\). The upper bound for the principal term is \(O_H((1+k+W)e^{-3k/s+C_H W})\), which tends to zero uniformly after the same choice or a reduction of \(c_H\). The integer determinant would therefore have absolute value strictly between zero and one, proving (2).

## Counting occupied indices

Take a block \(I=[L,L+N-1]\) of integers, for \(L\) large and \(1\le N\le c_H L\). Let \(A_I\) be its set of occupied indices. Form a bipartite graph with left vertices \(a\in\{0,\ldots,N-1\}\), right vertices \(b\in\{0,\ldots,2N-2\}\), and an edge when \(L+b-a\in A_I\). Each left vertex has exactly \(|A_I|\) neighbors, because each occupied index supplies one right vertex in the specified range. Thus the graph has \(N|A_I|\) edges.

Three distinct left vertices and three distinct right vertices with all edges present would give (2). Indeed let \(a_{\max}\) be the largest of the three left vertices and \(b_{\min}\) the smallest right vertex. Take the base point \(k=L+b_{\min}-a_{\max}\in I\), with row offsets \(a_{\max}-a\) and column offsets \(b-b_{\min}\). The maximum sum of offsets is at most \(N-1\) because all nine positions lie in \(I\), and each set of offsets consists of three distinct nonnegative integers. In particular their individual sizes are at most \(N-1\le c_H k\), a contradiction.

For each right vertex of degree \(d_b\), count its triples of distinct left neighbors. Each triple of left vertices has at most two common right neighbors, so \(\sum_b\binom{d_b}{3}\le2\binom N3\). Since \((d_b-2)_+^3\le6\binom{d_b}{3}\), Hölder's inequality gives \(\sum_b d_b=O(N^{5/3})\). This is the elementary \(K_{3,3}\) count. Comparing with the edge total gives \(|A_I|=O(N^{2/3})\). Each dyadic octave of indices can be partitioned into \(O_H(1)\) such blocks. The geometric sum yields \(O_H(K^{2/3})\) occupied indices up to \(K\). Finally \(k=s(\log r+O(1))\) and \(r^2\sim\log p\) give the two stated counts.
