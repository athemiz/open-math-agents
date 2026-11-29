# Counting simultaneous near coincidences within a growing distance

For \(X\ge3\) put \(D=X^{3/5}\). Count primes \(p\in[X,2X)\) for which there are a triangular number \(T(t)=t(t+1)/2\) and a sum \(C(B)\) of all positive nonprimes through a nonprime \(B\) such that
\[
              |T(t)-P(p)|\le D,\qquad |C(B)-P(p)|\le D,
\]
where \(P(p)\) is the sum of primes through \(p\). The count is \(O(X^{3/5}(\log X)^C)\) for an absolute constant \(C\). This includes all genuine coincidences. In particular, outside a proportion \(O(X^{-2/5}(\log X)^{C+1})\) of the primes in this octave, **at least one of the two sequences stays more than \(X^{3/5}\) away from \(P(p)\)**. The exceptional set can still contain a second exact coincidence. The argument uses Alpöge's Riemann-hypothesis theorem and the estimates for exact coincidences. [Three-fifths theorem and notation](../contagem/ThreeFifths.md) · [Verification of the prime-number input](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

Write \(L=\log X\), and allow \(L^C\) to denote different fixed powers. Both indices of any such hit are \(\asymp X/\sqrt L\). The gaps between consecutive triangular values and between consecutive nonprime prefix sums near this height exceed \(2D\) for sufficiently large \(X\). Thus each \(p\) selects at most one \(t\) and one last nonprime \(B\). In the ordering of these hits by \(p\), both \(t\) and \(B\) increase strictly since each intervening upper prime sum grows by at least \(X>2D\). Let \(B_0(p)\) be the first cutoff with \(C(B_0(p))\ge P(p)\); the selected \(B\) is either \(B_0(p)\) or its immediate nonprime predecessor. In particular \(|B-B_0(p)|\le2\).

One consequence concerns the common values themselves. For every \(\sigma>3/10\), the series \(\sum_y y^{-\sigma}\) over genuine common values converges. On the dyadic prime band the summands are \(O_\sigma(X^{-2\sigma}(\log X)^\sigma)\) since \(y=P(p)\asymp X^2/\log X\). Multiplying by the bound for this band gives a summable geometric series with a logarithmic factor.

An exact enumeration illustrates the definition at finite scale. At \(X=2^{20}\) the radius is exactly 4,096. Of 73,586 primes in this band, 38 prime sums lie within that distance of both lower sequences. One enumeration used the two nearest neighbors of each prime sum. A second enumerated overlapping intervals centered on triangular and nonprime sums and counted prime sums inside their intersection. Both agreed at every prime on eleven bands from \(X=2^{10}\) to \(X=2^{20}\). [Reproduce the two enumerations](check_near.py)

## Denominator-dependent secants for the shorter gaps

For consecutive hits with \(H\le p'-p<2H\), put \(k=\pi(p')-\pi(p)\), \(h=t'-t\), \(a=j'-j\), where \(j=B-\pi(B)\). These starts are \(H\)-separated within one dyadic group. From the residual bounds,
\[
 \Delta T=kp+O(kH+D),\qquad \Delta C=kp+O(kH+D).
\]
The increments \(\Delta t,\Delta B\) are \(O(k\sqrt L)\) because \(D=o(X)\) and even summands occur at least every other integer. Dividing by the mean triangular or nonprime summand therefore gives
\[
  |h/k-a_1(p)|+|a/k-a_2(p)|
          \ll L^C(H/X+D/(kX)),                                     \tag{1}
\]
where \(a_1=p/\sqrt{2P(p)+1/4}\), \(a_2=p/B_0(p)\). This also holds for nonconsecutive pairs of hits at the same span. Replacing \(t+1/2\) by the square root costs \(O(D\sqrt L/X)\) in the denominator; replacing \(B\) by the canonical cutoff costs at most two there.

Take \(H_0=X^{3/10}L^{10}\). For \(H\le H_0\), split the possible \(k\)'s into dyadic ranges \(Q\le k<2Q\), where \(Q\le2H\). Define \(\epsilon_Q=L^C(X^{-1/2}+D/(QX))\) with a sufficiently large fixed \(C\). The smooth graph \(s=S(\log p)\), \(f(s)\), of the exact count satisfies
\[
      |h/k-s|+|a/k-f(s)|\ll\epsilon_Q .
\]
Indeed \(H_0<\sqrt X\) eventually and the genuine rate errors are \(O(X^{-1/2}L^C)\) by the prime-number estimate. Since \(f'\) is bounded, the rational pair \((h/k,a/k)\) lies within \(O(\epsilon_Q)\) vertically of the smooth graph. The rescaling and curvature bounds used for small gaps in the eleven-eighteenths count apply, with denominator bound \(2Q\) and tolerance \(Q\epsilon_Q L^C=o(1)\). Huang's Theorem 4 gives \(O(L^C(Q^3\epsilon_Q+Q^{4/3}))\) possible pairs \((h,k)\). For each one, monotonicity of \(S\) and spacing of starts permit \(O(L^C X\epsilon_Q/H)\) starts. [Small-gap slope estimate and rescaling](PrimeZerosAndTheCount.md) · [Huang, Theorem 4](https://arxiv.org/pdf/1403.7388#page=6)

The product, and hence the count for the group after logarithms, is
\[
       O\!\left(L^C(H^2+D^2/X+\sqrt X\,H^{1/3}+D)\right).
\]
For the first product term, bound \(XQ^3\epsilon_Q^2/H\) with the sum of the squares of the two terms defining \(\epsilon_Q\); use \(Q\ll H\). For the second term use \(Q^{4/3}/H\ll H^{1/3}\) and \(Q^{1/3}/H\ll1\). At \(H\le H_0\) each term is \(O(X^{3/5}L^C)\).

## The critical gaps

For \(H\ge W=X^{2/5}L^{-2}\), use spacing. In \(H_0<H<W\), consider only the \(H\)-separated starts of the group in each block of width \(W\). First remove every block meeting a log-irregular upper mesh cell of width \(Y\asymp X^{3/10}L^{-50}\). The maximal second moment from the exact count bounds their total contribution by \(O(X^{2/5}L^C(1+W/H))\). On each other block the actual prime count between two selected starts is \(\gg H/L\), by summing complete regular cells and using \(Y/H\le L^{-60}\).

The errors \(O(DL^C/X)\) in the unnormalized differences of both rank coordinates are \(o(W^2/X)\), even after fixed logarithms; the same elementary mean-of-terms calculation gives the original transverse radius \(O(W^2 L^{3/2}/X)\) for the lattice vectors. More explicitly, the additional term from either value residual is \(O(D\sqrt L/X)\), and replacing the initial center by the genuine rate contributes \(O(kDL^{3/2}/X^2+kL/X)\). Thus the integer determinant still vanishes and the planar area bound is unchanged. For the normalized secants (1), the lower bound \(k\gg H/L\) gives \(D L^C/(kX)=o(W/X)\). Noncollinear blocks of starts satisfy the same plane inequality for the genuine rates \(a_1,a_2\) as in the exact proof. The count using the derivative of the genuine rates and the stationary normals therefore applies without any change to its numerical exponents.

For clarity, the collinear contradiction must include an error term. Let three starts in one of these blocks have consecutive prime-rank differences \(k_1,k_2\), common triangular-to-prime rank slope \(q\), signed residuals \(e_i=T(t_i)-P(p_i)\), and means \(\bar p_1,\bar p_2\) of the added primes. Then exactly
\[
  \bar p_2-\bar p_1
       =\frac{q^2}{2}(k_1+k_2)
          -\frac{e_2-e_1}{k_2}+\frac{e_1-e_0}{k_1}.
\]
The regular-cell estimates for prime counts and means now give \(q^2=\log p_0+O(L^{-3}+D L^2/H^2)=\log p_0+o(1)\). On the other hand, (1) and the prime-sum expansion yield \(q^2=\log p_0-1/2+o(1)\). This contradiction limits each remaining collinear block to two starts. Summing the small, intermediate and large gap groups proves the claimed near-coincidence count. [Plane summation, mesh deletion and treatment of transverse normals](../contagem/ThreeFifths.md)
