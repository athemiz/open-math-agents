# Prime counts between two coincidences with an intermediate triangular nonprime sum

Put \(T(v)=v(v+1)/2\), \(P(b)=\sum_{p\le b}p\) over primes, \(C(b)=T(b)-P(b)\), and \(j(b)=b-\pi(b)\). Take positive nonprime cutoffs, so \(C\) strictly increases with \(j\). A full coincidence satisfies \(T(t)=C(B)=P(p)\), where \(p\) is prime. Write \(k=\pi(p)\) and \(m=k-\pi(B)\).

Suppose two full coincidences have lower cutoffs \(B_0<B_2\), and that **at least one** nonprime cutoff strictly between them gives a triangular value of \(C\). Set \(K=k_2-k_0\), \(Q=\pi(B_2)-\pi(B_0)\), and \(L=\log B_0\). For \(Q>0\) and sufficiently large \(B_0\),
\[
 \left(\frac KQ\right)^2\ \ge\ \frac{\log L+\log\log L}{4}-O(1).                 \tag{1}
\]
There is also a local condition that does not use either upper prime sum. If three nonprime-prefix sums are triangular in a span \(H=B_2-B_0\) with \(H^3=o(B_0)\), its prime density satisfies
\[
 \frac{1/2-o(1)}{\log B_0}\ \le\ \frac{Q}{H}\ \le\ \frac{2+o(1)}{\sqrt{\log B_0\,\log\log B_0}}.
\]
These estimates apply along any sequence of such triples with \(B_0\) tending to infinity. The implied constant in (1) is absolute. In particular if \(m_2\le m_0\), the outer coincidences must be **consecutive among all triangular nonprime-prefix sums** once \(B_0\) is large. The intermediate value in (1) need only belong to two sequences. Its prime-prefix status and the number of primes at its upper endpoint play no role. For every sufficiently large repeated \(m\), the only possible two occurrences therefore bound a gap in that two-sequence list. An isolated full coincidence at a new value of \(m\) remains possible. [Previous fixed-count theorem](MultiplicityByPrimeIntervalLength.md)

## Exact interpolation at an arbitrary cut

For any three increasing nonprime cutoffs let \(x_i=j(B_i)-j(B_{i-1})>0\), \(q_i=\pi(B_i)-\pi(B_{i-1})\), \(J=x_1+x_2\), and \(Q=q_1+q_2\). Choose two real numbers \(t_0,t_2\). Define
\[
 t_*=(x_2t_0+x_1t_2)/J,\quad e_i=T(t_i)-C(B_i)\ (i=0,2),\quad D=(t_2-t_0)^2-J^2.
\]
Let \(L_1=P(B_1)-P(B_0)-q_1B_0\) and \(R_2=q_2 B_2-P(B_2)+P(B_1)\). These are total prime distances from the outside ends in the first and second pieces. Then
\[
\frac{2J^2}{x_1x_2}\left[T(t_*)-C(B_1)-\frac{x_2e_0+x_1e_2}{J}\right]
=\frac J{x_1}\{2L_1-q_1(q_1+1)\}+\frac J{x_2}\{2R_2-q_2(q_2-1)\}-D .        \tag{2}
\]
Expand the triangles and use \(B_i-B_{i-1}=x_i+q_i\). The equality also holds for \(q_i=0\); its cleared version is the Lean theorem `lower_edges_interpolation`. [Lean source](DistanciasEmAcertosColineares.lean)

For \(B_0\ge4\), distances from either outside endpoint to its ordered primes are at least \(1,3,7,9,13,15,\ldots\). Indeed the distances are positive, odd primes are separated by at least two, and among any six consecutive integers at most two are coprime to six. Thus twice the sum of \(q\) distances is at least \(3q^2-2q+(q\bmod 2)\). Subtracting either \(q(q+1)\) or \(q(q-1)\) leaves at least \(2\max(q-1,0)^2\). By Cauchy–Schwarz the two weighted braces in (2) together are at least \(2\max(Q-2,0)^2\).

In particular choose \(t_i=\rho(B_i)=T^{-1}(C(B_i))\) using the nonnegative inverse. If \(D<2\max(Q-2,0)^2\), then **at every intermediate nonprime cut the real triangular index lies strictly below the chord in the nonprime index**. The ordinate difference in the value \(T\) is at least \(x_1x_2[2\max(Q-2,0)^2-D]/(2J^2)\). There is an opposite curvature test. For a segment of length \(x+q\) let \(A_L=L-q(q+1)/2\), \(A_R=R-q(q-1)/2\), using the left and right distance sums of its \(q\) primes. Then \(L+R=q(x+q)\), hence \(A_L+A_R=xq\). In terms of positions in the segment, these are the counts of prime/nonprime pairs in the two possible orders. Consequently, if \(M\) is the weighted sum of braces in (2), \(2JQ-M\) is the identical weighted expression for the two **inward** distances, measured from \(B_1\). Both satisfy the same lower bound \(F=2\max(Q-2,0)^2\). If \(D>2JQ-F\), then **all interior real triangular indices lie strictly above the chord**. Both finite criteria apply to arbitrary nonprime endpoints with their real triangular indices.

## A uniform logarithmic lower bound for the distance sums

For the \(i\)-th nearest prime on either side of an endpoint, a length \(y=d_i+1\) suffices to contain \(i\) primes. For \(i\ge3\), Brun–Titchmarsh first gives \(y\ge i\log i/2\), then \(d_i\ge i(\log i+\log\log i-\log 2)/2-1\). Summing this inequality gives a lower bound \(q^2(\log q+\log\log q-c)/2\) for either brace in (2), for an absolute \(c\) and \(q\ge3\). For the double logarithm sum over \(i>\sqrt q\); the discarded indices have total weight \(O(q)\). Each brace is also nonnegative. [Montgomery and Vaughan, The large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Let \(F(q)=q\sqrt{\max(0,\log q+\log\log q-c)}\) for \(q\ge3\), and \(F(q)=0\) otherwise. Cauchy–Schwarz bounds the total of the weighted braces below by \((F(q_1)+F(q_2))^2/2\). To see this is uniform even near the ends, put \(g(v)=\sqrt{v+\log v-c}\) on its positive range. For \(\sqrt Q\le q\le Q\), \(g(\log Q)-g(\log q)=O(\log(Q/q)/\sqrt{\log Q})\) by differentiation. The sum of \(q_i\log(Q/q_i)\) is at most \(Q\log 2\), with zero terms interpreted by continuity. Terms with \(q_i<\sqrt Q\) lose at most \(2\sqrt Q\,g(\log Q)\). Squaring yields the uniform lower bound
\[
 \frac{Q^2}{2}\bigl(\log Q+\log\log Q-O(1)\bigr)                                  \tag{3}
\]
for large \(Q\), including cuts with no primes in one piece. The same lower bound holds for the complementary expression \(2JQ-M\).

## Three nearby triangular nonprime-prefix sums

Suppose the three cutoffs themselves satisfy \(T(t_i)=C(B_i)\) with integral \(t_i\). Write \(H=B_2-B_0\). Whenever \(H^3=o(B_0)\), all sufficiently large such triples satisfy \(t_1=t_*\). Indeed each ratio \((t_i-t_{i-1})/x_i\) is the mean of the new nonprimes divided by the mean of the new triangular summands. It equals \(B_0/(t_0+1/2)+O(H/B_0)\), since \(t_0\sim B_0\) and \(t_2-t_0=O(H)\). Unequal fractions with these denominators differ by at least \(1/H^2\), which proves the equality. Thus (2) yields the two-sided necessary condition
\[
 W(Q)\le D\le 2JQ-W(Q),\qquad
 W(Q)=2\max(Q-2,0)^2.
\]
For unbounded \(Q\) the same sandwich holds with the sharper lower bound (3) in place of \(W(Q)\).

In fact the outer mean ratio gives \(D/J^2=1/L+O(1/L^2)\). Use \((t_0+1/2)^2=B_0^2+B_0-2P(B_0)+1/4\) and \(2P(B_0)/B_0^2=1/L+O(1/L^2)\). Thus for unbounded \(Q\),
\[
 (Q/J)^2(\log Q+\log\log Q-O(1))\le (2+O(1/L))/L.
\]
In particular \(Q/H\le(2+o(1))/\sqrt{L\log L}\) for these triples. For the conversion, \(\Delta t/J=1+(1+o(1))/(2L)\) implies \(J\ge(2-o(1))L\) by integrality. If \(Q/H\ge1/\sqrt{L\log L}\), then \(Q\gg\sqrt{L/\log L}\), so \(\log Q\ge(1/2-o(1))\log L\). Otherwise the asserted bound already holds. The other side gives \(Q/J\ge D/(2J^2)=(1+O(1/L))/(2L)\), and \(Q/H=(Q/J)/(1+Q/J)\) gives the claimed lower density. Thus either too many or too few primes in an interval of this size exclude a third triangular nonprime sum between two such endpoints.

## A finite integrality test

Suppose the two outer cutoffs have integral triangular indices and zero residuals. Let \(d=\gcd(J,t_2-t_0)\). At an intermediate triangular cutoff the determinant \(h=J(t_*-t_1)=x_1(t_2-t_0)-J(t_1-t_0)\) is a multiple of \(d\). Its absolute value is at most \(2J|T(t_*)-C(B_1)|/(2t_0+1)\) by monotonicity of the triangular index and the exact difference of two triangles. Since \(0\le M\le 2JQ\), (2) and \(x_1x_2\le J^2/4\) imply the following sufficient condition for collinearity at *every* intermediate triangular cutoff:
\[
 J\max\{|D|,|2JQ-D|\}<4d(2t_0+1).
\]
The bound can be tightened by replacing the maximum by \(\max(|W(Q)-D|,|2JQ-W(Q)-D|)\). Under this test either of the strict curvature criteria excludes every interior hit. Even without strict curvature, any interior hit can occur only at a multiple of \(J/d\) nonprime steps from \(B_0\). All inputs are integers obtained from the two outer cutoffs.

## A lower bound on the span if the index loss fails to increase

This consequence uses only triangular nonprime sums. Write \(s_i=B_i-t_i\) for the index loss. Suppose \(s_2\le s_0\) at two outer integral anchors with \(B_0\ge4\). Then \(n=t_2-t_0-J\ge Q\), and \(n>0\). Indeed the positive real inverse triangular index increases by strictly more than one per nonprime step after \(B_0\): the next summand exceeds \(\rho(B)+1\), because \(\rho(B)<B\). Consequently
\[
 D=n(2J+n)>2JQ.
\]
The real curve lies strictly above the chord at every interior cutoff, regardless of span. If an interior triangular nonprime sum exists, the determinant there is nonzero. The finite integrality test gives the effective inequality
\[
 JD\ \ge\ 4\gcd(J,t_2-t_0)(2t_0+1).                                      \tag{4}
\]
In particular the outer cutoffs with an intermediate triangular nonprime sum and nonincreasing index loss must satisfy
\[
 H\ \ge\ (2-o(1))\bigl(\gcd(J,t_2-t_0)\,B_0\log B_0\bigr)^{1/3}.
\]
For \(H\le B_0/L^2\), the outer ratio of mean summands is \(B_0/(t_0+1/2)+O(H/B_0)\); thus \(D/J^2=1/L+O(1/L^2)\), and (4) proves the assertion since \(H\ge J\) and \(t_0\sim B_0\). For larger \(H\), \(d\le H\) and \(H^2/(B_0L)\to\infty\) already suffice. In particular the logarithmic gain in the span applies even when the two full prime sums are unknown.

## Two full outer coincidences

Take \(r=K/Q\), with \(0<r\le\sqrt{\log L}\); larger slopes already satisfy (1). The two outer hits have equal values of \(k-r\pi(B)\) by definition. The two-endpoint confinement argument gives \(B_2/B_0\to1\), \(H\le\exp((2+o(1))r\sqrt L)=B_0^{o(1)}\), and \(p_2-p_0\le p_0^{3/5}\). Briefly, \(k\sim B/\sqrt{\log B}\) dominates \(r\pi(B)\) uniformly for \(B\ge B_0\). The increase in the upper prime sum equals the increase in the lower nonprime sum, so \(K\sim H/\sqrt L\) while \(Q\le2H/\log H\). The last span bound uses the prime number theorem in intervals of length \(p_0^{3/5}\). [Two-endpoint proof](MultiplicityByPrimeIntervalLength.md) · [Guth and Maynard, Corollary 1.3](https://arxiv.org/abs/2405.20552)

Put \(a=(t_2-t_0)/K\), \(b=J/K\). The ratios of mean summands on the entire interval give \(a=p_0/(t_0+1/2)+O(p_0^{-1/3})\) and \(b=p_0/B_0+O(p_0^{-1/3})\). Thus
\[
 E=D/K^2=a^2-b^2=1+O((\log L)/L),\qquad a-b\sim 1/(2\sqrt L).
\]
For the first equality with error use \(p_0^2/(t_0+1/2)^2=\log p_0+O(1)\), multiply by \(1-(t_0+1/2)^2/B_0^2=1/L+O(1/L^2)\), and use \(\log p_0=L+\tfrac12\log L+O(1)\). The positive integer \(K(a-b)\) then gives \(K\ge(2-o(1))\sqrt L\), hence \(Q\gg\sqrt{L/\log L}\). An intermediate triangular nonprime sum forces collinearity and hence (3). Divide by \(Q^2\) to obtain
\[
 r^2 E\ge\tfrac12(\log Q+\log\log Q-O(1))
       \ge\tfrac14(\log L+\log\log L)-O(1),
\]
which proves (1) since \(r^2|E-1|=o(1)\). In the repeated-count case \(K=Q\), (2)–(3) moreover give the pointwise value deficit
\[
 T(t_*)-C(B_1)\ \ge\ \frac{x_1x_2}{J^2}\,Q^2
 \left(\frac{\log Q+\log\log Q}{4}-O(1)\right)
\]
for **every** interior nonprime cutoff. No additional primality or integrality condition is imposed on this cutoff.

The interpolation and its complementary sum were checked at 58,020 interior cuts using true primes immediately beyond 36 trillion. These tests use real triangular indices at the ends. [Two-sided numerical checks](LowerChordControls.md) · [Upper triangular prime-prefix obstruction](SlidingPrimeIntervalAtFixedCount.md)
