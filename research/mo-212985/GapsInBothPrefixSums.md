# Consecutive triangular values separated from both prefix sums

Let \(T(t)=t(t+1)/2\), \(U_i=\sum_{j=1}^i p_j\) for the successive primes \(p_j\), and \(C(b)=T(b)-\sum_{p\le b}p\). Write \(L=\log X\), \(\log_j\) for the iterated natural logarithms, and

\[
 F=\frac{\log L\,\log_3 L}{\log_2 L}.
\]

Fix \(\eta>0\). In every interval of at least \(X^\eta\) consecutive triangular indices in \([X,3X]\), for sufficiently large \(X\), there is a subinterval of \(\gg_\eta \sqrt L F\) consecutive indices \(t\) such that

\[
 \min_i |T(t)-U_i|\gg_\eta L F^2.
\]

The factor \(F\) grows without bound. A single step between consecutive prime prefixes spans only order \(\sqrt L\) triangular indices at this scale, so the assertion concerns several consecutive prime sums.

There is a simultaneous version. For each fixed \(\epsilon>0\), in every sufficiently large physical lower-cutoff interval \([X,X+H]\) with \(X^{17/30+\epsilon}\le H\le X\), one can find a run of \(\gg\sqrt L F\) consecutive triangular indices with

\[
 \min_{b\ge1}|T(t)-C(b)|\gg H/L,\qquad \min_i |T(t)-U_i|\gg L F^2 .
\]

Here the triangular values in the run lie between lower prefix sums from the stated physical interval. The same statement holds for almost all starts with the smaller widths and the exceptional-set estimate of the lower-block theorem. A second isolated common value outside these runs remains possible. [Lower-block theorem](EmptyBlocksInShortIntervals.md)

## Locating a prime gap at the required ranks

At \(t\asymp X\), the prime cutoff where \(U_i\) crosses \(T(t)\) satisfies \(p_i\sim t\sqrt{\log t}\), by the prime number theorem and partial summation. Across any \(W\ge X^\eta\) such indices the change in target is of order \(WX\) and each upper prime increment is of order \(X\sqrt L\). The prime ranks at the one-quarter and three-quarter points are therefore separated by \(\gg W/\sqrt L\) ranks. Both have the same order of rank separation from the outside boundaries. Their physical interval has at least as much length, since the primes are distinct integers.

Use \(z=\lfloor c_\eta L\rfloor\) with \(0<c_\eta<\eta/4\). The residue covering of Ford, Green, Konyagin, Maynard and Tao gives \(G_0=\lfloor c'_\eta L F\rfloor\) consecutive offsets, each covered by a class modulo a prime at most \(z\). The product of those primes is at most \(\exp((1+o(1))z)\). The Chinese remainder theorem places the covered offsets inside the physical interval between the two interior primes. Every covered integer exceeds all covering primes, so all are composite. Let \(p_i,p_{i+1}\) enclose them. Then \(p_{i+1}-p_i\ge G_0\) and there are ample ranks on either side inside the original triangular window. This step uses the paper's residue covering bound, which permits translation into prescribed intervals. [Ford et al., definition of \(Y(x)\) and its lower bound following Lemma 1.1](https://www.ford126.web.illinois.edu/wwwpapers/primegaps2.pdf)

## Four blocks around the gap

Set \(K=\lfloor G_0/(100L)\rfloor\) and \(D=\lfloor G_0 K/100\rfloor\). Consider four blocks of \(K\) prime ranks whose left endpoints are

\[
 i-4K,\quad i-2K,\quad i+K,\quad i+3K .
\]

Suppose each block contains a rank \(j\) with \(U_j=T(t_j)+e_j\), \(|e_j|\le D\). For any two selected ranks \(a<b\), the slope \((t_b-t_a)/(b-a)\) equals the mean of \(p_{a+1},\ldots,p_b\), adjusted by \((e_a-e_b)/(b-a)\), divided by \((t_a+t_b+1)/2\).

Write \(p=p_i\), and let \(t_*=(\sqrt{8U_i+1}-1)/2\). All primes in the four blocks differ from \(p\) by \(O(p^{3/5})\). Indeed, intervals of length comparable to \(p^{3/5}\) on either side contain \(\gg p^{3/5}/\log p\) primes, whereas \(K\) is polylogarithmic. Also \(|t_j-t_*|=O(K\sqrt L+D\sqrt L/p)\), by subtraction of triangular values. Thus all secant slopes are within \(o(p^{-3/10})\) of \(p/(t_*+1/2)\). Their denominators are at most \(8K\); two distinct slopes would differ by at least \(1/(8K)^2\). The four integer points lie on a single line of slope \(\lambda\), with \(\lambda^2=(1+o(1))L\). [Guth–Maynard, Corollary 1.3](https://arxiv.org/html/2405.20552v2#S1)

Call the four selected ranks \(a<b<c<d\). The mean of the primes in \((c,d]\) exceeds the mean of the primes in \((a,b]\) by at least \(p_{i+1}-p_i\). On the line \(t_j=t_a+\lambda(j-a)\), the same difference of means is

\[
 \frac{\lambda^2}{2}(c+d-a-b)
   +\frac{e_d-e_c}{d-c}-\frac{e_b-e_a}{b-a}
 \ \le\ 6K\lambda^2+4D/K<G_0 .
\]

Here both denominators exceed \(K\) and \(c+d-a-b\le12K-2\). The contradiction leaves at least one whole block of \(K\) prime sums farther than \(D\) from **every** triangular value. Between the midpoints of the two prime-prefix gaps immediately outside that block, the nearest prime sum always belongs to the block, with ties allowed. This value interval has length \(\asymp KX\sqrt L\), and supplies \(\gg K\sqrt L\) consecutive triangular indices. This proves the first assertion.

For the simultaneous assertion, use the known block of \(\gg\sqrt H\) consecutive physical lower cutoffs where all \(C(b)\) miss every triangle by \(\gg H/L\). Its endpoints can be taken at nonprimes. At least half of the physical cutoffs, up to rounding, are even nonprimes. The endpoint sums differ by \(\gg X\sqrt H\). Between them there are therefore \(\gg\sqrt H\) consecutive triangular indices. For every one of these indices, a nearest lower prefix is inside the block by monotonicity. These indices are comparable to \(X\), and the width is polynomial in \(X\) even in the almost-all range \(H\ge X^{2/15+\epsilon}\). Apply the first assertion with a fixed smaller exponent, adjusting the dyadic scale by a bounded factor.

## Exact checks at two heights

In the earlier example near \(10^{12}\), the 51 triangular indices 1,005,657,780,926 through 1,005,657,780,976 lie between the certified lower sums. Every triangle in that interval has distance at least 1,728,606,673 from all lower sums. Nine upper prime prefixes lie between the two end targets and none is triangular. For 25 of the 51 triangles, the distance to the nearest prime sum is at least one quarter of the prime step containing it. These counts use the actual bracketing prime prefixes for each triangle. [Exact brackets](joint248_brackets.json)

At the lower decimal anchor \(10^{15}\), the verified interval of 889,648 nonprime ranks contains an interior value interval of **903,014 consecutive triangular indices**, 985,198,052,660,573 through 985,198,053,563,586. None of these triangles occurs in either the prime or the nonprime sums. The upper check locates the first and last targets by integer comparisons with actual prime sums and tests all 150,910 upper prime prefixes between them for triangularity. Deléglise–Rivat evaluated the central prime sum and Lagarias–Miller–Odlyzko independently evaluated the end sum following local enumeration. Both tests use the same primesum implementation. For example, the lower rank 222,412 misses its assigned triangle by 1,536,079,990 on the lower side. The same triangle has distances 273,557,775,307,615 and 5,621,659,480,367,842 from its preceding and following prime sums. [Lower verification](ActualPrimesAtDecimalCandidates.md) · [Upper verifier](joint248_brackets.py)

The largest upper prime gap within the interior part tested by the finite four-block checker lies between 5,895,217,255,126,627 and 5,895,217,255,127,111. Its length is 484. For \(K=2\), \(D=13\), the exact enclosing slope interval has width below \(1/(8K)^2\) and its upper endpoint \(u\) satisfies \(6Ku^2+4D/K<484\). Four blocks of two actual prime ranks are tested, each with twelve triangular indices assigned to it by neighboring midpoints. At indices 985,198,052,794,999 through 985,198,052,795,010 the minimum distance to any prime sum is 116,894,888,796,437. The minimum distance to any nonprime sum is 182,553,810,009,525. [Integer checks and slope bounds](joint248_gap_check.py) · [Finite certificate](joint248_gap_check.json)

The Lean module proves the identity for the difference of the two block means, its error bound, the rank-span inequality, and rational slope separation. It includes a version using the official triangular prefix sum. The short-interval prime estimates and residue covering enter through the written asymptotic proof above. [Four-block algebra in Lean](FourBlocksAtAPrimeGap.lean)
