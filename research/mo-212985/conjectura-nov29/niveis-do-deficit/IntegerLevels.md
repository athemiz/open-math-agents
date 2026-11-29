# A single integer sequence of tests for the three prefix sums

Let \(T(x)=x(x+1)/2\), \(P(b)=\sum_{q\le b,\ q\ {\rm prime}}q\) and \(C(b)=T(b)-P(b)\) at integer \(b\ge0\). Linearly interpolate the prime and positive nonprime sums in their respective numbers of terms, starting from zero. Let \(U(x)\) and \(V(x)\) denote the real ranks at which the nonprime and prime sums reach \(T(x)\). At a positive triple both ranks and \(x\) are integers. The deficit \(D(x)=x-U(x)\) is strictly increasing on \(x\ge1\). For each integer \(k\ge1\), define \(x_k=D^{-1}(k)\) and \(W_k=V(x_k)\). Use \(B=B_k\) and \(p=p_k\) for the first nonprime and prime endpoints reaching \(S=T(x_k)\), and set \(Y=P(p)\).

**The least positive integer \(m\) for which \(mW_k\) is an algebraic integer is exactly \(p_k\), except when \(S\) is a triple, in which case it is one.** At a rational \(W_k\), the lower coincidence \(S=T(x_k)=C(B)\) is already exact. At every other level \(W_k\) is quadratic irrational. A proof of the conjecture would follow from showing \(m>1\) for every \(k\ne2\). The test below uses the absolute sums at the actual endpoints. [Monotonicity estimates for the real ranks](../../PivotCountLevels.md) · [Original question](https://mathoverflow.net/questions/212985)

## The real level and its conjugate

With \(j=B-\pi(B)\) and \(i=\pi(p)\), the interpolation identities are \(U(x_k)=j+(S-C(B))/B\) and \(W_k=i+(S-Y)/p\). Substituting \(U(x_k)=x_k-k\) gives the monic equation
\[
 x_k^2+(1-2B)x_k+2B(k+j)-2C(B)=0.
\]
Set
\[
 \Delta=1+8[B(\pi(B)-k)-P(B)],\qquad
 A_0=2C(B)+B(2B-1-2k-2j),\qquad A=A_0-2Y .
\]
Then
\[
 x_k=(2B-1-\sqrt\Delta)/2,\qquad S=(A_0-B\sqrt\Delta)/2,\qquad
 W_k=i+(A-B\sqrt\Delta)/(2p).
\]
Both \(x_k\) and \(S=C(B)+B(x_k-k-j)\) are algebraic integers. If \(W_k\) is rational, the affine identities imply \(x_k\) is rational and hence integral, making \(U(x_k)=x_k-k\) integral. Therefore \(S=C(B)\). In this case \(0\le Y-S<p\) is an integer, so \(W_k\) is integral at a triple and has reduced denominator \(p\) otherwise.

If \(\Delta\) is nonsquare and \(W_k\) were an algebraic integer, so would its conjugate be. The square of their difference is the rational number \(B^2\Delta/p^2\). This would have to be an integer. The bounds below give \(p\nmid B\) and \(0<\Delta<p^2\), ruling this out. Since \(pW_k\) is integral, the set of ordinary integer multipliers making \(W_k\) integral is an ideal of \(\mathbb Z\) containing \(p\). Its positive generator is therefore \(p\).

For completeness, on each segment with nonprime endpoint \(B\), \(D'(x)=1-(x+1/2)/B\). For \(x>1\) we have \(B\ge4\); Bertrand's postulate gives \(P(B)>B/2+1/8=T(B)-T(B-1/2)\) (use \(\lfloor B/2\rfloor\)). Thus \(x\le T^{-1}(C(B))<B-1/2\), proving strict increase and the choice of root. For \(B\ge16\), \(C(B-1)\ge B(B-2)/4-1>T((B-1)/2)\) by counting the even nonprimes and 1. Also \(C(B-1)>P(B)\): subtract the odd-integer sum from the even-integer sum through \(B-1\), obtaining at least \(-B/2\). Correcting the membership of 2 subtracts four. The odd nonprimes include 1 and an odd multiple of three of size at least \(B-6\), and each contributes twice its value to the correction. Hence \(p>B>\sqrt\Delta=2B-1-2x_k>0\). Below 16 the full list \((k,B,p,\Delta)\) is \((1,6,5,17),(2,9,11,9),(3,15,19,33)\). This follows by testing \(T(j+k)\le C(B)\) at the nonprime endpoints and locating the upper prefix. At each of these levels \(p\nmid B,\ \Delta<p^2\). The prime number theorem gives \(D'(x)\sim1/(2\log x)\) on the segments, so \(D\) tends to infinity. Also \(D(1)=0\) and a positive prime prefix is at least 2. Thus all positive triples enter the classification. [Exact small controls](levels.json) · [Prime-sum expansion](https://www.numdam.org/articles/10.5802/jtnb.1081/)

## A divisibility test with summable weights

Put \(N_k=(A^2-B^2\Delta)/4\), an integer since \(\Delta\equiv1\bmod8\) and \(A\equiv B\bmod2\). The two formal roots in the height coordinate are \(S\) and \(S'=S+B\sqrt\Delta\), so \(N_k=(Y-S)(Y-S')\). This definition also works when the two roots are rational. Every triple passes \(p\mid N_k\). The congruence has two useful square tests. First it gives \(A^2\equiv B^2\Delta\bmod p\). Second, writing \(M=B(k+j)+Y-C(B)\), direct expansion gives
\[
 N_k=M^2+BM-2B^2Y,\qquad (2M+B)^2- B^2(8Y+1)=4N_k.
\]
Thus both \(\Delta\) and \(8Y+1\) must be squares modulo the same prime. For an exact decision, \(p^3\mid N_k\) and \(A\ge0\) are together equivalent to a triple. Indeed \(0\le Y-S<p\) and \(B\sqrt\Delta<p^2\) imply \(|N_k|<p^3\); the second bound follows from the size bounds above and direct checking at the three small levels. If \(N_k=0\), its nonnegative-root choice \(A\ge0\) gives \(S=Y\), and rationality forces a lower coincidence. At a triple \(A=B\sqrt\Delta>0\).

The prime number theorem and the expansion for \(P(B)\) give \(B\sim x,\ (B-x)/B\sim 1/(2\log x)\) at real lower cutoffs, since \(2P(B)=B(B+1)-x(x+1)+O(B)\). At the upper cutoffs \(p\sim x\sqrt{\log x}\). Integration of \(D'\) gives \(D(x)\sim x/(2\log x)\), hence
\[
  x_k\sim 2k\log k,\qquad p_k\sim2k(\log k)^{3/2},
  \qquad \sum_{k\ge K}1/p_k\sim 1/\sqrt{\log K}.
\]
The terminal primes at distinct sufficiently large levels are distinct: \(dV/dD\sim2\sqrt{\log x}\), so successive \(W_k\)'s differ by more than one. Holding each level's two endpoints fixed and replacing \(Y\) by \(Y+a\) in its test gives a monic quadratic in the same integer offset \(a\). Precisely \(1+(\Delta/p)\) classes pass modulo \(p\), with the usual Legendre symbol. For any finite block of sufficiently large levels starting at \(K\), the fraction of offsets modulo the product of their primes that pass at least one test is exactly \(1-\prod_k(1-(1+(\Delta_k/p_k))/p_k)\) by the Chinese remainder theorem. It is at most \((2+o(1))/\sqrt{\log K}\), uniformly in the end of the block. This calculation averages offsets with the endpoints fixed. The conjecture needs the single offset zero.

The two polynomial identities, the discriminant divisibility obstruction and the conjugate factorization at a true lower coincidence are checked in Lean. Separately the fractional parts of \(x_k\) and \(W_k\) are jointly equidistributed even on this sequence of integer deficit levels. [Lean lemmas](RankNorm.lean) · [Distribution on the selected levels](Distribution.md)

## Absolute sums in the enumeration

At the end of a nonprime segment, the largest crossed level is \(\lfloor(\sqrt{8C(B)+1}-1)/2\rfloor-j\). The least integer at or above the real height of a crossed level is \(\lceil(A_0-\lfloor B\sqrt\Delta\rfloor)/2\rceil\). The first upper sum reaching this integer selects \(p\) exactly.

Through \(B=800{,}000{,}000\), **20,876,867** levels were tested. Exactly two pass the first-power divisibility test. At \(k=2\) the height is 28. At \(k=30\), \(B=267,\ p=599,\ \Delta=2729,\ N_k=-6490p\). The discriminant is nonsquare and this level fails the second power. The other 20,876,865 levels all fail the first power, including the other 17 levels with exact lower coincidences. The finite test leaves open whether there are later first-power survivors, and a survivor may still miss a triple. [Streamed record](streamed.json)

At all 20 cataloged positive triangular nonprime sums above 1, through \(B=19{,}124{,}668{,}901{,}030\), only 28 passes even the first power. The separate audit checked 40 endpoint sums by two algorithms and verified primality of all 20 upper endpoints. [Catalog calculation](catalogo/README.md)

The streaming C program keeps independent upper and lower prime iterators and uses exact integer comparisons to correct square-root estimates. The Python replay uses a separate Eratosthenes sieve and arbitrary-precision integers through one million, including an independent direct comparison with every triangular nonprime prefix. Both methods give the same two divisibility survivors, nine rational ranks and one integral rank there. The driver also checks both terminal prime sums by Deléglise–Rivat and Lagarias–Miller–Odlyzko and checks the final lower count by Gourdon and Deléglise–Rivat. On Linux compile with <code>clang -O3 -fno-math-errno -fPIC -shared levels.c -lprimesieve -o levels.so</code> and pass its path with <code>--library</code> to the driver. [Native sieve](levels.c) · [Driver](scan_large.py) · [Independent verifier](check_levels.py) · [Small replay](streamed-small.json)
