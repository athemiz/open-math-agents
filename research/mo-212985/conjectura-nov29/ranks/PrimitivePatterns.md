# A power saving when the primitive numerator is fixed

At a common value let \(g=\gcd(i,j,2t+1-2j)\) and write \((m,n,k)=(i/g,j/g,(2t+1-2j)/g)\). Fix any positive odd integer \(k\). For cutoff \(B\le X\), the number of triples in this family is
\[
 O_k\!\left((\log\log X)^{39/40}(\log\log\log X)^{1/40}\right)
 \qquad (X\longrightarrow\infty).
\]
The same bound holds with a ceiling on the common value. The argument uses unconditional prime number estimates. Its constants depend on \(k\). In particular it does not bound the total number of isolated triples with arbitrary primitive numerator. [Previous spacing estimate and rank definitions](PrimitiveRankGaps.md)

## The second term in the prime rank

Set \(D=K/k^2\), \(K=nk-m^2\), \(M=m/k\), \(N=n/k=M^2+D\), \(L=\log B\), \(\ell=\log q\) for the last prime \(q\), and \(x=(2t+1)/2\). Put \(E=\exp(D+1/4)\). Along any unbounded sequence of genuine triples with this \(k\),
\[
 M=E+\frac{D^2-1/16}{E}+O((1+D)^4/E^3).                       \tag{1}
\]
Here is a derivation at the exact cutoffs. With \(J_r(w)=r e^{-rw}\sum_{p\le e^w}p^{r-1}\), the prime number theorem with its classical remainder and partial summation give the asymptotic expansion with coefficient \(j!/r^j\) at order \(w^{-j-1}\), to any fixed order. For example this follows by Stieltjes summation against \(\theta\), followed by integration by parts in the smooth integral. The endpoints below include \(1/B+1/(4B^2)\) or \(1/(4q^2)\), exponentially small in their respective log coordinates. [Prime number theorem with remainder and sum expansion](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Write \(s=1/L\), \(Z=x^2/B^2=1-J_2(L)+1/B+1/(4B^2)\). At the nonprime cutoff,
\[
 \frac{\sqrt Z}{1-J_1(L)}
   =1+\tfrac12s+\tfrac98s^2+\tfrac{51}{16}s^3+O(s^4)
   =1+\frac1{2N}.
\]
Consequently \(N=L-9/4-21/(16L)+O(L^{-2})\). At the upper prime the same coefficients give \(x^2/i^2=\ell-3/2-3/(2\ell)+O(\ell^{-2})\). Also
\[
 \ell=L+\tfrac12\log\frac{Z}{J_2(\ell)+1/(4q^2)}
 =L+\tfrac12\log L+\frac{\tfrac14\log L-\tfrac34}{L}
       +O((\log L)^2/L^2).
\]
In the last step \(\log Z=-1/L+O(L^{-2})\) and \(\log J_2(\ell)=-\log\ell+1/(2\ell)+O(\ell^{-2})\). Substitution in the upper rank now gives
\[
  x^2/i^2=N+\tfrac34+\tfrac12\log N
     +\frac{\tfrac14\log N+3/16}{N}+O((\log N)^2/N^2).
\]
On the other hand \(x^2/i^2=N+D+1+(D+1/2)^2/M^2\) exactly. Substituting \(N=M^2+D\), using the first-order relation \(\log M=D+1/4+O((1+D)^2/M^2)\), gives
\[
 \log M=D+1/4+(D^2-1/16)/M^2+O((1+D)^2/M^4).
\]
Inverting yields (1). For fixed \(k\), (1) permits at most one integer \(m\) at each sufficiently large \(K\). The strictly decreasing function \((\sqrt{8y+1}-2j(y))/i(y)=k/m\) then permits at most one common mass. At bounded \(K\) there are only finitely many \(m\) by the same expansion and the lower-rank estimates. [Strict monotonicity](ThreeRankDirections.md) · [Lower and upper rank estimates](PrimitiveDeterminant.md)

## An integer attached to four points

Let \(S_k\) be the set of realized \(K\) above the finite exceptional range. Denote the corresponding rank by \(m_K\). Fix positive integer steps \(h_1,h_2,h_3,h_4\le H\) and write \(\rho_a=e^{a/k^2}\). A four-dimensional additive cube based at \(K\) means that \(K+\sum_{j\in I}h_j\) belongs to \(S_k\) for every subset \(I\) of the four indices. Repeated offsets are allowed. Consider the integer
\[
 A(K)=m_Km_{K+h_1+h_2}-m_{K+h_1}m_{K+h_2}.
\]
The leading exponentials in (1) cancel. With \(Q(D)=D^2-1/16\), the next term in \(m_{K+a}m_{K+b}\) is
\[
 k^2\{\rho_{a-b}Q(D+b/k^2)+\rho_{b-a}Q(D+a/k^2)\}.
\]
Thus \(A(K)\) equals a quadratic in \(K\) up to an error. Its leading coefficient is
\[
 \frac{(\rho_{h_1}-\rho_{-h_1})(\rho_{h_2}-\rho_{-h_2})}{k^2}.
\]
Write \(\Delta_h f(K)=f(K+h)-f(K)\). If the whole cube occurs, \(\Delta_{h_3}\Delta_{h_4}A(K)\) is an integer whose distance from
\[
 \Lambda=\frac{2h_3h_4}{k^2}
    (\rho_{h_1}-\rho_{-h_1})(\rho_{h_2}-\rho_{-h_2})             \tag{2}
\]
is \(O_k((1+K+4H)^8\exp((-2K+8H)/k^2))\) when \(H\le K/100\). Indeed, in each product in (1) the omitted term is bounded by a polynomial in \(1+K+4H\) times \(E^{-2}\) and at most \(e^{8H/k^2}\) from the offsets. The second difference is a signed sum of four such terms. With fixed steps (2) is transcendental, being a nonconstant rational Laurent polynomial in the transcendental number \(e^{1/k^2}\). For growing steps we need a lower bound on its distance to integers.

## A uniform lower bound for the exponential expression

Put \(s=k^2\). There is a constant \(C_s\) such that for any \(1\le h_j\le H\),
\[
 \operatorname{dist}(\Lambda,\mathbb Z)\ \ge\
       \exp(-C_s H^5\log(2H)).                                  \tag{3}
\]
We give the integral argument to account for the dependence on all four steps. Let \(u\) be a nearest integer. Multiply \(\Lambda-u\) by \(s e^{-(h_1+h_2)/s}\) and expand. This gives \(\sum_j c_j e^{v_j/s}\) at at most five distinct integer positions \(-4H\le v_j\le0\). Combine repeated positions and remove zero coefficients. At \(v_0=0\) the coefficient remains \(c_0=2h_3h_4\), since \(h_1,h_2>0\). All coefficients are integers and \(\max_j|c_j|\ll_s H^2 e^{2H/s}\).

Take an integer \(A_s\) large enough, and use Bertrand's postulate to choose a prime \(A_s H^5<p<2A_s H^5\). In particular \(p>s,4H,2H^2\). For \(t_j=v_j/s\) define
\[
 f(t)=\frac{(st)^{p-1}\prod_{j\ne0}(st-v_j)^p}{(p-1)!},
 \qquad F(t)=f(t)+f'(t)+\cdots+f^{(\deg f)}(t).
\]
The numerator has integer coefficients when expanded in \(t-t_j\) at every node. Each value \(F(t_j)\) is an integer. At a nonzero node every contributing derivative has order at least \(p\), hence is a multiple of \(p\) after division by \((p-1)!\). At zero, the order-\((p-1)\) derivative is \(s^{p-1}\prod_{j\ne0}(-v_j)^p\). Its product with \(c_0\) is nonzero modulo \(p\). Hence \(\sum_j c_j F(t_j)\) is a nonzero integer.

The identity \(F'=F-f\) gives
\[
 F(t_j)=e^{t_j}F(0)-\int_0^{t_j}e^{t_j-t}f(t)\,dt .
\]
Each integral has absolute value at most \((4H/s)(4H)^{5p}/(p-1)!\). Here \(e^{t_j-t}\le1\) on the integration segment and every numerator factor has absolute value at most \(4H\). The inequality \((p-1)!\ge((p-1)/e)^{p-1}\) makes the sum of the errors weighted by \(|c_j|\) less than \(1/2\), uniformly in \(H\), after the choice of \(A_s\). Indeed \((4H)^5 e/(p-1)\) can be made less than \(1/2\), with only a polynomial in \(H\) and \(e^{2H/s}\) remaining in front of \(2^{-(p-1)}\). Thus \(F(0)\ne0\) and \(|\sum_j c_j e^{t_j}|\ge(2|F(0)|)^{-1}\). The sum of absolute coefficients of the numerator of \(f\) is at most \((s+4H)^{5p}\), which gives \(|F(0)|\le(5p)!(s+4H)^{5p}\). Taking logarithms and undoing the normalization proves (3).

## Counting without a fixed additive pattern

In a dyadic interval \(Y\le K<2Y\), let
\[
 H=\left\lfloor c_s(Y/\log Y)^{1/5}\right\rfloor .
\]
Choose \(c_s>0\) sufficiently small that \(C_sH^5\log(2H)\le Y/s\) for all sufficiently large \(Y\). The error after (2) is then smaller than \(e^{-3Y/(2s)}\), whereas (3) bounds the distance from integers below by \(e^{-Y/s}\). Therefore the realized set has no four-dimensional cube based in this range with steps at most \(H\).

In any interval of \(H\) consecutive integers let \(f_d(H)\) be the largest size of a subset containing no cube of dimension \(d\) with positive steps. Then \(f_1(H)=1\). For a set \(S\) avoiding such a cube, each \(S\cap(S-h)\), \(1\le h<H\), avoids a cube of dimension \(d-1\), since the union of one with its translate forms a cube of dimension \(d\). All positive differences of pairs are counted exactly once. Hence
\[
 \binom{|S|}{2}\le H f_{d-1}(H),\qquad f_4(H)\ll H^{7/8}.
\]
This argument allows repeated offsets, as does the integer comparison. Partitioning \([Y,2Y)\) into intervals of length at most \(H\) now bounds the number of realized \(K\) by \(O_s(Y H^{-1/8})=O_s(Y^{39/40}(\log Y)^{1/40})\). Summing the dyadic intervals gives the same bound up to \(Y\). Finally \(K\sim(k^2/2)\log\log B\), by (1) and \(N\sim M^2\sim\log B\). The uniqueness of the rank \(m\) and of its mass for each sufficiently large \(K\) gives the stated count of triples.

The same argument also gives zero upper Banach density for the realized determinants. For each fixed block size \(H\), all sufficiently distant blocks obey the bound \(O(H^{7/8})\). Partition any longer interval into these blocks, absorb the finite initial exception and take \(H\) arbitrarily large. This assertion concerns the distribution of possible repetitions and allows a single further common value. Lean checks the coefficient factorization, mixed difference of a quadratic, and cancellation producing the constant \(1/16\) in (1). [Lean algebra](RankArithmetic.lean)
