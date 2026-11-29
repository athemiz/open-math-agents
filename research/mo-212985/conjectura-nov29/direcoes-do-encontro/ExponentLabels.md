# Gaps between primitive directions from genuine coincidences

Take two distinct triples in increasing order. Write \(K,W,J\) for the increments in the prime rank, triangular index and nonprime rank. Divide all three by their gcd to obtain \(k,w,j\). Put
\[
 n=w-j,\quad E=w^2-j^2-k^2,\quad z=E/(4n^2).
\]
For large final prime \(p\), \(n>0\). The following assertion allows the first triple and gcd to vary. Fix \(\eta\ge0,\ \delta>0\) with \(8\eta+\delta<1/9\). For any sufficiently large real \(Z\), **at most two distinct primitive directions** occur with
\[
 Z\le z\le Z+Z^\delta,\qquad n\le C Z^\eta ,
\tag{1}
\]
for any fixed \(C\). In particular, from the fixed starting value 28, the number of further triples through terminal prime \(X\) with \(n\le C(1+\log\log p)^\eta\) is \(O_{\eta,\delta,C}((1+\log\log X)^{1-\delta})\). With bounded \(n\) this gives \(O_\epsilon((1+\log\log X)^{8/9+\epsilon})\). The result constrains possible partners of 28 while still allowing isolated coincidences.

## From a rank direction to a rational exponential approximation

The uniform two-endpoint expansion, with \(L=\log p\), gives
\[
 z=\log(k/(2n))+O((\log L)^2/L),\qquad
 z=\tfrac12\log L+O((\log L)^2/L).
\]
In particular \(k/(2n)=e^z+O(z^2 e^{-z})\), uniformly in all the ranks. A primitive direction is determined by \(z\) and \(k/n\), since \(j/n=(4z+(k/n)^2-1)/2\) and \(w/n=1+j/n\). On (1) two occurrences of the same \(z\) must have the same \(k/n\), since distinct such fractions are separated by at least \(1/(C^2 Z^{2\eta})\). Thus they represent the same primitive direction. [Two-endpoint expansion and uniqueness from a fixed start](../distancia-entre-prefixos/ExcessoPrimitivo.md)

Suppose that three directions occur and label them with \(z_0<z_1<z_2\). Put \(s=\operatorname{lcm}(4n_0^2,4n_1^2,4n_2^2)\) and \(a_i=s(z_i-z_0)\), so \(0=a_0<a_1<a_2\) are integers. The two exponentials \(e^{a_i/s}\) have rational approximants \((k_i/n_i)/(k_0/n_0)\) with common denominator \(Q=k_0n_1n_2\) and absolute errors at most \(Q^{-2+o(1)}\). Indeed the error after division of the two approximations to \(e^{z_i}\) and \(e^{z_0}\) is \(O((1+Z)^2 e^{-2z_0+Z^\delta})\), and \(\log Q\sim Z\). Write the numerators as \(v_i\). Uniformly in this window,
\[
 s\le(\log Q)^{6\eta+o(1)},\qquad
 a_2\le(\log Q)^{6\eta+\delta+o(1)} .
\tag{2}
\]

## A three-node Hermite bound with growing rational arguments

We give the dependence on the node sizes because they vary with the prime. Suppose \(Q\to\infty\), \(0=a_0<a_1<a_2\), \(s\ge1\) integers, \(s\le(\log Q)^{\sigma+o(1)}\), \(a_2\le(\log Q)^{\tau+o(1)}\), with \(\sigma,\tau\ge0\) and \(3\sigma+9\tau<1\). Then \(e^{a_1/s}\) and \(e^{a_2/s}\) cannot both have rational approximations \(v_i/Q\) of error \(Q^{-2+o(1)}\) along such a sequence. The following elementary Hermite argument is included in full. [Related bounds for linear forms in exponential values](https://arxiv.org/abs/1309.6053)

By pigeonholing \(u_1v_1+u_2v_2\bmod Q\) for \(0\le u_i\le\lceil\sqrt Q\rceil\), there is a nonzero pair \(h_1,h_2=O(\sqrt Q)\) and an integer \(h_0\) with \(Qh_0+h_1v_1+h_2v_2=0\). Consequently
\[
 \left|\Lambda\right|
 =\left|\sum_{i=0}^2 h_i e^{a_i/s}\right|
 \le Q^{-3/2+o(1)}.
\tag{3}
\]
Choose a constant \(\lambda\) strictly between \(1/[2(1-3\tau)]\) and \(3/[2(2+3\sigma)]\), which is possible by the assumed inequality. By the prime number theorem take a prime \(m\sim\lambda\log Q/\log\log Q\). In particular \(m>\max(s,a_2)\). For each row \(j=0,1,2\) define the integer polynomial \(f_j(x)=\prod_{i=0}^2(sx-a_i)^{m-\mathbf 1_{i=j}}\) of degree \(d=3m-1\), and \(F_j=\sum_{u=0}^d f_j^{(u)}\). The entries
\[
 M_{ji}= F_j(a_i/s)/(m-1)!
\]
are integers. Indeed the Taylor coefficients at \(a_i/s\) are integers, all terms up to degree \(m-2\) vanish, and derivatives of degree at least \(m\) contribute multiples of \(m\) after normalization. The matrix reduces modulo \(m\) to a diagonal matrix with nonzero diagonal entries \(s^{m-1}\prod_{i\ne j}(a_j-a_i)^m\). Some integer row sum \(\sum_i h_i M_{ji}\) is therefore nonzero, since the matrix is invertible over the rationals.

The identity \(F_j-F_j'=f_j\) and integration from zero to \(a_i/s\) give
\[
 |M_{j0}e^{a_i/s}-M_{ji}|
 \le e^{a_2/s}(1+a_2)^{3m}/(m-1)!
 \le Q^{-\lambda(1-3\tau)+o(1)} .
\]
For the size of the first column, the absolute derivative of order \(u\) at zero is at most \(s^u d!a_2^{d-u}/(d-u)!\) by expansion of the linear factors. Hence
\[
 |M_{j0}|\le s^d d!\exp(a_2/s)/(m-1)!
 \le Q^{\lambda(2+3\sigma)+o(1)} .
\]
Both asymptotic bounds follow from Stirling's formula and \(\log m\sim\log\log Q\). For the row with nonzero sum, apply these bounds and (3). The resulting upper bound for its absolute value is
\[
 Q^{\lambda(2+3\sigma)-3/2+o(1)}
 + Q^{1/2-\lambda(1-3\tau)+o(1)}=o(1),
\]
contradicting integrality. The \(i=0\) remainder vanishes exactly, so the sizes required for the other two coefficients are just \(O(\sqrt Q)\).

In (2) take \(\sigma=6\eta,\ \tau=6\eta+\delta\), giving \(3\sigma+9\tau=72\eta+9\delta<1\). This rules out a third direction. To obtain the count, cover each dyadic label band \([V,2V]\) by \(O(V^{1-\delta})\) admissible windows of length comparable to \(V^\delta\). Sum geometrically up to \(z=\tfrac12\log\log X+O(1)\). For a fixed first triple the normalized slope of the two-rank deficit is strictly decreasing beyond a fixed threshold, so each primitive direction accounts for at most one later endpoint there, as proved in the linked two-endpoint argument.

For a finite arithmetic check of the auxiliary approximation argument, take the nodes \(0,1,2\), \(m=101\) and \(10^{340}\le Q\le2\cdot10^{340}\). The normalized three-row determinant is 97 modulo 101. On \([0,2]\) the cubic \(x(x-1)(x-2)\) has maximum absolute value \(2/(3\sqrt3)<2/5\). This gives the sharper integral remainder \(64(2/5)^{100}/100!\) and a direct integer contradiction for simultaneous errors bounded by \(10^6/Q^2\) throughout the stated interval. The checker constructs every derivative sum with integers and bounds the prospective nonzero integer by \(1/10\). This control concerns the auxiliary exponential approximation. [Exact Hermite verifier](check_hermite.py)
