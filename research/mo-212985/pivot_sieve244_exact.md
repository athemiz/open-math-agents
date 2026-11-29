# Two inverse cutoffs at one triangular pivot

For a positive integer \(t\), put \(Y=T(t)=t(t+1)/2\). Let \(B=B(t)\) be the least cutoff with \(C(B)\ge Y\), and let \(p=p(t)\) be the least prime with \(P(p)\ge Y\). Write \(J(t)=B-\pi(B)\), \(K(t)=\pi(p)\), and \(E_C=C(B)-Y\), \(E_P=P(p)-Y\). The two excesses are nonnegative integers. The conventions include 1 among the nonprimes, use count zero for the empty sum, and give \(B>t\), \(p>t\) for \(t\ge3\) because both prime and nonprime parts of \(T(t)\) are strictly positive.

## Disjoint tails and an exact growing-modulus converse

Put \(A=P(t)\), \(D=P(B)-P(t)\), \(N=C(B)-C(t)\). When \(p\ge B\), let \(S=P(p)-P(B)\). Then \(D,N,S\) are sums over disjoint sets: the primes and nonprimes in \((t,B]\), and the primes in \((B,p]\). The source targets at the pivot are complementary:

\[
 E_C=N-A,\qquad E_P=D+S-C(t),\qquad E_C+E_P=S+T(B)-2T(t).             \tag{1}
\]

The formulas also hold with a signed difference for \(S\) if \(p<B\). The disjoint-tail description applies automatically at large \(t\), since \(p\sim t\sqrt{\log t}\) and \(B\sim t\).

For \(t\ge3\) the following are equivalent.

1. \(P(p)=C(B)=T(t)\).
2. \(J(t-1)=J(t)\), \(K(t+1)>K(t)\), and \(S\equiv 2T(t)-T(B)\pmod B\).

Indeed, the first observed gap is equivalent to \(T(t)-t>C(B)-B\) and hence to \(E_C<B-t\). The second is equivalent to \(T(t)+t+1>P(p)\), thus to \(E_P\le t\). Together these force \(0\le E_C+E_P\le B-1\). Now (1) and the congruence give both equalities. Conversely a true hit satisfies both gap observations since \(B>t\) and \(T(t+1)>T(t)\), and (1) gives the congruence. The congruence can be tested on any family of moduli with least common multiple at least \(B\), with the same zero residue for \(S+T(B)-2T(t)\). Alternatively, on the two gaps it is sufficient to check the individual prescribed residues \(N\equiv P(t)\pmod{B-t}\) and \(D+S\equiv C(t)\pmod{t+1}\). These statements use true canonical cuts and true tail sums. The converse reduces the required modulus from the generic excess interval of length \(B+p-1\) to one of length \(B\).

For \(t=1,2\) neither triangular target is a prime prefix. The first prime sums reaching 1 and 3 are 2 and 5, respectively.

Here the first gap looks back on the lower sequence and the second looks forward on the upper sequence. The two extra reverse observations at a true hit are \(K(t-1)=K(t)\), \(J(t+1)>J(t)\). The controls below satisfy all four observations, although three are false pairs passing small divisibility tests.

## A logarithmic code for the two real inverse maps

Let \(U(x),V(x)\) be the real nonprime and prime counts reaching \(T(x)\), using linear interpolation of each sum in its count. At integer \(t\), \(J(t)=\lceil U(t)\rceil\) and \(K(t)=\lceil V(t)\rceil\). The exact identities

\[
 \rho_C=J(t)-U(t)=E_C/B,\qquad \rho_P=K(t)-V(t)=E_P/p               \tag{2}
\]

follow by interpolating in the final actual summand. Put \(L=\log t\). Uniformly for \(|x-t|\le3L\), the prime number theorem with two terms gives \(B(x)=x(1+1/(2\log x)+O((\log x)^{-2}))\). In fact \(C(B(x))=T(x)+O(B(x))\), and substitute \(P(B)=B^2/(2\log B)(1+O(1/\log B))\) to invert. Consequently \(1-U'(x)=(1+o(1))/(2L)\) almost everywhere on the window, using \(U'(x)=(x+1/2)/B(x)\) on each segment. If \(\rho_C=o(1/L)\), then for every fixed \(0<\epsilon<2\) and all integers \(1\le d\le(2-\epsilon)L\) one has

\[
 J(t+d)-J(t)=d,\qquad J(t-d)-J(t)=-d+1.                            \tag{3}
\]

For the forward change take the ceiling of \(d-\int_t^{t+d}(1-U'(x))dx-\rho_C\); for the backward change take the ceiling of \(-d+\int_{t-d}^t(1-U'(x))dx-\rho_C\). Each integral is \((1+o(1))d/(2L)\), exceeds \(\rho_C\), and stays below 1 with fixed margin at the far end. This code has precisely the incoming plateau \(t-1\to t\) in the whole window. Its proof does not assume that the lower primes skipped in the window are absent.

One may tune a simultaneous upper code. Let \(I(z)=\int_2^z y/\log y\,dy\); define \(p_0(x)\) by \(2I(p_0(x))=x^2\), and \(\lambda_0(x)=p_0(x)/x\). The smooth model used in the earlier discrepancy proof gives \(\lambda_0(x)\sim\sqrt{\log x}\) and \(\lambda_0'(x)\sim1/(2x\sqrt{\log x})\). Fix \(\alpha=(\sqrt5-1)/2\). For each sufficiently large integer \(n\) there is a real \(X_n\) with \(\lambda_0(X_n)=n+\alpha\). Write \(L_n=\log X_n\) and use the band \(I_n=[X_n,X_n+X_n/L_n^2]\). Uniformly on this band and within \(3L_n\) of it,

\[
 \lambda_0(x)=n+\alpha+O(L_n^{-5/2}),\qquad
 V'(x)=1/(n+\alpha)+O(L_n^{-7/2})                                    \tag{4}
\]

almost everywhere. The first estimate is the derivative bound. The second uses the inverse model derivative error from the prime number theorem, which is smaller than any inverse log power as explained below. For nonzero integers \(|d|\le2L_n\), the distance from \(d/(n+\alpha)\) to an integer is \(\gg1/L_n\). For the nearest integer \(h\ne0\), use \(|d-h(n+\alpha)|\ge\|h\alpha\|\ge1/(3|h|)\) and \(|h|\ll\sqrt{L_n}\). The estimate for \(\alpha\) follows by evaluating \(z^2+z-1\) at a closest rational of denominator \(|h|\) and bounding the distance to the other root by 3. For nearest integer zero, the bound is direct. Thus (4) gives

\[
 K(t+d)-K(t)=\left\lceil d/(n+\alpha)\right\rceil                    \tag{5}
\]

on every such integer step from a pivot in \(I_n\) with \(\rho_P=o(1/L_n)\). Equations (3) and (5) hold at every hypothetical hit in the chosen band. The following genuine false pairs satisfy the same code over the same logarithmic window. [Smooth inverse count model](DiscrepancyAtTriangularIndices.md)

## Genuine false pairs with arbitrary count residues

Let \(Z=(\log X)^{3/5}(\log\log X)^{-1/5}\). There is an absolute \(\sigma>0\) such that the following holds on any interval \(I\subset[X,2X]\) of length \(X/(\log X)^2\), for all sufficiently large \(X\). Uniformly for integers \(1\le M\le e^{\sigma Z/8}\) and for every choice of \(a,r,s\pmod M\), there are

\[
 \gg |I| e^{-\sigma Z/2}/M^3                                       \tag{6}
\]

distinct integer pivots with \(t\equiv a\), \(J(t)\equiv r\), \(K(t)\equiv s\pmod M\), and \(0<\rho_C,\rho_P<e^{-\sigma Z/4}\). In particular this holds on each \(I_n\), so any fixed list of count moduli can be prescribed simultaneously along with (3) and (5). All prefix sums and counts in (6) are genuine. The result concerns count residues. Odd-modulus residues of the sums are additional arithmetic data.

To prove it, partial summation of the prime number theorem remainder gives \(P(z)=I(z)+O(z^2 e^{-c Z_z})\) for some \(c>0\) and \(Z_z=(\log z)^{3/5}(\log\log z)^{-1/5}\). The argument with the smooth inverse counts gives \(U'(x)=u_0(\log x)+O(e^{-c_0 Z})\), \(V'(x)=v_0(\log x)+O(e^{-c_0 Z})\) almost everywhere, with \(v_0(\log x)=1/\lambda_0(x)\). The brackets on the true cutoffs and the smooth inverse function estimates lose at most polynomial logarithmic factors, absorbed by shrinking \(c_0\). For the two smooth rates, \(v_0'\sim-1/(2(\log x)^{3/2})\), \((u_0'/v_0')'\sim1/(2(\log x)^{3/2})\), with primes denoting derivatives with respect to \(\log x\). [Bellotti, p. 3, prime number theorem remainder](https://arxiv.org/pdf/2306.10680#page=3), [Earlier smooth rate calculations](DiscrepancyAtTriangularIndices.md)

Sample \(t\equiv a\pmod M\) in \(I\) and study \((\{U(t)/M\},\{V(t)/M\})\). For a frequency \((d,e)\) with \(0<\max(|d|,|e|)\le H\), the local phase advance over one sample has main term \(f=d u_0+e v_0\); the factor \(M\) from spacing cancels the divisor \(M\) in the phase. Linearize over blocks of \(N_0\) samples. The error is \(O(H N_0e^{-c_0 Z}+ H M N_0^2/X)\) by integrating the derivative estimates. The union where the smooth step lies within \(\delta\) of an integer has log-length \(O((L^3+H)\sqrt\delta)\) in \(O(H+1)\) intervals. Indeed where \(|e+d u_0'/v_0'|\ll L^{3/2}\sqrt\delta\) the lower bound on the derivative of the ratio limits the length to \(O(L^3\sqrt\delta)\) for \(d\ne0\). On each side \(|f'|\gg\sqrt\delta\) with constant sign, there are \(O(H+1)\) relevant integers, and the claim follows. For \(d=0\) the magnitude bound holds throughout. The bad blocks have normalized size \(O(L^2(L^3+H)\sqrt\delta+(H+1)M N_0/|I|)\), using the length of the smaller band and padding by whole blocks. The good blocks contribute \(O((N_0\delta)^{-1})\) by the geometric sum, in addition to the linearization error. Integer floors in these parameters do not affect the estimates.

Choose \(H=e^{\sigma Z}\), \(\delta=e^{-6\sigma Z}\), \(N_0=e^{8\sigma Z}\), \(\sigma<c_0/12\). The exponential sums normalized by the sample size are \(O(e^{-2\sigma Z+o(Z)})\) uniformly for the asserted \(M\), and Erdős–Turán–Koksma gives discrepancy \(O(e^{-\sigma Z})\). For each of the residues \(r,s\), select the interval on the unit circle running from \((r-\eta_0)/M\) to \((r-\eta_0/2)/M\), and respectively for \(s\), with \(\eta_0=e^{-\sigma Z/4}\). Their rectangle has area \(\eta_0^2/(4M^2)\), which dominates the discrepancy since \(M\le e^{\sigma Z/8}\). The sample size is \(\asymp |I|/M\). Rounding gives exactly the asserted residues of the genuine counts and \(0<\rho_C,\rho_P<\eta_0\). This proves (6) and the claimed coexistence with the code. This argument extends the earlier small-rectangle method to the shorter bands and to a shared growing count modulus. [Earlier subexponential discrepancy calculation](determinant241_bilateral.md)

## What lower prime-free blocks and upper prime strings yield for sum residues

Here is a genuine local mechanism for satisfying two fixed sum congruences, with an explicit missing hypothesis for an unbounded result. Suppose that throughout a range of integer pivots covering the full plateaus of \(M\) consecutive upper primes, the lower cut has \(B(t)=t+h\) and constant \(P(B(t))=U_*\). Suppose the upper primes in the string are all congruent to a fixed unit modulo \(M\), and each plateau contains at least \(6M\) integers. If

\[
 \gcd(h,M)\mid U_*-T(h),                                             \tag{7}
\]

then some pivot in the string has \(E_C,E_P>0\) and both divisible by \(M\). Solve \(ht_0+T(h)-U_*\equiv0\pmod M\), and fix a lift of \(t_0\) modulo \(2M\). This forces the lower congruence wherever the constant-shift description holds. The cumulative residues \(P(p)\pmod M\) cycle through all classes within the string. Choose the upper plateau whose residue matches \(T(t_0)\), and then choose \(t\equiv t_0\pmod{2M}\) within it. At most one such pivot has \(E_C=0\) since its affine slope is \(h>0\), and at most one has \(E_P=0\) since \(T\) is strictly increasing. The plateau has at least three representatives, so a false pair remains.

For fixed \(M\), the constant-shift and plateau-length hypotheses can hold on many actual monochromatic upper strings. For integer \(t\) in a fixed dyadic t-band, the upper plateau lengths are uniformly asymptotic to \(\sqrt{\log t}\) by the size of \(p(t)\) and triangular inverse. The lower count advances on each t-step by 0 or 1 at large heights because \(B(t)>t+1\). Hence the number of lower plateau steps is \(O(X/\log X)\), using \(J(t)=t+O(t/\log t)\) at the endpoints. Raw lower leaps of more than one are attributable to skipped lower primes, again \(O(X/\log X)\) in total. Outside these exceptional t-steps the lower cutoff advances exactly one and its prime prefix is constant. Each bad t-step belongs to the unions of full plateaus of only \(O(M)\) consecutive upper rank strings. Their number is negligible compared with a positive proportion of upper primes on a fixed sufficiently wide band. Maynard's Theorem 3.3 supplies such a proportion of monochromatic strings on suitable fixed bands by discarding the indices below a sufficiently small constant multiple of the upper endpoint. The size assertion alone gives no joint distribution of \(h\) and \(U_*\) on the remaining strings, so it does not establish (7). Nor does the selection inside a plateau impose the final outgoing gap at the same pivot. The gap code in (3)–(6) and this sum-residue mechanism therefore leave distinct unresolved conditions. [Maynard, Theorem 3.3](https://compositio.nl/Content/prize2018_maynard.pdf)

## Exact controls

All rows share \((J(t-1)-J(t),K(t-1)-K(t))=(0,0)\) and \((J(t+1)-J(t),K(t+1)-K(t))=(1,1)\).

| \(t\) | \(B\) | \(p\) | \(T(t)\) | \(E_C,E_P\) | \(S\) | modulus dividing both excesses |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 9 | 11 | 28 | 0, 0 | 11 | every modulus |
| 37 | 44 | 73 | 703 | 6, 9 | 431 | 3 |
| 1936 | 2085 | 5527 | 1875016 | 114, 222 | 1575713 | 6 |
| 29442 | 31053 | 97549 | 433430403 | 1380, 21210 | 384723465 | 30 |

All false rows satisfy the two observed gaps of the converse and give strictly positive residual sum smaller than \(B\). Thus each passes the small modulus in its row and fails the actual cutoff modulus. The script `python work/pivot_sieve244_controls.py` reconstructs the genuine sums and checks these facts. The earlier fixed-modulus result controls a prescribed difference of excesses at upper prime endpoints, as well as their parities. Section 76 also obtains two prescribed zero differences modulo every fixed modulus at arbitrarily large heights, with the displayed sums ordered \(C(b)<T(t)<P(p)\). In that arrangement \(b\) is below the canonical lower cutoff, and the prescribed prime need not be the first above \(T(t)\). Those results leave the simultaneous odd-modulus sum residues at both canonical inverse cutoffs with the same gap code open. [Existing difference congruences](CongruencesNearTheThreeSums.md).
