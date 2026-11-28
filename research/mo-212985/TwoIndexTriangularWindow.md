# Moving the triangular index and the lower prime cutoff together

Write \(T(t)=t(t+1)/2\), \(P(b)=\sum_{q\le b,\ q\ {\rm prime}}q\), and \(C(b)=T(b)-P(b)\). At any prospective further solution \(P(p)=T(t)=C(B)\), the integer \(B\) is the last nonprime. For **every** \(1\le |a|\le59\) and **every** integer \(b\) within 2,300,000 of \(B\), the mixed value \(T(t+a)+P(b)\) is never triangular. The two displacements are independent. For \(a=0\) the only possible values that are triangular are \(T(B)\) and, if \(B+1\) is prime, \(T(B+1)\). The assertion allows the original triple at the center. The same estimates apply at any triangular/nonprime intersection with \(B\ge36\cdot10^{12}\), irrespective of the upper prime sum. [Previous result with the upper value fixed](NearbyMixedCutoffs.md)

## Exact integer criterion for both displacements

In fact the method works about any nonnegative indices \(t,B\), with signed error \(e=C(B)-T(t)\). For a new cutoff \(b\), set \(m=\pi(b)-\pi(B)\), \(M=B+m\) and
\[
K=P(b)-P(B)-T(M)+T(B).
\]
For \(b\ge B\), \(K\) is the sum of \(q_i-B-i\) over the added primes in increasing order, with ranks starting at one. For \(b<B\), it is the sum of \(B-i+1-q_i\) over the removed primes in decreasing order. In either case \(K\ge0\). For a signed shift \(a\) with \(x=t+a\ge0,\ N=M+a\ge0\), direct subtraction gives
\[
T(x)+P(b)-T(N)=K-e-a(M-t).
\]
Between \(-N\) and \(N+1\), excluding both endpoints, the sole possible residual of another triangular value from \(T(N)\) is zero. In this band a square test is exactly the linear condition \(K-e=a(M-t)\), and the final triangular index must be \(N\). In particular, if \(e=0\) and \(0\le K<M-t\), the only possible \(a\) is zero. Both sides of \(B\), both signs of \(a\), and arbitrary lower prime sums from the official statement are covered by the Lean theorems. [Lean source](DeslocamentoNosDoisIndices.lean)

Outside the central gap, let \(j\) be the shift from \(N\) to the proposed triangular index. The necessary and sufficient condition, provided \(N+j\ge0\), is
\[
K-e-jM-j(j+1)/2=a(M-t+j).
\]
This leaves at most one possible input shift per \(j\) when the coefficient is nonzero. To enumerate all \(|a|\le A\) with \(M\ge A\), it suffices to test
\[
|j|\le \frac{2(|K-e|+A|M-t|)}{M-A+1}.
\]
Indeed \(2|T(N+j)-T(N)|=|j|(2N+j+1)\) and \(N+j\ge0\). The verifier also handles a zero coefficient. The level equivalence is checked by the same Lean source.

## Explicit constants

Write \(s=B-t\), \(L=\log B\), and \(z_B=T(B)/P(B)\). At an exact anchor, \(s(2B+1-s)=B(B+1)/z_B\). For \(B\ge B_0=36\cdot10^{12}\) the established bounds are \(L-0.52<z_B<L\). They follow from the two-sided bounds for the sum of primes by substitution in the reciprocal, as shown by the explicit polynomial inequalities. [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf) · [Derivation of the reciprocal bounds](PrimitiveCofactor.md)

Consequently \(s>B/(2\log B)>B_0/64\). Here \(2B+1-s\le2B\) and \(B/\log B\) is increasing. Also \(s<B/60\). Indeed \(s(2B+1-s)\) increases for \(0\le s\le B\), and at \(B/60\) it exceeds \(119B^2/3600\), greater than \(B(B+1)/(L-0.52)\) since \(L>31\).

Set \(H=2,300,000\). On either side the surplus is bounded by the sum of prime distances from \(B\). In blocks of 2,310 consecutive offsets at most 480 can be coprime to 2,310. All primes in these windows exceed 11. With \(v=\lceil H/2310\rceil\), pairing each block with its largest distance gives
\[
K\le480(vH-2310v(v-1)/2)=550,162,512,000 < B_0/64-H.
\]
Thus \(K<s+m=M-t\). Moreover \(K+59(s+H)<B-H-59\), as \(K+60H+59<B_0/60\). These inequalities place \(K-a(M-t)\) strictly between \(-N\) and \(N+1\) for every \(|a|\le59\). This proves the exclusion. For \(a=0\), the earlier fixed-input theorem applies since \(H^2<B-H+1\). The numerical inequalities are checked with rationals. The Lean theorem \(\texttt{effective_rectangle}\) takes the estimates on \(s,m,K\) as hypotheses and certifies the resulting integer exclusion. [Exact constants and enumeration](check_two_index_window.py)

There is a corresponding growing window. For fixed \(0<c<1/2\) and \(0<\eta<2\), all sufficiently large exact anchors have the same exclusion when \(1\le |a|\le(2-\eta)\log B\) and \(|b-B|\le c\sqrt B\). The prime number theorem gives \(s\sim B/(2\log B)\). Partition a window of length \(H=\lfloor c\sqrt B\rfloor\) into \(\lceil\log H\rceil\) cells, use Brun–Titchmarsh in each cell and weight each prime by the largest distance in its cell. This gives \(K\le(1+o(1))H^2/\log H\le(2c^2+o(1))B/\log B\). Thus \(K<s-H\), while \(K+|a|(s+H)\le(1-\eta/2+o(1))B<N\). [Weighted interval estimate in detail](NearbyMixedCutoffs.md)

## Published triangular prime sums

At each of the ten published positive triangular prime sums \(P(p)=T(t)\), take the first \(B\) with \(C(B)\ge P(p)\). We enumerated all distinct lower prefixes for \(|b-B|\le\lfloor\sqrt B\rfloor\) and all \(|a|\le\min(59,t,\lfloor B/(2(B-t))\rfloor)\). One program enumerated the candidate levels with a segmented sieve and checked the input sums by Deléglise–Rivat. A separate program used primesieve, Lagarias–Miller–Odlyzko for the exact boundary sums, and integer square roots for every candidate pair. It checked 8,882,773 pairs and reproduced all four mixed coincidences across the ten rectangles. [Recorded windows and witnesses](two_index_windows.json) · [Independent square-root enumeration](audit_two_index_window.py) · [OEIS A066527](https://oeis.org/A066527)

Of the eight upper triangular sums greater than 28, only the one at \(p=1327,\ t=516,\ B=564\) has any mixed coincidence in its rectangle: \(T(513)+P(563)=T(561)\). It uses a different upper value. At the largest published upper crossing (\(p=8,895,645,933,511\)), all 92,025 distinct lower prefixes, combined with all 55 triangular indices in the window, give zero hits. Direct comparison on 42 additional small neighborhoods exercised both signs of the shift and of the neighboring level.
