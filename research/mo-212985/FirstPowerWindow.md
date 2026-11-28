# How close the reconstructed lower endpoint must be

Use \(p,Y,B,U,h,J,F\) as in the [terminal divisor test](TerminalGapFilter.md). Suppose \(hJ=2U\), \(h,J\) have opposite parities, \(0<h<J\), \(p\) is odd and \(p\nmid h\). Set

\[
 n=(J-h-1)/2,\qquad b'=(J+h-1)/2,\qquad k=|b'-B|.
\]

Then \(T(b')-T(n)=U\) and \(F(h)=8h^2(T(n)-Y)\). The first-power congruence \(p\mid F(h)\) is sufficient for an actual coincidence if

\[
 k(2B+k+1)+2B-2<2p.
\]

Indeed \(e=T(B)-(Y+U)\) is an integer in \([0,B-1]\). Hence \(|T(b')-(Y+U)|\le k(2B+k+1)/2+B-1<p\). This integer is a multiple of \(p\), so it vanishes. The strict lower and weak upper bound of the canonical triangular step give \(b'=B\), and \(T(n)=Y\). The simpler radius \(\lfloor(p-B)/(2B+1)\rfloor\) also suffices for genuine upper prime prefixes. This gives an exact test while allowing the reconstructed endpoint to differ from \(B\) before the congruence is checked. [Lean proof](JanelaDoPrimeiroModulo.lean)

The finer radius is asymptotic to \(p/B\) when \(p/B\to\infty\) and \(p/B^2\to0\), as for the genuine endpoints here. Its scale is sharp if the available information consists of the congruence, the endpoint positions, and approximations to the two prime sums. The next construction makes this limitation precise.

## Keeping the actual cut indices

There are arbitrarily large primes \(p\) with \(p>5B\) for which one can replace the two sums \(Y=P(p)\), \(U=P(B)\) by integers \(\widehat Y,\widehat U\) with errors \(o(B)\) in both. The true triangular cutoff \(A\), the nonprime cutoff \(B\), and \(h=B-A\) are preserved. The replacement passes the divisor, parity and first-power tests exactly, with \(F(h)/h^2=8p\), yet both target squares fail. It occurs at \(b'-B=\lfloor p/B\rfloor\), one unit outside the certified integer radius. These are constructed inputs to the congruence. The example at 34,059,983 uses the actual prime sums and establishes failure of the unrestricted first-power test.

For a proof, fix \(\alpha=2(\sqrt 2-1)\) and take \(m=4r\) for positive integers \(r\). Choose \(H=2^j\), with \(j\) the nearest integer to \((m+\alpha)^2/\log 2\). Then \(\sqrt{\log H}=m+\alpha+O(1/\sqrt{\log H})\). Write \(L=\log H\), \(\varepsilon=L^{-1/8}\). On these intervals at least \(c\varepsilon^2 H/L\) primes \(q\) have both canonical excesses \(E_T(q)=T(A(q))-P(q)\) and \(E_C(q)=C(B(q))-P(q)\) positive and smaller than \(\varepsilon\) times their respective indices. [Recurrence theorem and proof](CongruencesNearTheThreeSums.md)

Take \(p\) to be the prime immediately preceding \(q\). Discard the first prime of the interval and the pairs where a lower prime lies in \((B(p),B(q)]\). These disjoint lower intervals account for \(O(H/L^{3/2})\) pairs, since \(B(q)\asymp H/\sqrt L\). Discard also the pairs with \(q-p>H/L^2\). The sum of the upper gaps is at most \(H\), so there are at most \(L^2\) such pairs. Both losses are \(o(\varepsilon^2 H/L)\). In the remaining pairs, \(P(B(p))=P(B(q))\).

Write \(n=A(q)\), \(b'=B(q)\), \(A=A(p)\), \(B=B(p)\), and \(e_T=E_T(q)\), \(e_C=E_C(q)\). The prime-sum estimate \(P(x)=x^2(1+O(1/\log x))/(2\log x)\) gives \(q/n=m+\alpha+o(1)\) and \(q/b'=m+\alpha+o(1)\) uniformly in the interval. For the second estimate use \(C(B(q))=P(q)+O(B(q))\). [Prime-sum estimates](PrimitiveCofactor.md)

Now \(T(n-m)-P(p)=e_T+q-mn+T(m-1)=(\alpha+o(1))n\). This value is strictly between zero and \(n-m\), so \(A=n-m\). With the common lower prime sum, the same computation gives \(T(b'-m)-(P(p)+P(B))=(\alpha+o(1))b'\), proving \(B=b'-m\). In particular \(h=b'-n=B-A\). Also \(h\sim B/(2\log B)\), by factoring \(T(B)-T(A)=P(B)+O(B)\).

Set \(\widehat Y=T(n)-p\), \(\widehat U=T(b')-T(n)\). The errors are exactly

\[
 \widehat Y-P(p)=e_T+(q-p),\qquad
 \widehat U-P(B)=e_C-e_T .
\]

Both are \(O(\varepsilon B)\). The genuine cut indices of \(\widehat Y\) for \(T\) and \(C\) are still \(A,B\), since both excesses at \(p\) are \((\alpha+o(1))\) times the corresponding index. With \(\rho_D=p-mD-T(m)\) for \(D=A,B\), the constructed targets are \(T(A)-\rho_A\) and \(T(B)-\rho_B\). Both offsets are \((\alpha+o(1))D\), strictly inside their triangular steps. Moreover \(J=b'+n+1=2B+2m+1-h\) lies in \([B+1,2B+1]\), since \(h>2m\) eventually. The factor and parity conditions follow immediately. Finally \(T(n)-\widehat Y=p\), giving the stated value of \(F(h)/h^2\).

Because \(p/B=m+\alpha+o(1)\), the reconstructed displacement \(m\) equals \(\lfloor p/B\rfloor\). For \(G(k)=k(2B+k+1)+2B-2\), direct substitution gives \(G(m)=2p+2(B-1-\rho_B)>2p\) and \(G(m-1)=2p-2\rho_B-2m-2<2p\) for all sufficiently large members of this family. This proves the unit discrepancy between the actual displacement and the certified radius.

As a numerical control, at the prime \(p=201\,648\,875\,634\,779\), the true cutoffs are \(A=35\,409\,930\,323\,280\) and \(B=36\,001\,000\,455\,700\). Using \(m=5\), the constructed upper and lower sums differ from the genuine sums by \(+247\,956\,995\,232\) and \(-205\,351\,694\,409\), each less than \(0.007B\). The divisor congruence holds for those constructed values. The script accepts the path to the primesum executable with the flag \(\texttt{--primesum}\). [Exact numerical check](check_first_power_control.py)

## The corresponding true prime sums

For the primes retained in the proof, both true targets stay away from triangular numbers even after adding nearby multiples of \(p\). There is an absolute \(c_0>0\) such that for every integer \(\ell\) with \(|\ell-1|\le c_0L^{1/8}\), neither \(P(p)+\ell p\) nor \(P(p)+P(B)+\ell p\) is triangular.

To prove this for both targets at once, take \((Z,D,e)=(P(p),n,e_T)\) or \((P(p)+P(B),b',e_C)\). Then \(T(D)=Z+q+e\), with \(0<e<\varepsilon D\). In particular \(0<T(D)-(Z+p)=q-p+e<D\), proving the case \(\ell=1\). For \(v=\ell-1\ne0\), the prime-sum estimate and \(q-p\le H/L^2\) give \(p/D=m+\alpha+O(L^{-1/2})\). If \(Z+\ell p=T(D+j)\) for a nonnegative triangular index \(D+j\), then \(|j|=O((1+|v|)\sqrt L)\) by the exact difference of triangular numbers. Dividing this difference by \(D\) gives

\[
 \|v\alpha\|\ll\varepsilon+|v|/\sqrt L+(1+|v|)^2 L/D,
\]

where the norm is distance to the nearest integer. Since \(\alpha=2(\sqrt2-1)\) is a quadratic irrational, \(\|v\alpha\|\gg 1/|v|\). For instance \(\alpha\) satisfies \(x^2+4x-4=0\); evaluating at the nearest integer to \(v\alpha\) divided by \(v\) gives this lower bound by factoring over the two real roots. The two bounds contradict one another for \(1\le |v|\le c_0/\varepsilon\) once \(c_0\) is sufficiently small and \(H\) sufficiently large. This conclusion applies to the selected family of primes only.

The displacement that attains the boundary for the constructed inputs is positive. On the side \(b'\le B\), all \(k=B-b'\) with \(kB\le p\) work for \(p>B\). Indeed \(T(B)-T(b')=kB-k(k-1)/2<p\). The cases \(k=0,1\) follow directly from \(B<p\). Both this difference and the canonical excess \(T(B)-(Y+U)\) belong to \([0,p)\). If they agree modulo \(p\), they must be equal. [One-sided Lean proof](JanelaInferiorAssimetrica.lean)

## Approximations to any fixed power of the logarithm

For each fixed \(M>1\), arbitrarily large primes admit the same positive boundary example with each sum error \(O_M(B/(\log p)^M)\). At the very same primes, the divisor test on the genuine sums fails for the actual index difference \(h=B-A\). This last assertion concerns that particular \(h\).

Take the same octaves, now with \(\eta=L^{-M}\). There are \(\gg_M H\eta^2/L\) primes \(q\) with both excesses positive and \(O(\eta B(q))\). Discard the first and those with predecessor gap \(q-p>\eta H/\sqrt L\), at most \(O(\sqrt L/\eta)\) pairs. Keep every remaining pair, including the ones that cross a lower prime. [Rectangle discrepancy and the count of such primes](DiscrepancyAtTriangularIndices.md)

Write \(D=B(q)\), \(d=D-B(p)\) and \(r=\pi(D)-\pi(B(p))\). The \(d-r\) nonprimes in this interval sum to \(q+E_C(q)-E_C(p)\). First \(B(p)\sim D\) and this sum is \(O(q+D)\); since at least \(\lfloor d/2\rfloor\) of the terms in the interval are even, \(d=O(\sqrt L)\). Approximating each nonprime term by \(D\) now gives

\[
 d-r=m+\alpha-E_C(p)/D+o(1).
\]

Since \(0\le E_C(p)<B(p)\le D\) and \(0<\alpha<1\), the integer \(d-r\) equals \(m\). In particular \(E_C(p)=(\alpha+o(1))D\). Likewise \(n=A(q)=A(p)+m\) and \(E_T(p)=(\alpha+o(1))A(p)\) by the triangular-step calculation above.

Use \(b'=B(p)+m=D-r\) and again set \(\widehat Y=T(n)-p\), \(\widehat U=T(b')-T(n)\). Define

\[
 W=T(D)-T(D-r)-\bigl(P(D)-P(B(p))\bigr).
\]

The lower primes form an \(r\)-element subset of the last \(d\) integers through \(D\). Comparison with the largest and smallest possible \(r\) terms gives \(0\le W\le r(d-r)\). Hence

\[
 \widehat Y-P(p)=E_T(q)+(q-p),\qquad
 \widehat U-P(B(p))=E_C(q)-E_T(q)-W.
\]

The second correction \(W=O(L)\) is \(o(\eta D)\). These estimates give the two claimed errors. The canonical cutoffs remain \(A,B\) since their original excesses are \((\alpha+o(1))\) times their indices. All conclusions about the constructed factors, the failed square tests, and the window boundary follow as before from \(n=A+m,\ b'=B+m\).

Finally \(h=B-A\sim B/(2\log B)\), so \(|\widehat U-P(B)|<h\) for sufficiently large \(p\). If a parity-admissible factorization at that same \(h\) existed for the true lower prime sum, its indices would have the form \(A+s,B+s\) for integral \(s\). Then \(\widehat U-P(B)=(m-s)h\), forcing \(s=m\). For these indices \(T(A+m)-P(p)=q+E_T(q)\) lies strictly between \(p\) and \(2p\). Consequently the true first-power congruence fails.
