# A finite reduction for every prescribed nontriangular signed class

For any fixed nontriangular integer \(A\), consider the genuine triangular nonprime prefixes \(Y=C(B)=T(t)\) with \(U=P(B)>0\) and \(U\mid Y-A\). For every \(\epsilon>0\), all such cutoffs can be found by testing \(O_\epsilon((1+|A|)^{1/2+\epsilon})\) candidates for \(B\), in addition to the fixed previous catalog. Every candidate has \(O(1+|A|)\) binary digits. This counts candidate cutoffs and exact prime-sum queries. Evaluating a prime sum at an integer of that many digits can still be expensive. [Implemented small signed classes](RestosAteMil.md) · [Descent proof](../saltos-vieta/SignedRemainders.md)

Let \(B_*=36{,}200{,}000{,}000{,}000\), \(w=\log B\), and assume \(B>B_*\). Axler's bounds give \(U>B^2/(2w)\) and \(w-0.52<T(B)/U<w-0.50\). First inspect the contiguous initial range where \(U\le4|A|\). Its cutoffs satisfy \(B^2<8|A|\log B\), hence \(B=O(\sqrt{|A|\log(2+|A|)})\) by monotonicity of \(B^2/\log B\). One may stop this initial sweep at its first prime-sum value above \(4|A|\). [Explicit bounds](../sinal-exato/PotenciaPrimaInferior.md)

For the rest write \(Y=kU+A\), \(K=8A+1\), and \(n=4k+2\). Then
\[
 \frac{n+2}{4}=\frac{T(B)}{U}-\frac A U,\qquad
 \frac n4+0.75<w<\frac n4+1.27 .
\]
In particular \(n>118\). The nontriangular assumption means \(K\) is never an integer square. Without dividing by a gcd, apply the substitution \((x,y)\mapsto(nx-y,x)\) starting at \((B-t,B+t+1)\) as long as \(0<nx-y<x\). Stop with \(0<x\le y\), \(x^2+y^2-K=nxy\). The root \(z=nx-y\) cannot be zero.

If \(K>0\) then \(yz=x^2-K<x^2\), so a terminal pair has \(z<0\). Hence \(x<\sqrt K\), and \(y\mid K-x^2\). If \(K<0\) then \(z>0\), so a terminal pair has \(z\ge x\). In this case
\[
 0\le(y-x)(z-x)=(2-n)x^2+|K|
\]
implies \(x^2\le |K|/(n-2)\). Also \(y\mid x^2+|K|\). In both cases one enumerates \(O(\sqrt{1+|K|})\) possible positive \(x\), and all divisors of a nonzero positive integer at most \(2|K|\) for each \(y\). The elementary divisor estimate \(\tau(m)\ll_\epsilon m^\epsilon\) gives the claimed seed count. For example, for primes \(p\ge2^{1/\epsilon}\) use \(e+1\le2^e\le p^{\epsilon e}\); for the finitely many smaller primes the ratio \((e+1)/p^{\epsilon e}\) has bounded supremum. Each seed fixes \(n\) by the equation; discard the incorrect residue or size for \(n\). At every terminal seed retained here \(n\le |K|+2\) by the signed Vieta lemma, also directly by the terminal inequalities.

Reconstruct from each seed using \((x,y)\mapsto(y,ny-x)\) and \(B=(x+y-1)/2\), discarding nonintegral cutoffs. Each step multiplies \(2B+1=x+y\) by at least \(n/2\), since \(((n+1)y-x)/(x+y)\ge n/2\) for \(y\ge x\). Thus also \(B_{\rm next}/B\ge n/2\) at positive cutoffs. At most one point from that orbit lies in the displayed window for \(w\). One may locate it using integer recurrence powers and enclosing the exponentials in the window by rational arithmetic. Even the wider interval \(n/4<w<n/4+2\) has multiplicative width less than \(n/2\). The retained \(B\) satisfies \(\log B=O(1+|A|)\). Its true prime sum and the lower equations then decide the candidate, and a consecutive upper prime-prefix bracket decides the original triple condition. For a triangular fixed \(A\), the terminal case \(z=0\) instead leaves the unbounded Lucas branch, so this finite reduction does not apply to that branch. [Triangular branches](../ramos-vieta/RamosTriangulares.md)
