# At most two coincidences for each sufficiently large number of intervening primes

Let \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\ {\rm prime}}q\), and \(C(B)=T(B)-P(B)\). At a coincidence \(T(t)=C(B)=P(p)\), take the last nonprime \(B\) and last prime \(p\) in the respective sums. Write \(k=\pi(p)\), \(j=B-\pi(B)\), and \(m=\pi(p)-\pi(B)\). Thus \(m\) counts the primes strictly above \(B\) and up to \(p\). The known coincidence 28 has \(B=9,\ p=11,\ m=1\).

1. **28 is the only coincidence with \(m\le5{,}000{,}000{,}000{,}000\)**. This effective bound uses the continuous search and explicit estimates on primes.
2. **Each sufficiently large integer \(m\) can occur in at most two coincidences**, at any heights. The starting threshold in this assertion is asymptotic. Its proof uses the distribution of the primes added between successive lower cutoffs and the exact sum of their distances to the two outer endpoints.

More generally, if three distinct coincidences with \(B_0<B_1<B_2\) lie on one level \(k-r\pi(B)=\mathrm{constant}\), \(r>0\), then for every sufficiently large \(B_0\), with an absolute implied constant,
\[
 r^2\ \ge\ \tfrac14\bigl(\log\log B_0+\log\log\log B_0\bigr)-O(1). \tag{1}
\]
This includes slopes that vary with the three coincidences. We do not know whether even one further coincidence exists.

## The effective bound at one coincidence

Every prospective later coincidence has \(B>36\cdot10^{12}\) and \(p>201\cdot10^{12}\). The search at the lower cutoff excludes all smaller \(B\), and the continuous upper search excludes all primes through the indicated endpoint. For \(x\ge36\cdot10^{12}\) the known prime-sum bounds give \(T(x)/P(x)>\log x-0.52\). Consequently \(C(B)>(29/30)T(B)\) and
\[
 \frac{29}{30}B^2 <\frac{p(p+1)}{\log p-0.52}.
\]
Since \(\log p>32\), this gives \(B<2p/11\). [Continuous coverage](ContinuousCoverage.md) · [Prime-sum bounds and reciprocal estimates](PrimitiveCofactor.md)

Write \(w=\log p\). Dusart's Theorem 6.9 gives \(k\ge p(1/w+1/w^2)\) and \(\pi(B)<(26/25) B/\log B\). For the latter use his upper bound (6.7) and \(1+1/31+2.334/31^2<26/25\). Since \(B/\log B\) is increasing here, \(\log(11/2)<2\), and \(w/(w-2)<16/15\), we obtain
\[
 m > p\left(\frac{399}{500w}+\frac1{w^2}\right).
\]
Both \(p/w\) and \(p/w^2\) are increasing here. Substitution of \(201\cdot10^{12}\) and the upper bound \(33\) for its logarithm gives a lower bound greater than \(5\cdot10^{12}\). [Dusart, Theorem 6.9](https://arxiv.org/pdf/1002.0442#page=9) · [Exact checks of the numerical inequalities](check_interval_count_constants.py)

## Equal count levels confine the lower endpoints

Order the hits by \(B\); the values \(C(B)\) and prime endpoints increase strictly in this order. Put \(B=B_0,\ L=\log B,\ U=\log L\). It suffices for (1) to prove the bound when \(0<r\le\sqrt U\), since the larger slopes already satisfy it. The prime number theorem and \(T(t)=C(B)=P(p)\) give
\[
 t\sim B,\quad p\sim B\sqrt L,\quad k\sim B/\sqrt L.
\]
Uniformly for any other hit with lower endpoint \(b\ge B\), \(r\pi(b)=o(b/\sqrt{\log b})\) in this regime. Thus equality of the levels at \(B_0,B_2\) implies \(B_2/B_0\to1\). Indeed \(x/\sqrt{\log x}\) is eventually increasing, and its ratio at \((1+\epsilon)x,x\) tends to \(1+\epsilon\) for each fixed \(\epsilon>0\).

Set \(H=B_2-B_0\). Then \(H\to\infty\): the increase of the upper prime sum is at least \(p_0\) and at most \(HB_2\). In a length-\(H\) interval the Brun–Titchmarsh bound gives at most \(2H/\log H\) primes. All lower summands are \((1+o(1))B\), all upper summands are \((1+o(1))p_0\), and \(H-o(H)\) lower summands are nonprime. Therefore
\[
 (1+o(1))H/\sqrt L = k_2-k_0
      =r\bigl(\pi(B_2)-\pi(B_0)\bigr)\le 2rH/\log H .
\]
In particular \(H\le\exp((2+o(1))r\sqrt L)=B^{o(1)}\). The same argument applies to two hits on a common level. It takes no regularity assumption about the primes in that lower interval. [Montgomery and Vaughan, The large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

## The two increments have exactly the same rational slopes

Put \(K_i=k_i-k_{i-1}\) and \(q_i=\pi(B_i)-\pi(B_{i-1})\) for \(i=1,2\). All are positive integers, \(K_i=rq_i\), and \(K_i=B^{o(1)}\). The interval \((p_0,p_0+p_0^{3/5}]\) contains asymptotically \(p_0^{3/5}/\log p_0\) primes and hence contains all the newly added upper primes. Also \(t_2-t_0=O(H)\) by the exact triangular increment and \(t_0\sim B\). [Guth and Maynard, Corollary 1.3](https://arxiv.org/abs/2405.20552)

In each segment the sum of the new upper primes equals both the sum of the new triangular summands and the sum of the new nonprimes. Dividing by the numbers of terms gives the two ratios of their means. In both segments,
\[
 \frac{\Delta t_i}{K_i}=\frac{p_0}{t_0+1/2}+O(p_0^{-1/3}),\qquad
 \frac{\Delta j_i}{K_i}=\frac{p_0}{B_0}+O(p_0^{-1/3}).
\]
Indeed the means of the added primes differ from \(p_0\) by \(O(p_0^{3/5})\), and the lower means differ from their respective displayed reference points by \(O(H+1)\). Division by quantities of order \(B_0\) gives the claimed errors. Distinct rationals with denominators \(K_1,K_2\) are at distance at least \(1/(K_1K_2)=p_0^{-o(1)}\). Thus each of these two ratios is **exactly** the same in the two segments.

Write \(\Delta B_i=hq_i,\ \Delta t_i=a q_i\). These common rational slopes exist since \(\Delta B_i=\Delta j_i+q_i\). The preceding estimates yield
\[
 \frac{a^2-(h-1)^2}{r^2}=1+O(U/L),\qquad
 \frac{a-(h-1)}{r}\sim\frac{1}{2\sqrt L}. \tag{2}
\]
For the first relation multiply \(p_0^2/(t_0+1/2)^2=\log p_0+O(1)\) by \(1-(t_0+1/2)^2/B_0^2=1/L+O(L^{-2})\). These follow from \(T(t_0)=P(p_0)=T(B_0)-P(B_0)\) and \(2P(x)/x^2=1/\log x+O((\log x)^{-2})\). Also \(\log p_0=L+\frac12\log L+O(1)\). Divide the resulting first relation by \((a+h-1)/r\sim2\sqrt L\) for the second. Since \(\Delta t_i-\Delta j_i\) is a positive integer, (2) forces \(K_i\ge(2-o(1))\sqrt L\). Thus \(q_i\gg\sqrt L/r\) and both \(q_i\) tend to infinity.

## Distances of the actual lower primes from the outer endpoints

Let \(\mu_i\) be the mean of the \(q_i\) primes in \((B_{i-1},B_i]\). At each hit \(P(B_i)=T(B_i)-T(t_i)\). Taking its differences gives
\[
 \mu_i=h(B_{i-1}+1/2)-a(t_{i-1}+1/2)
                 +(h^2-a^2)q_i/2 .
\]
In particular \(\mu_2-\mu_1=(h^2-a^2)(q_1+q_2)/2\), and hence
\[
 (\mu_1-B_0)+(B_2-\mu_2)
   =\tfrac12(q_1+q_2)\bigl(a^2-(h-1)^2+1\bigr). \tag{3}
\]
The left side uses the first segment's distances measured from the left endpoint and the second segment's distances measured from the right endpoint. Lean checks the quadratic identity and its version with denominators cleared. The localization and sieve bounds are the analytic parts of the proof. [Lean proof of the identity](MediasEmAcertosColineares.lean)

For \(q\) primes on one side of any integer endpoint let \(d_i\) be their sorted distances from that endpoint. The interval of length \(y=d_i+1\) contains at least \(i\) primes, counting a possible boundary endpoint correctly. For \(i\ge3\), \(y\ge i\), so Brun–Titchmarsh implies first \(y\ge i\log i/2\), then
\[
 d_i\ \ge\ \tfrac12 i\bigl(\log i+\log\log i-\log2\bigr)-1.
\]
Summing gives a mean distance at least \(\tfrac14q(\log q+\log\log q)-O(q)\), uniformly in the endpoint. For example \(\sum_{i\le q}i\log i=\tfrac12q^2\log q+O(q^2)\) by integration. For the double logarithm, the terms \(i>\sqrt q\) have \(\log\log i\ge\log\log q-\log2\), and the discarded weight is \(O(q)\).

Both \(q_i\gg\sqrt L/r\) and \(r\le\sqrt U\), so each satisfies \(\log q_i\ge \frac12 U-\frac12\log U-O(1)\) and \(\log\log q_i\ge\log U-O(1)\). Applying the mean bound to both terms in (3) and dividing by \(q_1+q_2\) therefore gives
\[
 r^2(1+O(U/L))+1
       \ge \tfrac14(U+\log U)-O(1).
\]
Here \(r^2U/L=o(1)\). This proves (1). In particular \(r=1\) is impossible for three hits once the smallest \(B\) is sufficiently large. The finitely many smaller cutoffs give only finitely many values of \(m\), which proves the assertion for all sufficiently large \(m\).

## Checks on genuine prime and nonprime prefix overlaps

For the 13 recorded positive values where \(P(p)=C(B)\), the two independent prime-counting methods of Deléglise–Rivat and Gourdon agreed at all 26 endpoints. The 13 values of \(m\) are all distinct. The first two are 0 at \(B=4,p=3,Y=5\) and 1 at \(B=9,p=11,Y=28\). None of the 286 triples of count points \((\pi(B),\pi(p))\) was collinear. A separate sieve through \(B=300{,}000\) recovered exactly the first six overlaps. Only 28 is triangular among those 13 positive values. This finite check uses pairs of sequences and is independent of the asymptotic three-hit argument. [Per-point counts and exact collinearity checks](prime_nonprime_overlap_levels.json) · [Reproduction](prime_nonprime_overlap_levels.py) · [Input overlaps](auditoria_normas_a154587.md)
