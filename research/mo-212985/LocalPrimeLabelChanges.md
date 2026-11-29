# What individual small-divisor tests can establish about a second solution

Write \(P(x)\) for the sum of all primes up to \(x\), \(T(x)=x(x+1)/2\), and \(C(x)=T(x)-P(x)\). The following construction measures how much primality information a proposed exclusion of an isolated coincidence uses.

Fix \(17/30<\alpha<0.99\) and \(0<\sigma<1/19\). For **every sufficiently large triangular number \(Y\)** there are a genuine prime \(p\), a genuine nonprime \(B\), and a subset \(A\) of the positive integers such that

\[
 \sum_{a\in A,\,a\le p}a=Y=\sum_{a\notin A,\,1\le a\le B}a.
\]

The set \(A\) agrees with the genuine primes everywhere except in the two disjoint intervals of radius \(H_x=\lfloor x^\alpha\rfloor\) about \(x=B,p\). In each interval at most \(O(1+x/H_x)\) labels change. Every added integer is composite and has all prime factors greater than \(H_x^\sigma\). The number of selected integers on each side of the center, the total selected sum over both sides, and the center's own label are preserved. At every cutoff outside these intervals the cumulative count and sum of \(A\) agree exactly with the true prime count and sum. This theorem concerns alternative subsets. An actual second solution requires both equalities for the genuine primes themselves.

## Eight changes at actual cutoffs

At \(B=14{,}793{,}444\) and \(p=59{,}735{,}051\), the true values are \(P(B)=6{,}841{,}094{,}339{,}054\) and \(P(p)=C(B)=102{,}581{,}905{,}748{,}236\). A sieve from 2 independently checks both sums. The latter value is 479,334 below the triangular value \(T(14{,}323{,}540)=102{,}581{,}906{,}227{,}570\). Replacing the selected integer in the first column of each row by the one in the second gives that triangular value at both cutoffs.

| Genuine prime removed | Composite added | Prime factorization | Side |
|---:|---:|---:|:---|
| 14,793,061 | 14,313,727 | 2,371 × 6,037 | below \(B\) |
| 14,794,019 | 15,273,353 | 1,171 × 13,043 | above \(B\) |
| 59,255,503 | 59,734,837 | 5,021 × 11,897 | below \(p\) |
| 60,214,703 | 59,735,369 | 2,707 × 22,067 | above \(p\) |

Eight changed labels are the minimum for *these two disjoint windows and these conservation requirements*. Each window requires a nonzero shift on both sides. Keeping the count on each side requires at least one deletion and one insertion there. To reproduce the counts, sums, primality and factorizations, run the linked Python checker. [Checker](check_four_balanced_exchanges.py) · [Exact record](four_balanced_exchanges.json) · [True overlaps](prime_nonprime_overlap_levels.json)

## Moving a prescribed even amount in a short interval

Fix a large center \(x\), set \(H=\lfloor x^\alpha\rfloor\), and choose any even integer \(E=O(x)\). We change the selected sum on the left of the center by \(E\), and on the right by \(-E\). Split each amount into \(O(1+|E|/H)\) chunks \(2n\) with \(|n|\le H/32\). On each side choose two unused genuine primes \(s_1,s_2\) at distances between \(H/2\) and \(3H/4\) from \(x\). There are \(\gg H/\log x\) such primes on each side by the short interval prime number theorem. Its exponent may be taken strictly between \(17/30\) and \(\alpha\), absorbing the fixed fraction in the interval length. Since \(H^2\gg x\log x\), there are enough source primes for every chunk. [Guth and Maynard, Corollary 1.3](https://arxiv.org/html/2405.20552v2#S1)

Replace these two primes by
\[
 a=s_1+2d,\qquad b=s_2+2(n-d),\qquad |d|\le H/32 .
\]
Both positions stay strictly on the original side and inside the window. Their sum increases by exactly \(2n\). We show that \(a,b\) can always be chosen distinct, new, composite, and free of prime factors at most \(z=H^\sigma\).

Choose two distinct primes in \((z,4z]\) and require respectively that they divide \(a,b\). These conditions specify one class for \(d\) modulo their product by the Chinese remainder theorem. They force compositeness since \(a,b\asymp x\). For each odd prime \(\ell\le z\), at most two classes of \(d\bmod\ell\) give \(\ell\mid ab\). For the finitely many odd primes \(\ell\le M\), with \(M\) a fixed sufficiently large constant, choose a single surviving residue per prime. We are left with a progression of \(N\asymp H/z^2\) positions. For each prime \(M<\ell\le z\), its \(\nu_\ell\le2\) forbidden classes have the same multiplicity on this progression.

The following elementary truncation gives \(\gg N/(\log z)^2\) survivors. Divide \((M,z]\) into bands \((z^{2^{-j-1}},z^{2^{-j}}]\) for \(j=0,1,\ldots\), trimming the last band at \(M\). In each nonempty band \(\sum\nu_\ell/\ell\le2\) holds after fixing \(M\), since \(\sum_{u<\ell\le u^2}1/\ell=\log 2+o(1)\) over primes. The last band lies in \((M,M^2]\) if it was trimmed. Its independent survival probability \(V_j=\prod(1-\nu_\ell/\ell)\), and that of every other band, exceeds \(e^{-3}\) for large fixed \(M\).

Let \(U_j\) be the upper inclusion-exclusion sum truncated at the even order \(m_j=6+2j\) in that band, and \(D_j\) the unsigned elementary sum of order \(m_j+1\). For the actual survival indicator \(I_j\), Bonferroni gives \(0\le I_j\le U_j\) and \(I_j\ge U_j-D_j\). Telescoping the products gives
\[
 \prod I_j\ \ge\ \prod U_j-\sum_j D_j\prod_{k\ne j}U_k.
\]
Evaluate the right side first for independent uniform residues at each prime. Writing expectation as \(\mathbb E\), one has \(\mathbb E U_j\ge V_j\) and \(\mathbb E D_j\le2^{m_j+1}/(m_j+1)!\). The sum of the latter bounds over \(j\ge0\) is less than \(0.027\), so \(\sum_j\mathbb E D_j/\mathbb E U_j<0.55\). The independent main term is at least \(0.45\prod V_j\gg 1/(\log z)^2\) by Mertens' product estimate and \(\nu_\ell\le2\).

For the actual interval of \(N\) progression indices, each squarefree modulus \(q\) in any one expanded product has coefficient of absolute value at most one. Its count differs from \(N\prod_{\ell\mid q}(\nu_\ell/\ell)\) by at most \(2^{\omega(q)}\), by counting the CRT residue classes. All these moduli satisfy \(q\le z^{17}\), since \(\sum_{j\ge0}(6+2j)2^{-j}=16\) and only one band can use one extra prime. For \(D=z^{17}\), \(\sum_{q\le D}2^{\omega(q)}\le\sum_{q\le D}\tau(q)\le D(1+\log D)\). There are \(O(1+\log\log z)\) products. Their combined error is \(o(N/(\log z)^2)\) since \(19\sigma<1\).

At most \(O(1+x/H)\) choices of \(d\) collide with previously used destinations, and at most one has \(a=b\). These exceptions are \(o(N/(\log z)^2)\), because \(\alpha(2-2\sigma)>1\) throughout the given parameter range. No destination coincides with a genuine source prime. Applying this construction to every chunk proves the prescribed shift and both conservation laws.

## Choosing the two centers

At the first prime cutoff reaching \(Y\), the overshoot is bounded by the last prime. If needed, move to the preceding prime cutoff to change parity. This gives a genuine \(p\) with \(Y-P(p)\) even and \(O(p)\) in absolute value. For the lower sequence, start at the first nonprime cutoff reaching \(Y\). At or within five positions below it there is an odd multiple of 3. Use this cutoff or its immediately preceding nonprime cutoff. Crossing the odd term flips parity, so one of the two gives \(C(B)-Y\) even. Moving a bounded number of integer positions costs \(O(B)\) in the sum. The prime number theorem yields \(P(p)\sim p^2/(2\log p)\), while \(C(B)\sim B^2/2\). Consequently \(p/B\sim\sqrt{\log B}\), and the two windows are disjoint for large \(Y\).

Apply the construction with \(E=Y-P(p)\) at \(p\) and \(E=C(B)-Y\) at \(B\). Restoring the total over the lower window makes its net contribution vanish at the upper cutoff. Both equalities follow. One may also choose successively larger triangular targets so that all new windows lie beyond the preceding ones. Taking the union of their edits produces one set with infinitely many prescribed coincidences, since each completed window changes neither count nor sum beyond its endpoint.
