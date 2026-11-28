# Holding the upper prime prefix fixed

Let \(p_n\) be the \(n\)th prime, \(Y_n=P(p_n)\), and \(B_n\) the first integer with \(C(B_n)\ge Y_n\), where \(C(b)=T(b)-P(b)\). Use \(p_n\in[X,2X]\) and \(L=\log X\). For \(i,j\in[n,n+K]\), consider the positive integer
\[
 F_{i,j}=8(Y_i+P(B_j))+1.
\]
In counting different entries of a row, identify cutoffs with the same lower prime sum. In each row, for every fixed \(\varepsilon>0\) and all sufficiently large \(X\), the following hold at **every** starting prime.

* If \(K\le X^{1/3-\varepsilon}\), two different entries can have the same squarefree part only when both entries are squares.
* If \(K\le X^{1/2-\varepsilon}\), at most two different entries can be squares.

To see this, fix \(B=B_n\). The prime number theorem gives \(p_{n+K}\le3X\), \(B\asymp X/\sqrt L\), and \(Y_i-Y_n=O(KX)\). The inequality \(0\le C(B_j)-Y_j<B_j\) and the fact that every sufficiently large even number is a nonprime give \(B_j=B+O(1+K\sqrt L)\). Indeed all but the last nonprime added have total below \(Y_j-Y_n\), and each is at least \(B\). At the initial cutoff, \((2B-1)^2<F_{n,n}\le(2B+1)^2\). The uniform estimates for \(Y_i\) and for the lower prime sums therefore give \(\sqrt{F_{i,j}}=2B+O(1+K\sqrt L)\).

For \(j<j'\) with different sums let \(m=\pi(B_{j'})-\pi(B_j)>0\). The \(m\) added primes are all \(B+O(1+K\sqrt L)\). Rationalizing the root difference gives
\[
 \frac{\sqrt{F_{i,j'}}-\sqrt{F_{i,j}}}{2}
 =\frac{4(P(B_{j'})-P(B_j))}{\sqrt{F_{i,j'}}+\sqrt{F_{i,j}}}
 =m\bigl(1+O(K L/X)\bigr).
\]
If two entries are in one squareclass \(d\), the square of the left side is a positive integer of the form \(d h^2\), because the square roots after dividing by \(\sqrt d\) are odd integers. Since \(m=O(K\sqrt L)\), this integer differs from \(m^2\) by \(O(K^3L^2/X)\). In the first range they are equal, so \(d=1\).

When two entries are squares, the half-difference itself is an integer. Its distance to \(m\) is \(O(K^2L^{3/2}/X)\), less than one in the second range. Label the lower sums by their prime index \(s\). If one square occurs at \(s_0\), write its root as \(2a+1\). Every other square in the row must occur at an index \(s\) where \(Y_i+P(p_s)=T(a+s-s_0)\). The difference between the two sides is a strictly convex sequence in \(s\) throughout this interval of odd primes. Its first difference is \(p_{s+1}-(a+s+1-s_0)\), which increases strictly since successive odd primes are at least two apart. A strictly convex sequence has at most two zeros. This proves the second bound.

## At an exact match with the lower nonprime sum

Suppose \(Y=P(p)=C(B)\) at the first nonprime cutoff. Then \(Y+P(B)=T(B)\). Fix a constant \(0<c<1/\sqrt2\) and put \(H=\lfloor c\sqrt{B\log B}\rfloor\). For all sufficiently large \(B\), as \(b\) varies between \(B-H\) and \(B+H\), the only triangular value of \(Y+P(b)\) is \(T(B)\), with this one possible additional value: \(T(B+1)\) occurs if \(B+1\) is prime, from that prime until the next lower prime is added.

For \(b>B\), with added primes \(q_1<\cdots<q_m\), the difference from \(T(B+m)\) is \(\sum_j(q_j-B-j)\). Each summand is nonnegative. For \(m>0\), it vanishes in total only if \(m=1\) and \(q_1=B+1\), since consecutive integers above two cannot both be prime. For \(b<B\), list the removed primes in decreasing order. The difference from \(T(B-m)\) is \(\sum_j(B-j+1-q_j)\), which is positive for \(m>0\) because \(B\) is a nonprime. In either direction the surplus is at most the sum of the distances of the primes from \(B\) in the corresponding interval of length \(H\).

Uniformly for either interval, this weighted sum is at most \((1+o(1))H^2/\log H\). Partition the interval into \(\lceil\log H\rceil\) equal cells of length \(h\). The Brun–Titchmarsh inequality bounds the primes per cell by \((2+o(1))h/\log H\), uniformly in the cell location since \(\log h\sim\log H\). Weight each count by the largest distance in its cell and sum the resulting arithmetic progression. As \(\log H\sim(\log B)/2\), the surplus is at most \((2c^2+o(1))B\), strictly less than the distance to the next triangular number, which is at least \(B-H+1\). This proves the classification. The same classification holds by elementary counting for any integer \(H\) such that \(H^2<B-H+1\). [Brun–Titchmarsh for arbitrary intervals](https://arxiv.org/abs/2312.16090)

The theorem `mixed_prime_prefix_triangle_near_match` in Lean proves the classification on both sides of \(B\) under the elementary condition \(H^2<B-H+1\), with the actual prime and nonprime prefix sums. [Lean certificate](JanelaMistaNoEncontro.lean)

## Explicit windows at every possible later match

The [continuous computation](ContinuousCoverage.md) gives \(B>36\cdot10^{12}\) at every possible new triple match. At that scale, **the exact classification just proved holds for every lower cutoff within 18,600,000 integers of \(B\)**. Indeed each group of 2,310 consecutive integers has only 480 residues coprime to \(2\cdot3\cdot5\cdot7\cdot11\). For \(H=18,600,000\), split the distances into \(v=\lceil H/2310\rceil\) groups working backwards from \(H\). Their respective maximum weights are \(H-2310j\), for \(0\le j<v\). The weighted contribution on either side is at most \(480(vH-2310v(v-1)/2)=35,948,360,131,200<B-H+1\).

There are also two explicit conclusions for any fixed true prime sum \(Y\) with canonical cutoff \(B\ge36\cdot10^{12}\), including when \(C(B)>Y\). For cutoffs \(b\in[B-H,B+H]\) write \(F(b)=8(Y+P(b))+1\). If \(H=31,000\), different values of \(P(b)\) in one nontrivial squareclass are impossible. If \(H=5,300,000\), at most two different values of \(P(b)\) give a square. To check the first claim bound all roots in this window by
\[
 2B-1-4H < \sqrt{F(b)} < 2B+1+4H.
\]
These inequalities follow from \((2B-1)^2<F(B)\le(2B+1)^2\) by subtracting at most \(8HB\) or adding at most \(8H(B+H)\), and squaring the two outer bounds; here \(B>2H+1\). For any two cutoffs with \(m>0\) different prime summands, their root half-difference is between \(m(1-\eta)\) and \(m(1+\eta)\), where \(\eta=(6H+1)/(2B-1-4H)\). This follows by rationalizing and bounding each prime between \(B-H\) and \(B+H\). In the first window, \(m^2(2\eta+\eta^2)<1\), even using \(m\le480\lceil 2H/2310\rceil\) and the smallest permitted \(B\). In the second, the same bounds give \(m\eta<1\). The integer and convexity arguments above now apply. [Exact rational checks for all three windows](check_mixed_lower_windows.py)

An independent integer sieve checked the elementary windows at all four exact prime/nonprime matches with terminal prime at most 100,000 and lower cutoff at least four. Both alternatives occur: at \(p=3,B=4\), the lower prime 5 advances the triangular value from 10 to 15; at \(p=11,B=9\), the next integer 10 is composite. [Finite checker](check_mixed_lower_windows.py)

The argument applies at a single genuine match of prime and nonprime sums, including a hypothetical later triple match. It restricts the mixed values obtained by varying its lower cutoff. The possibility of that match itself remains open.
