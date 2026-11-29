# Windows for pairs with a fixed index increment difference

Let \(T(t)=t(t+1)/2\), \(P(x)=\sum_{p\le x}p\) over primes, and \(C(B)=T(B)-P(B)\). At a triple \(T(t)=P(p)=C(B)\), take the last prime \(p\) and last nonprime \(B\). Write \(j=B-\pi(B)\) for the nonprime rank. For any two distinct triples in increasing order, use primes on the symbols for the later one and let

\[
 K=\pi(p')-\pi(p),\qquad J=j'-j,\qquad W=t'-t,\qquad n=W-J.
\]

For each fixed positive integer \(n\), the earlier upper endpoints of all such pairs lie in \(O_n(1+\log\log X)\) windows up to \(p\le X\). A window has one common value of \(K\) and has diameter \(O_{n,\epsilon}(p^{17/30+\epsilon})\) at large \(p\). If the earlier endpoints of two pairs with this \(n\) satisfy \(p_1<p_2\) and their \(K\)'s differ, then

\[
                 \frac{\log p_2}{\log p_1}\ge \exp(1/(2n^2))-o_n(1).
\]

These statements are unconditional. Up to \(p\le X\) there are \(O_{n,\epsilon}(X^{17/30+\epsilon})\) pairs with this \(n\), since a large upper dyadic band meets the endpoints of at most one label and each earlier endpoint has at most one later partner with the specified \(n\). At most \(n-1\) triples lie between the two endpoints of an individual pair. A single further triple is compatible with these bounds.

For \(n=1\) there is also an effective exclusion. **No such pair has earlier nonprime cutoff \(36{,}000{,}000{,}000{,}000\le B\le10^{16}\)**, regardless of the later cutoff. The proof checks a finite cover using rational enclosures. [Verifier](check_unit_increment.py) · [Covering record](unit_increment.json) · [Second partition](unit_increment_alt.json)

## Span and exact slopes

Set \(v(x)=2P(x)/x^2\), \(L=\log B\), \(w=\log p\), and \(s=(t+1/2)/B\). Then

\[
v(x)=\frac1{\log x}+\frac1{2(\log x)^2}+O((\log x)^{-3}),\qquad
s^2=1-v(B)+1/B+1/(4B^2),\qquad (p/B)^2v(p)=1-v(B)+1/B .
\]

It follows that \(p\sim B\sqrt L\) and \(w-L=\tfrac12\log L+O((\log L)/L)\). For the second relation, first take logarithms of \((p/B)^2v(p)=1+O(1/L)\) to see \(2(w-L)=\log w+O(1/L)\), then substitute \(w=L+O(\log L)\). [Axler, equation (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

For consecutive nonprime cutoffs \(b<c\), write \(\rho(b)=T^{-1}(C(b))\) for the nonnegative real inverse. Consecutive nonprimes differ by at most two beyond 2. The exact increment is

\[
\rho(c)-\rho(b)=\frac{c}{(\rho(b)+\rho(c)+1)/2}
                =1+\frac1{2\log c}+O((\log c)^{-2}).
\]

Use the squared identity for \((\rho(c)+1/2)/c\) and the bound \(c-b\le2\) in the analogous identity for \(b\). In particular \(n>0\) once \(B\) is large. For fixed \(n\) the excess over one of each of the first \(\lceil 3nL\rceil\) steps is \((1+o(1))/(2L)\) uniformly, because their cutoffs are within \(O_n(L)\) of \(B\). Their combined excess exceeds \(n\). All subsequent steps also have positive excess. Therefore \(J=O_n(L)\), \(B'-B=O_n(L)\), and \(W=J+n=O_n(L)\). Since \(Kp\) is less than the common increment, which is \(O_n(BL)\), \(K=O_n(\sqrt L)\).

Fix any \(17/30<\vartheta<0.99\). The uniform short-interval prime number theorem supplies \(\gg p^{\vartheta}/\log p\) primes in \((p,p+p^{\vartheta}]\). This is more than \(K\), so \(p'-p\le p^{\vartheta}\) at large \(p\). If \(\mu_P,\mu_C,\mu_T\) are the means of the new upper primes, new nonprimes and new triangular summands, then exactly \(K\mu_P=J\mu_C=W\mu_T\). Here \(\mu_P=p+O(p^{\vartheta})\), \(\mu_C=B+O_n(L)\), and \(\mu_T=t+1/2+O_n(L)\). Thus

\[
 \frac{W}{K}=\frac{p}{t+1/2}+O_n(p^{\vartheta-1}\sqrt L),\qquad
 \frac{J}{K}=\frac{p}{B}+O_n(p^{\vartheta-1}\sqrt L).
\]

The second formula retains the mean of the actual nonprime increment. Both errors are smaller than every fixed inverse power of \(L\). [Guth and Maynard, Corollary 1.3](https://arxiv.org/html/2405.20552v2#S1)

## The integer that separates the windows

Subtract the two slopes to obtain \(n/K=(1-s)/\sqrt{v(p)}+O_n(L^{-10})\), using \((p/B)^2v(p)=s^2-1/(4B^2)\). In particular \(n/K=(2\sqrt L)^{-1}(1+O((\log L)/L))\). Squaring the slopes and subtracting gives

\[
\frac{W^2-J^2}{K^2}=
\frac{v(B)}{v(p)}+O_n(L^{-10})
=1+\frac{\log L}{2L}+O\!\left(\frac{\log L}{L^2}\right).
\]

For the first equality use \((p/B)^2(s^{-2}-1)\) and the two exact identities for \(s^2\) and \(v(p)\). For the second use \(v(B)/v(p)=(w/L)(1+O((\log L)/L^2))\): the relative second terms \(1/(2L)\) and \(1/(2w)\) differ by \(O((\log L)/L^2)\), and their two errors are each \(O(L^{-2})\).

The integer \(E=W^2-J^2-K^2=2Jn+n^2-K^2\) therefore satisfies

\[
 E=2n^2\log L+O_n((\log L)^2/L)
   =4n^2\log(K/(2n))+O_n((\log K)^2/K^2).                  \tag{1}
\]

Indeed \((K/(2n))^2=L+O(\log L)\). For all sufficiently large \(K\), the error in (1) is less than \(1/2\), so one \(K\) determines at most one \(E\) and hence one \(J\). If \(K'>K\), the two main terms differ by at least \(4n^2\log(1+1/K)\), which dominates the combined errors, including when \(K'\) is arbitrarily larger. Thus the integral labels \(E\) strictly increase with distinct \(K\). Also \(E=2n^2\log\log p+o_n(1)\). Distinct labels at large \(p_1,p_2\) are ordered by \(p\), and differ by at least one, proving the displayed spacing. The count up to \(X\) follows by counting integral \(E\) of size \(O_n(1+\log\log X)\).

The congruence \(E\equiv n^2-K^2\pmod{2n}\) proves the stronger separation factor \(\exp(1/n)-o_n(1)\) for distinct windows whose \(K\)'s have the same square residue modulo \(2n\). At \(n=1\), the residue 6 modulo 8 cannot occur for \(E\) once \(p>2\). In that case \(E=2W-1-K^2\), so residue 6 would force \(K\) odd and \(W\) divisible by 4. But all the added upper primes are odd, and \(T(t+W)-T(t)=W(2t+W+1)/2\) is even when \(4\mid W\). The two equal increments would have opposite parity. Thus at most \((7/4)\log\log X+O(1)\) windows are possible up to \(X\) for \(n=1\).

## A thin window for a specified label

Suppose two pairs have the same large \(K\). Then they have the same \(J,W\). Set \(A(x)=x/\sqrt{2P(x)+1/4}\). The genuine slopes imply \(A(p_i)=W/K+O_n(p_i^{\vartheta-1}\sqrt{\log p_i})\) at both earlier endpoints \(p_i\). Since \(A(x)^2=\log x-1/2+O(1/\log x)\), this already forces \(p_2/p_1=1+O(1/\log p_1)\).

For \(x^{\vartheta}\le h\le x^{0.99}\), the same Guth–Maynard corollary gives \(P(x+h)-P(x)=xh/\log x\,(1+O((\log x)^{-3}))\) uniformly. Each prime in the interval differs from \(x\) by at most \(h\), so the weight-freezing error is negligible at this logarithmic precision. Expanding the exact quotient of \(A(x+h)\) and \(A(x)\) gives

\[
 \frac{A(x+h)}{A(x)}=1+\frac{h}{2x\log x}
                   +O\!\left(\frac{h}{x(\log x)^2}+\frac{h^2}{x^2}\right).
\]

In particular \(A(x+h)-A(x)\gg h/(x\sqrt{\log x})\). For larger \(h\le x/2\), divide the interval into pieces of equal real lengths between \(2x^{\vartheta}\) and \(4x^{\vartheta}\) for large \(x\). Those lengths satisfy the required short-interval inequalities at all the piece starts. Summing yields the same lower bound. Taking \(x=p_1\) and \(h=p_2-p_1\) shows \(h\ll_n p_1^{\vartheta}\log p_1\), also true trivially for \(h<x^{\vartheta}\). Given any \(\epsilon>0\), choose \(\vartheta\) strictly between \(17/30\) and \(\min(0.99,17/30+\epsilon)\) to absorb the logarithm. This confines every endpoint for this label to a window anchored at its least endpoint. There are only finitely many earlier cutoffs below the asymptotic threshold and at most one later endpoint for each of them for a given \(n\), since \(\rho-j\) increases strictly at nonprime cutoffs beyond 2.

## Effective check for one unit of excess

Let \(B\) lie in the closed stated range. Axler's upper and lower polynomials enclose \(v(x)\) between \(F_{3/10}(1/\log x)\) and \(F_{53/40}(1/\log x)\), where \(F_c(u)=u+u^2/2+u^3/2+cu^4\). They give \(\rho(x)<(79/80)x\) for \(36\cdot10^{12}\le x\le2\cdot10^{16}\), by the squared formula and \(v(x)>1/38\). Thus each of the first 81 nonprime steps beyond \(B\) has real triangular increment strictly larger than \(82/81\): its mean triangular endpoint is at most \(\rho(c)+1/2<(81/82)c\). After those steps the excess is greater than one, so a pair with \(n=1\) has \(J\le80\), \(B'-B\le160\), and \(W\le81\). All following nonprime steps have positive excess since \(\rho(c)<c\) and consecutive cutoff summands are strictly larger than an increment of one from the previous triangular index. More explicitly, for consecutive nonprimes \(b<c\), \(T(\rho(b)+1)-T(\rho(b))=\rho(b)+1<c\). [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

The mass bounds also imply \(5B<p<7B\). At \(5B\), bound \(2P(5B)/B^2\) above by \(25F_{53/40}(1/32)<1-F_{53/40}(1/31)\), below \(2C(B)/B^2\). At \(7B\), bound \(2P(7B)/B^2\) below by \(49/39>1+1/B\). The common increment gives \(Kp<J(B+160)\), so \(K\le16\). Iterating Dusart's prime-in-interval estimate yields \(1<\mu_P/p\le(1+1/(25(\log p)^2))^{16}\), since all successor logarithms are at least \(\log p\). [Dusart, Proposition 6.8](https://arxiv.org/pdf/1002.0442#page=8)

On a cell \([b_0,b_1]\), enclose \(v(B)\) from the polynomial values at the extreme logarithms to get \([c_0,c_1]\) for \(2C(B)/B^2=1+1/B-v(B)\). Then

\[
 \frac{J}{J+1}=\frac{\mu_T}{\mu_C}\in
\left[\frac{\sqrt{c_0}}{1+160/b_0},\sqrt{c_1+1/(4b_0^2)}+41/b_0\right].
\]

For \(p/B\), start with \([5,7]\) and use the interval for \(\log p=\log B+\log(p/B)\) at each of three iterations to enclose \(v(p)\), then intersect the existing ratio interval with the bounds from \((p/B)^2v(p)=2C(B)/B^2\). If the resulting ratio interval is \([r_0,r_1]\) and \(\ell\) is a lower bound for \(\log p\), compare the integers using

\[
 \frac JK=\frac{\mu_P}{\mu_C}\in
 \left[\frac{r_0}{1+160/b_0},r_1(1+1/(25\ell^2))^{16}\right].
\]

The verifier found no \((J,K)\) in any of the 2,817 cells before the upper parity check. The same implementation with a different partition gives 1,410 cells and the same exclusion. All logarithms use the series \(2\sum_{k\ge0} z^{2k+1}/(2k+1)\) with \(z=(x-1)/(x+1)\) after scaling to \([1,2]\). The omitted sum for 26 retained terms is bounded above by \(2z^{53}/(53(1-z^2))\). Logarithms, polynomial values and square roots are enclosed outward using rational arithmetic. The program also verifies the elementary numerical comparisons in the preceding bounds. Run with Python 3.9 or later.

~~~sh
python -B check_unit_increment.py --output unit_increment.json
python -B check_unit_increment.py --denominator 250 --output unit_increment_alt.json
~~~
