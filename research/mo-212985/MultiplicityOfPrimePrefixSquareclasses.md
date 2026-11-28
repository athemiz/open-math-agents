# Multiplicity of prime-prefix squareclasses

Let \(P(x)=\sum_{p\le x}p\), \(T(x)=x(x+1)/2\), and \(C(b)=T(b)-P(b)\) for integral \(b\ge 0\). Put
\[
 B(x)=\min\{b\ge0:C(b)\ge P(x)\},\qquad
 D_1(x)=8P(x)+1,\qquad D_2(x)=8(P(x)+P(B(x)))+1.
\]
For \(d\ge1\) squarefree, let \(N_i(X,d)\) count the primes \(p\in[X,2X]\) for which the positive squarefree part of \(D_i(p)\) is \(d\). For every \(\varepsilon>0\),
\[
 N_1(X,d)\ll_\varepsilon 1+X^{2/3+\varepsilon}d^{-1/6},
 \qquad
 N_2(X,d)\ll_\varepsilon 1+X^{7/9+\varepsilon}d^{-1/8}.
 \tag{1}
\]
The constants are uniform in \(d\). Each bound may also be combined with the elementary bound \(O(1+X\sqrt{\log X}/\sqrt d)\).

## Short-interval estimates and the numerical table

Write \(L=\log X\). We use geometric cells \((x,x+x/\tau]\), with \(\tau=X^{1-\theta}\) times a fixed power of \(L\) and with starts \(x\asymp X\). A cell is irregular if the magnitude of its Mangoldt discrepancy exceeds its width divided by \(L^{12}\). For the fixed exponents in the table below, the number of irregular cells on the main mesh, of width \(\asymp X^\theta\), is \(O_\varepsilon(X^{\mu-\theta+\varepsilon})\). A fixed logarithmic change in the cell width gives the same exponent. The row above \(17/30\) has no irregular cells for sufficiently large \(X\).

Here is the source and the calculation for this input. In the proof of Gafni–Tao, use the interval of length \(x/\tau\) from the beginning and truncate the explicit formula at height \(\asymp\tau L^{17}\), chosen away from the zero ordinates. This retains the exponent \(1-\theta\) of the truncation parameter and makes the truncation error smaller than \((X/\tau)L^{-13}\). Lemma 2.1 treats a fixed strip sufficiently close to 1, uniformly with an error smaller than \((X/\tau)L^{-13}\). Away from that strip, subdivide the real parts into fixed strips of sufficiently small width. The sup norm estimate in Lemma 2.2 eliminates strips whose base \(\sigma\) has \(A_0(\sigma)<1/(1-\theta)-10^{-5}\), where \(A_0\) is an upper bound for the zero-density exponent \(A(\sigma)\). Lemma 2.3 and Markov's inequality bound the measure of exceptional starting points by \(O_\varepsilon(X^{\mu+\varepsilon})\), where we may take
\[
 \mu=\max\left(
 1-\theta,\ 
 \sup_{\substack{1/2\le\sigma<1\\ A_0(\sigma)\ge 1/(1-\theta)-10^{-5}}}
 \bigl((1-\theta)(1-\sigma)A_0(\sigma)+2\sigma-1\bigr)
 \right).
 \tag{2}
\]
The term \(1-\theta\) uses the total count \(O(T\log T)\) of zeros for real parts at most \(1/2\). The logarithmic threshold in Markov's inequality costs a fixed power of \(L\). In particular the argument uses the estimates in the proof directly with a shrinking threshold. The same proof gives any fixed logarithmic precision without exceptions for \(\theta>17/30\): use \(A(\sigma)\le30/13\) from Guth–Maynard, so all strips away from the right edge have the sup norm saving. [Gafni–Tao, Table 1 and §2](https://arxiv.org/html/2505.24017v1), [Guth–Maynard, Corollary 1.3 and zero-density estimate](https://arxiv.org/abs/2405.20552)

Moving a cell start by at most a small constant times its width divided by \(L^{15}\) changes the discrepancy by less than half the threshold. Only the two ends of the interval move and \(\Lambda(n)\ll L\) in the relevant range. These neighborhoods of the different cell starts are disjoint. Applying the measure estimate at half the threshold and dividing by the neighborhood width gives the asserted number of irregular cells.

For reproducibility, the following majorants for \(A_0(\sigma)\) suffice in (2). The left endpoints are included in the cited bounds. Right endpoints can be included by continuity of the listed majorants from the left, since \(N(\sigma,T)\) is nonincreasing in \(\sigma\).

| Range of \(\sigma\) | \(A_0(\sigma)\) |
| --- | --- |
| \([1/2,7/10]\) | \(30/13\) |
| \([7/10,19/25]\) | \(15/(3+5\sigma)\) |
| \([19/25,127/167]\) | \(9/(8\sigma-2)\) |
| \([127/167,13/17]\) | \(15/(13\sigma-3)\) |
| \([13/17,17/22]\) | \(6/(5\sigma-1)\) |
| \([17/22,41/53]\) | \(2/(9\sigma-6)\) |
| \([41/53,7/9]\) | \(9/(7\sigma-1)\) |
| \([7/9,1867/2347]\) | \(9/(16\sigma-8)\) |
| \([1867/2347,7/8]\) | \(3/(2\sigma)\) |
| \([7/8,91/100]\) | \(3/(10\sigma-7)\) |
| \([91/100,1)\) | \(10/7\) |

The first row uses the uniform Guth–Maynard bound. The other rows follow from Table 1 of Gafni–Tao. To merge the ranges near \(7/8\), use \(24/(30\sigma-11)\le 3/(10\sigma-7)\) for \(7/8\le\sigma\le9/10\) where the former majorant occurs. From \(91/100\) on, the listed rational majorants are all at most \(10/7\) on their respective ranges. In the last infinite family in Table 1 its denominator is at least \(n-1\), so its majorant is at most \(3/(n-1)\) for \(n\ge6\).

On a row \(A_0(\sigma)=u/(b+c\sigma)\), the expression inside the supremum in (2) is convex in \(\sigma\) because \(c\ge0\) and \(b+c>0\). The eligibility condition truncates the row at \(\sigma\le(u/(1/(1-\theta)-10^{-5})-b)/c\) when \(c>0\). Thus only the two endpoints of the truncated row need evaluation. The resulting bounds, with outward rounding, are given below. The computation can also be reproduced with the exact-rational script [check_density.py](check_density.py).

| \(\theta\) | Maximum from (2), approximately | Admissible upper bound for \(\mu\) |
| --- | --- | --- |
| \(17/30+\rho\), fixed \(\rho>0\) | No irregular cells | — |
| \(27/50\) | \(0.7637733331\) | \(0.76378\) |
| \(1/2\) | \(0.7848877026\) | \(0.78489\) |
| \(9/20\) | \(0.8250035751\) | \(0.82501\) |
| \(2/5\) | \(0.8800003601\) | \(0.88001\) |
| \(1/3\) | \(0.9000006667\) | \(0.90001\) |

Increasing \(\theta\) preserves an admissible exponent \(\mu\) from a row. In (2) it decreases \(1-\theta\), shrinks the eligible set, and decreases the expression on that set. In the pointwise row the sup norm margin is preserved as well.

## The two ratios and the removal of irregular cells

Define
\[
 v_1(x)=\frac{\sqrt{D_1(x)}}2,\quad
 v_2(x)=\frac{\sqrt{D_2(x)}}2,\qquad
 a_1(x)=\frac{x}{v_1(x)},\quad a_2(x)=\frac{x}{B(x)}.
\]
For \(x\asymp X\), the prime number theorem by partial summation gives
\[
 \frac{2P(x)}{x^2}=\frac1{\log x}+\frac1{2(\log x)^2}
                               +O(L^{-3}).
 \tag{3}
\]
Consequently \(v_1(x)\asymp B(x)\asymp X/\sqrt L\). At a canonical cutoff \(B\) the excess \(C(B)-P(x)\) belongs to \([0,B)\), so \(v_2(x)=B(x)+O(1)\). The stated precision in (3) follows from a prime number theorem with error and two integrations by parts. [Bellotti, prime-counting estimate on p. 3](https://arxiv.org/pdf/2306.10680#page=3)

On each of the two meshes, a regular cell of start \(z\) and width \(w\) satisfies
\[
 \Delta P=\frac{zw}{\log z}(1+O(L^{-4})).
 \tag{4}
\]
The prime powers of exponent at least two cost \(O((1+w/\sqrt z)L^2)\) in the Mangoldt sum, by separation of powers of each exponent. The prime weights \(p/\log p\) vary by \(O(w/z)\) relatively. Both errors are absorbed in (4).

For \(a_1\) only the main mesh, of width \(Y=X^\theta\) up to a fixed multiplicative constant, is needed. For \(a_2\), cover the lower range \(B(x)\asymp X/\sqrt L\) by a mesh of widths \(\asymp Y/(\sqrt L L^{10})\), using the same \(\theta\) and a logarithmic change of scale. Mark any irregular main cell and any regular main cell whose image between its two \(B\)-endpoints meets an irregular lower cell. There are \(O_\varepsilon(X^{\mu-\theta+\varepsilon})\) such markings. Indeed, the image of each regular main cell has length \(\asymp Y/\sqrt L\), by (4) and the cutoff error. The latter statement uses the upper bound \(O(B)\) for each increment of \(C\) and the fact that at least half the integers in each sufficiently large interval, to within one term, are nonprime. As \(B(x)\) is nondecreasing, the interiors of these images are disjoint, and a short lower cell meets \(O(1)\) of them.

For either ratio \(a_i\), on a regular unmarked main cell \((x,x+w]\) one has
\[
 \frac{a_i(x+w)-a_i(x)}{a_i(x)}
  =\frac{w}{x}\left(\frac{1}{2\log x}+O(L^{-2})\right).
 \tag{5}
\]
For \(a_1\), (4) and \(v_1^2=2P+1/4\) show that the relative change of the denominator, divided by \(w/x\), is \(x^2/(v_1(x)^2\log x)+O(L^{-4})\), up to \(O(w/x)\). By (3) this is \(1-1/(2\log x)+O(L^{-2})\).

For \(a_2\), write \(B,B'\) for the two lower ends. Summing (4) on the good full lower cells and using trivial bounds on the two ends gives
\[
 \Delta C=B(B'-B)(1-1/\log B+O(L^{-4})).
\]
The two ends are negligible at this precision by the ratio \(L^{-10}\) of mesh widths to image lengths. Since \(\Delta C=\Delta P+O(B)\) and \(w\) has fixed positive power size, the corresponding factor for the relative change of the denominator is \(x^2/[B^2\log x(1-1/\log B)]+O(L^{-4})\). Applying (3) at \(B\) and the identity \(C(B)=P(x)+O(B)\) gives \(B^2(1-1/\log B)=2P(x)(1+O(L^{-2}))\). This proves (5).

For any \(x,x'\) in the band the change in \(P\) is \(O(X(1+|x'-x|))\). The changes of \(v_1,B\) are therefore \(O((1+|x'-x|)\sqrt L)\), using the even nonprimes for \(B\). In particular \(a_i\) oscillates by \(O(YL^{3/2}/X)\) within any main cell. Equation (5) gives a minimum increment \(s=cY/(XL^2)>0\) on each unmarked cell, for an absolute \(c>0\). All increments have magnitude at most \(Ms\), with \(M=L^{O(1)}\).

Process the cells in order. Remove each marked cell and charge \(2\lceil M\rceil+1\) units of debt. When debt is positive, remove each unmarked cell and use it to pay one unit. Between two conserved cell starts, each completed removed run with \(b\) marked cells has \((2\lceil M\rceil+1)b\) paying cells. Its total increment is at least half the number of cells in that run times \(s\). Hence the values of \(a_i\) at the conserved starts increase at least \(s/2\) per position in the original mesh. The number of removed cells is \(O_\varepsilon(X^{\mu-\theta+\varepsilon})\).

It follows that, for any fixed real slope \(r\) and any width \(H\ge1\), the conserved starting points satisfying
\[
 |a_i(x)-r|\le H L^{O(1)}/X
 \tag{6}
\]
are contained in a real interval of length \((Y+H)L^{O(1)}\). Enlarge (6) by the within-cell oscillation and compare the values at the first and last possible conserved starts to obtain this assertion. It concerns conserved points only. Removed cells are counted separately.

## Gaps between occurrences of a fixed class

Fix \(d\) and \(R=\sqrt d\ge1\). Order the occurrences of that class for one of the two discriminants. Consider consecutive occurrences \(p<p'\) with \(H\le p'-p<2H\), and write \(h=\pi(p')-\pi(p)\). Group \(h\) into dyadic ranges \(Q\le h<2Q\); we have \(1\le h\le2H+1\). The starts of these gaps, even after restricting to any of the groups, are spaced by at least \(H\).

All discriminants are \(1\bmod 8\). For two occurrences of a class their corresponding half-square-root difference is \(Rm\) for some positive integer \(m\), since their square roots after dividing by \(d\) are odd. Here both \(D_1(p)\) and \(D_2(p)\) are strictly increasing at prime arguments.

For the first discriminant, rationalize \(v_1(p')-v_1(p)=Rm\) and use \(\Delta P=hp+O(hH)\) and \(v_1(p')-v_1(p)=O(h\sqrt L)\). This gives \(m\ll h\sqrt L/R\) and
\[
 \left|\frac{Rm}{h}-a_1(p)\right|\ll H L^{3/2}/X .
 \tag{7}
\]
Consequently in the group \(h\asymp Q\) there are \(O(Q^2\sqrt L/R)\) possible slopes. This bound needs no additive \(O(Q)\), since \(m\ge1\) and the number of positive integers below a real bound \(b\ge0\) is at most \(b\).

For the second discriminant put \(j=\pi(B(p'))-\pi(B(p))\). The even nonprimes and the identity \(\Delta C=\Delta P+O(B(p))\) give \(B(p')-B(p)\ll h\sqrt L+1\), so \(0\le j\ll h\sqrt L\). Also
\[
 \Delta(P(B))=j B(p)+O(jh\sqrt L),\qquad
 v_2(p)+v_2(p')=2B(p)+O(h\sqrt L+1).
\]
Rationalizing the half-square-root difference again, now with both prime sums in the numerator, yields \(m\ll h\sqrt L/R\) and
\[
 \left|\frac{Rm-j}{h}-a_2(p)\right|\ll H L^{3/2}/X .
 \tag{8}
\]
The number of choices for this slope is \(O(Q^3 L/R)\), including \(j=0\).

Use (6) for each possible slope, then divide the length by \(H\) to count the spaced starts. Summing the dyadic groups \(Q\) gives the respective bounds
\[
 \frac{L^{O(1)}}R(YH+H^2),\qquad
 \frac{L^{O(1)}}R(YH^2+H^3)
 \tag{9}
\]
for conserved starts. If \(\theta\ge\eta=\log H/\log X\), then \(Y\ge H\) and the removed cells contribute \(O_\varepsilon(X^{\mu+\varepsilon}/H)\) starts. The estimate is absent in the pointwise row. For any \(\eta\), all starts together are \(O(X/H+1)\) by spacing. Also \(m\ge1\) in (7) or (8) gives \(R\ll H\sqrt L\). This gives the elementary bound stated after (1) by spacing, and will control the lowest dyadic groups in the following choices.

## Choosing the mesh scale

Let \(\beta=\log R/\log X\ge0\). A nonempty group has \(\beta\le\eta+O(\log L/\log X)\). If \(\eta-\beta/b\) is negative for \(b=3\) or \(4\), it is therefore negative by at most \(O(\log L/\log X)\), and then \(\beta=O(\log L/\log X)\) as well. In using the tables below one can replace this shifted parameter by zero, at a cost of a fixed power of \(L\).

For \(D_1\) write \(\eta'=\eta-\beta/3\). When \(\eta'\ge1/3\), use \(X/H+1\). Otherwise choose the base scale \(\theta_0\) from this table.

| Range of \(\eta'\) | Base \(\theta_0\) | Admissible \(\mu\) |
| --- | --- | --- |
| \([0,1/10]\) | \(17/30+\rho\) | No irregular cells |
| \([1/10,19/150]\) | \(27/50\) | \(0.76378\) |
| \([19/150,1/6]\) | \(1/2\) | \(0.78489\) |
| \([1/6,13/60]\) | \(9/20\) | \(0.82501\) |
| \([13/60,4/15]\) | \(2/5\) | \(0.88001\) |
| \([4/15,1/3]\) | \(1/3\) | \(0.90001\) |

Choose \(\theta=\max(\theta_0,\eta)\), rounded up by at most \(\rho\) to a fixed finite mesh. This ensures \(Y\ge H\), and the same bound for \(\mu\) survives by monotonicity in (2). The finite mesh keeps all implied constants independent of \(d\) and \(H\). The relevant range where a mesh is used has \(\eta\le2/3+o(1)\), since a nonempty class has \(R\ll X\). Thus the mesh can stay below 1 for \(\rho\) small. At shared endpoints either listed row works. Here \(\theta_0+\eta'\le2/3+\rho\) and \(\mu-\eta'\le2/3\) whenever the exceptional term is present. The exponents in (9) and in the exceptional term satisfy
\[
 \theta+\eta-\beta\le2/3-\beta/3+O(\rho),\quad
 2\eta-\beta=2\eta'-\beta/3,\quad
 \mu-\eta=(\mu-\eta')-\beta/3 .
\]
For the first inequality, either the base row is the larger choice, giving \(\theta_0+\eta'-2\beta/3+O(\rho)\), or the larger choice is \(\eta\), giving \(2\eta-\beta+O(\rho)\). This yields the first bound in (1), summing dyadic \(H\), choosing \(\rho\) sufficiently small in terms of \(\varepsilon\), and adding one for the last occurrence. The \(O(\log X)\) additive cost from the spacing bound in the large-gap groups is absorbed since \(R\ll X\) in every nonempty class.

For \(D_2\) write \(\eta'=\eta-\beta/4\). Use \(X/H+1\) when \(\eta'\ge2/9\). Otherwise the following three rows suffice.

| Range of \(\eta'\) | Base \(\theta_0\) | Admissible \(\mu\) |
| --- | --- | --- |
| \([0,19/180]\) | \(17/30+\rho\) | No irregular cells |
| \([19/180,1/8]\) | \(2/5\) | \(0.88001\) |
| \([1/8,2/9]\) | \(1/3\) | \(0.90001\) |

Choose \(\theta\) as before. The rows give \(\theta_0+2\eta'\le7/9+\rho\) and \(\mu-\eta'\le7/9\) when applicable. The regular exponents are \(\theta+2\eta-\beta\) and \(3\eta-\beta\). The former is at most the maximum of \(\theta_0+2\eta'-\beta/2\) and \(3\eta'-\beta/4\), up to \(O(\rho)\). The latter is \(3\eta'-\beta/4\le2/3-\beta/4\). The exceptional exponent is \((\mu-\eta')-\beta/4\). Summing dyadic \(H\) and absorbing the logarithmic costs as above gives \(O_\varepsilon(1+X^{7/9+\varepsilon-\beta/4})\), the second bound in (1).

## Consequences for almost all prime arguments

Summing (1) over \(d\le D\) gives
\[
 \sum_{d\le D}N_1(X,d)\ll_\varepsilon D+X^{2/3+\varepsilon}D^{5/6},
 \qquad
 \sum_{d\le D}N_2(X,d)\ll_\varepsilon D+X^{7/9+\varepsilon}D^{7/8}.
\]
For any fixed \(\epsilon>0\), take the loss \(\varepsilon\) in these bounds sufficiently smaller than \(\epsilon\). Almost all primes in the band then satisfy
\[
 \operatorname{sf}(D_1(p))>X^{2/5-\epsilon},\qquad
 \operatorname{sf}(D_2(p))>X^{16/63-\epsilon}
\]
simultaneously. In each case the exceptional fraction has a power saving whenever the threshold exponent is positive.

The number of distinct classes in the band is at least \(X^{2/5-o(1)}\) for \(D_1\) and \(X^{16/63-o(1)}\) for \(D_2\). To see this independently of their sizes, order the \(M\) distinct classes as \(d_1<\cdots<d_M\), so \(d_j\ge j\). The same sums with \(D=M\) bound the total multiplicity from above. A bound \(M\le X^{2/5-\epsilon}\) or \(M\le X^{16/63-\epsilon}\) would contradict the prime count \(\asymp X/\log X\) in the respective case. The estimates allow isolated square values.
