# Reduced denominators below a power of the terminal prime

For each positive integer deficit level take its own nonprime endpoint \(B\) and prime endpoint \(p\), put \(e=P(p)-C(B)\) and reduce \(e/B\) to lowest terms. For \(X\le p<2X\), let \(N_Q(X)\) count the levels whose reduced denominator is at most \(Q\). There are absolute positive constants \(c,C\) such that for \(1\le Q\le X^{1/4}\),
\[
 N_Q(X)\ll X\exp(-c(\log X)^{1/4})+
 X^{2/3}Q^{4/3}(\log X)^C .
\tag{1}
\]
In particular for every fixed \(\alpha<1/4\), the fraction of levels with reduced denominator at most \(p^\alpha\) is \(O_\alpha(\exp[-c'(\log X)^{1/4}])\). The octave contains \((1+o(1))X/(2(\log X)^{3/2})\) levels, by inversion of the terminal-prime asymptotic. This result counts the original unshifted endpoints, including the exceptional denominator 1 required by any exact triple. [Definitions and terminal-prime asymptotic](../IntegerLevels.md) · [Exact norm obstruction](DenominatorGap.md)

## Local linear approximation

Put \(L=\log X\). For an arbitrary upper coordinate \(x\) in the octave let \(E(x)\) be the least nonprime endpoint with \(C(E(x))\ge P(x)\), and \(R(x)\) the interpolated nonprime rank at this same mass. At a level, \(B\asymp E(p)\asymp X/\sqrt L\) and \(-B<e<p\). Starting at rank \(j=B-\pi(B)\), replace all the next nonprime increments by \(B\). When \(e\le0\) the resulting linear interpolation is exact. When \(e>0\), the rank increment is at most \(e/B\ll\sqrt L\), and each new endpoint differs from \(B\) by at most twice its distance in ranks, since consecutive nonprimes in this range differ by at most two. The integrated height error is \(O(L)\). Dividing by \(B\) shows
\[
 |R(p)-(j+e/B)|\ll L/B .
\tag{2}
\]
Denote \(j+e/B\) by \(v/b\) in lowest terms. Its denominator is that of \(e/B\). Distinct sufficiently large levels have distinct terminal primes. For each \(1\le b\le Q\), list these prime endpoints with denominator exactly \(b\), in increasing order. Each endpoint occurs in only one list.

Write \(a(x)=x/E(x)\). If \(p,p'\) are consecutive members of one such list and \(H\le p'-p<2H\), put \(h=\pi(p')-\pi(p)\in[1,2H]\). The average of the new prime summands is \(p+O(H)\). The average of the nonprime summands between the two interpolated ranks, including their fractional end pieces, is \(E(p)+O(H L^{O(1)})\). Indeed their total mass is \(O(XH)\), their size is \(\gg X/\sqrt L\), and their endpoints are at most two units apart within the nonprime sequence. The two masses agree identically. Taking the ratio of averages, then using (2) at both endpoints, gives
\[
 \frac{v'-v}{bh}=a(p)+O(H L^{O(1)}/X).
\tag{3}
\]
This estimate uses the full prefix at each end, with no statistical assumption on either rank error.

## A mesh for the upper coordinate

We spell out the regularity input used to count starts satisfying (3). Tile the octave by integer cells of length \(U=\lfloor X^{1/5}\rfloor\) and the relevant range of \(E\) by cells of length \(\lfloor U/L^{12}\rfloor\). Extend the tilings past the endpoints when necessary. On either mesh call a cell of length \(u\) starting at \(t\) irregular if its prime count differs from \(u/\log t\) by more than \(u/L^{12}\). The combined length of the irregular cells on either mesh is \(O(X\exp[-cL^{1/4}])\). To see this, an irregular start forces every integer start within \(u/(10L^{13})\) to violate half the threshold, by the trivial bound on primes in the two end fragments. These neighborhoods of mesh starts are disjoint. Apply Guth–Maynard to each fixed length and the relevant dyadic bands; both lengths exceed the lower cutoff in their Corollary 1.4 by a power. The factor lost in converting exceptional starts to cells is logarithmic. [Guth and Maynard, Corollary 1.4](https://arxiv.org/html/2405.20552v2#S1)

Mark an upper cell if it is irregular or if its \(E\)-image meets an irregular lower cell. Each regular upper cell has an \(E\)-image of length \(\asymp U/\sqrt L\). Its prime mass increment is \(\asymp XU/L\), the endpoint rounding is \(O(E)\), and at least half the lower integers are nonprime up to an additive constant. The monotone image intervals have disjoint interiors. An irregular lower cell thus touches only \(O(1)\) regular upper images. Changing from lower to upper cell width costs only a logarithmic factor. The total marked upper length is still \(O(X\exp[-c_1L^{1/4}])\).

On each unmarked cell \([x,x+U]\), set \(E=E(x)\). The upper prime mass increment is \(xU/\log x\) with relative error \(O(L^{-10})\). The lower mass over the image is \(E\Delta E(1-1/\log E+O(L^{-9}))\) by summing the full regular lower cells, allowing two partial cells and endpoint rounding. With \(D(t)=2P(t)/t^2=1/\log t+1/(2\log^2t)+O(L^{-3})\) and \(x^2D(x)=E^2(1-D(E))+O(E)\), these two mass increments give
\[
 \frac{\Delta E}E=\frac Ux\left(1-\frac1{2\log x}+O(L^{-2})\right).
\]
Indeed \(x^2/[E^2\log x(1-1/\log E)]\) is the product of \((1-D(E))/(1-1/\log E)\) and \(1/(D(x)\log x)\), up to a negligible rounding error. Hence \(a\) gains at least \(s=c_2 U/(X\sqrt L)\) on each unmarked cell. Its oscillation on every cell is at most \(Ms\) for \(M=L^{O(1)}\), using the deterministic mass bound \(O(XU)\). The same signed gain calculation is given for the exact two-sequence problem. [Prefix expansions and signed mesh bounds](../../../TwoSequenceLogarithmicSaving.md)

Remove each marked cell and charge \(2\lceil M\rceil+1\) further unmarked cells in sequence, carrying charges across new marked cells. The removed union has length \(O(X\exp[-c_3 L^{1/4}])\). Between any two retained starts, every intervening charged run has been paid in full. With \(m\) marked cells and \(q\ge(2\lceil M\rceil+1)m\) charged good cells its net gain is at least \(s(q-Mm)\ge s(q+m)/2\). Therefore the gain between retained starts is at least \(s/2\) times their separation in cells. For a given rational slope in (3), all retained starts of such gaps lie in a coordinate interval of length \(O((H+U)L^{O(1)})\), by this gain estimate and the within-cell oscillation.

## Count by the exact common denominator

For fixed \(b,H\) there are \(O(bH^2L^{O(1)})\) possible slopes in (3). For each \(h\le2H\), the denominator before reduction is \(bh\), and \(a(p)=O(\sqrt L)\). We use (3) here only for \(H\le X^{1/3}\). Gap starts in the list for \(b\) in a given dyadic gap group are \(H\)-separated, since each comes with a disjoint gap of length at least \(H\). Thus the retained starts for fixed \(b,H\) number at most \(O(b(UH+H^2)L^{O(1)})\). The starts in the removed union cost at most its total number of integer points **once across all denominators and gap groups**, since each prime is in only one list with just one outgoing gap.

Ignore the final point of each list at a cost \(O(Q)\). The total length of gaps is at most \(X\) per list. For a cutoff \(H_0\), large gaps cost \(O(QX/H_0)\). Summing the small dyadic groups and \(b\le Q\) gives \(O(Q^2(UH_0+H_0^2)L^{O(1)})\) retained starts. Take \(H_0=(X/Q)^{1/3}\), which lies between \(X^{1/4}\) and \(X^{1/3}\). These estimates prove (1). In particular a small denominator is rare on these levels, while (1) leaves open whether another level has both exact residuals zero.
