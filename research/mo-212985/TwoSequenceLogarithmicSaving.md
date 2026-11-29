# A logarithmic saving for the two-sequence coincidences

Write $P(x)=\sum_{p\le x}p$, $T(n)=n(n+1)/2$, and $C(x)=T(\lfloor x\rfloor)-P(x)$. For an overlap beginning with $P$, let $x$ be the last prime summand. For an overlap beginning with $C$, let $x$ be the last nonprime summand. In $X\le x<2X$, write $L=\log X$. The counts of the exact overlaps satisfy

$$
\begin{aligned}
\#(P\longrightarrow T),\ \#(P\longrightarrow C)&\ll X^{2/3}L^{-5/6},\\
\#(C\longrightarrow T)&\ll X^{2/3}L^{-2/3}.
\end{aligned} \tag{1}
$$

These estimates are unconditional. In terms of the value of the common sum, they give $O(S^{1/3}(\log S)^{-1/2})$ for the first two counts up to $S$ and $O(S^{1/3}(\log S)^{-2/3})$ for the third.

Consequently $\sum_s s^{-1/3}(\log s)^{-\gamma}$ over common values $s\ge2$ converges for $\gamma>1/2$ in the first two cases and for $\gamma>1/3$ in the third. This follows by summation on dyadic value bands.

## The mesh estimates

Let $S_1$ denote the source sequence, $P$ or $C$. When the target is $T$, put $E(x)=\sqrt{2S_1(x)+1/4}$. When the target is $C$, put $E(x)=\min\{b:C(b)\ge P(x)\}$. For either choice put $a(x)=x/E(x)$. Uniformly for $x\asymp X$,

$$
D(x):=\frac{2P(x)}{x^2}=\frac1{\log x}+\frac1{2\log^2x}+O(L^{-3}).
$$

In the case $P\to C$ the exact bound $0\le C(E)-P(x)<E$ gives $x^2D(x)=E^2(1-D(E))+O(E)$. Thus, writing $w=\log x$,

$$
\begin{array}{c|c|c}
\text{pair}& E(x)\text{ has order}&a(x)^2\\ \hline
P\to T & X/\sqrt L & w-1/2+O(L^{-1})\\
P\to C & X/\sqrt L & w-3/2+O((\log L)/L)\\
C\to T & X & 1+1/w+O(L^{-2})
\end{array} \tag{2}
$$

In each row the image of $a(x)$ on the entire band belongs to an interval of width $O(\lambda)$, where $\lambda=L^{-1/2}$ in the first two rows and $\lambda=L^{-2}$ in the third. [Axler, equation (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Use a geometric upper mesh of ratio $1+X^{\theta-1}$ and widths $\asymp Y=X^\theta$. A cell is irregular when its Mangoldt sum differs from its width by more than the width divided by $L^{12}$. For $P\to C$, use a second mesh on the lower range of $E$, of ratio $1+X^{\theta-1}/L^{10}$. Its widths are $\asymp Y/(\sqrt L L^{10})$. Mark each irregular upper cell. Also mark a regular upper cell in the row $P\to C$ if its image interval $[E(x_j),E(x_{j+1})]$ meets an irregular lower cell.

The bound for the number $R$ of marked cells is $O_\varepsilon(X^{\mu-\theta+\varepsilon})$. The following parameters suffice. The pointwise row has $R=0$.

| $\theta$ | Upper bound for $\mu$ |
| --- | --- |
| $17/30+10^{-5}$ | Pointwise |
| $0.54$ | $0.76378$ |
| $0.50$ | $0.78489$ |
| $0.45$ | $0.82501$ |
| $0.40$ | $0.88001$ |
| $0.32$ | $0.90401$ |

To obtain this version of the short-interval estimate, use the proof of Gafni–Tao with intervals $(x,x+x/\tau]$. Truncate the explicit formula at height $\asymp \tau L^{17}$ away from zero ordinates. The truncation error is $O((X/\tau)L^{-13})$. Lemma 2.1 handles a fixed strip sufficiently close to real part 1. Lemma 2.2 handles fixed thin strips where the zero-density majorant $A_0(\sigma)$ is below $1/(1-\theta)-10^{-5}$. Lemma 2.3 and Markov's inequality give the exceptional measure with the exponent

$$
\max\left(1-\theta,\ \sup_{\substack{1/2\le\sigma<1\\A_0(\sigma)\ge1/(1-\theta)-10^{-5}}}
  [(1-\theta)(1-\sigma)A_0(\sigma)+2\sigma-1]\right)+\varepsilon.
$$

The threshold $L^{-12}$ and replacing $X/\tau$ by $Y$ times any fixed power of $L$ introduce only logarithmic losses. Shifting a bad cell start by up to $cY/L^{15}$ preserves a violation at half the threshold, so division of exceptional measure by this width bounds the number of bad cells. The tabulated upper bounds follow on the piecewise rational majorants in Table 1 by testing endpoints after the eligibility cutoff, as in §21 and check_density.py. For the pointwise row the Guth–Maynard bound $A_0\le30/13$ removes every strip away from the right edge. [Gafni–Tao, Table 1 and Lemmata 2.1–2.3](https://arxiv.org/html/2505.24017v1), [Guth–Maynard, Corollary 1.3 and zero-density estimate](https://arxiv.org/abs/2405.20552)

For the lower-to-upper marking, the image of a regular upper cell in $P\to C$ has length $\asymp Y/\sqrt L$. Indeed $\Delta P\asymp XY/L$, and $\Delta C$ across the image equals this up to $O(X/\sqrt L)$ from the two cutoffs. At least one of every two consecutive integers is a nonprime in this range. Thus the lengths have the stated order. The image intervals of regular upper cells have disjoint interiors and are much wider than a lower cell, so each irregular lower cell adds $O(1)$ marked upper cells.

On an unmarked upper cell of width $u\asymp Y$, the prime count and weighted prime sum are respectively $u/\log x$ and $xu/\log x$, with relative error $O(L^{-10})$. This follows by removing prime powers from the Mangoldt sum and comparing the weights across a cell. For $C$, subtract the corresponding prime sum from the sum of all integers. In $P\to C$, sum these estimates over the full lower cells between $E(x)$ and $E(x+u)$, with a trivial error at the two partial cells. In the $T$ target, use the exact difference of the squares of the two centered indices. If $\Delta E=E(x+u)-E(x)$, these substitutions give

$$
\frac{\Delta E}{E(x)}=\frac ux\cdot
\begin{cases}
1-\dfrac1{2\log x}+O(L^{-2}), &\text{either row beginning with }P,\\[4pt]
1+\dfrac1{2\log^2x}+O(L^{-3}), &C\to T .
\end{cases} \tag{3}
$$

For example, the coefficient in $P\to C$ is

$$
\frac{x^2}{E(x)^2\log x\left(1-1/\log E(x)\right)}
 =\frac{1-D(E(x))}{1-1/\log E(x)}\frac1{D(x)\log x}+O(L^{-4}).
$$

For $C\to T$ it is $(1-1/\log x+O(L^{-4}))/(1-D(x)+O(1/X))$. The cutoff rounding error in $P\to C$ is $O(E)$ in the sums and hence relatively $O(\sqrt L/Y)$ on a cell. Thus $a$ increases on unmarked cells in the $P$ rows and decreases in the $C$ row. The magnitude of its gain there is bounded below by $s=cY\lambda/X$ for some fixed $c>0$. On every cell, even a marked one, the oscillation of $a$ is at most $Ms$ with $M=L^{O(1)}$. This last assertion follows from $|\Delta S_1|\ll X(Y+1)$ and the deterministic cutoff bounds, including the lower nonprime in every two consecutive integers.

Use the signed ratio $f=a$ in the $P$ rows and $f=-a$ in the $C$ row. Remove each marked cell and charge $2\lceil M\rceil+1$ further unmarked cells, removing them sequentially and adding new charges whenever another marked cell is encountered. Between two retained cell starts all removed runs are paid in full. Every such run has net gain at least $s/2$ times its length in cells. Indeed a run with $r$ marked cells and $q\ge(2\lceil M\rceil+1)r$ other cells gains at least $s(q-Mr)\ge s(q+r)/2$. Each step between retained cell starts contributes at least $s/2$ per mesh cell, and the total number of removed cells is $O(RL^{O(1)})$.

## Gaps below the critical range

List the exact overlaps in an octave in their upper coordinate $x$. Ignore the last one, and count starts of consecutive gaps $H\le x'-x<2H$ in dyadic groups. Their starts are $H$-separated. For a pair of such overlaps let $h\ge1$ and $m\ge1$ be the numbers of new summands in source and target, respectively. Then $m/h$ is the ratio of the upper and lower averages of the added summands. The endpoints differ from any respective added summand by $O(HL^{O(1)})$, by the deterministic bounds on $\Delta E$. Consequently $m/h=a(x)+O(HL^{O(1)}/X)$, with $h=O(H)$, $m=O(HL^{O(1)})$. The possible slopes number $O(H^2L^{O(1)})$.

For each slope, the signed-gain estimate between retained starts and the oscillation inside one cell bound the width of the possible retained starts by $(Y+H)L^{O(1)}$. Counting $H$-separated starts there and in the removed cells gives

$$
O\!\left((YH+H^2)L^{O(1)}+X^{\mu-\theta+\varepsilon}(1+Y/H)L^{O(1)}\right). \tag{4}
$$

For $\eta=\log H/\log X\le0.321$, take the six mesh parameters above on the respective ranges with endpoints $0,0.099,0.125,0.165,0.215,0.265,0.321$. The exponent before the arbitrarily small $\varepsilon$ and log factors is at most $0.665677$ in every range. This is checked from $\max(\theta+\eta,2\eta,\mu-\min(\theta,\eta))$, ignoring the last term in the pointwise row. Therefore (4), summed over the small gaps, is $O(X^{0.6662})$.

## The means of actual summands near the critical scale

Take $\theta=0.32$ for the remaining groups. For $H\ge X^{0.321}$, remove the starts of pairs whose upper interval touches any marked cell. A marked cell costs $O(1)$ such starts in a given group, because the possible starts are in an interval of length $2H+O(Y)$ and are $H$-separated. Remove also any start in a cell discarded by the sequential charging procedure. Both removals together cost $O(X^{0.585})$ per group, taking $\varepsilon$ sufficiently small. Every remaining pair in $P\to C$ traverses only regular lower cells, by the definition of the upper marks and monotonicity of the cutoff.

Consider the remaining pairs in $X^{0.321}\le H\le X^{0.34}$. Put $u=x'-x$. If the source is $P$, the count of upper primes in every partial interval $(x,x+\xi]$, $0\le\xi\le u$, is

$$
\frac{\xi}{\log x}+O\!\left(\xi L^{-8}+Y\right).
$$

For this, sum the cellwise count with the tolerance from the Mangoldt estimate and allow the two partial cells using a trivial count. Throughout the pair the change in $\log x$ is $O(H/X)$, which is absorbed by the tolerance. Subtracting this from $\xi+O(1)$ gives the corresponding formula for the upper nonprimes when the source is $C$. Since $H/Y\ge X^{0.001}$, partial summation gives the upper average $(x+x')/2+O(HL^{-6})$, and $h\asymp H/L$ for $P$ or $h\asymp H$ for $C$. Explicitly, for a counting function $A(\xi)=\rho\xi+O(\xi L^{-8}+Y)$, the mean offset is $u-\int_0^u A(\xi)\,d\xi/A(u)=u/2+O((uL^{-8}+Y)/\rho)$.

In $P\to C$ the exact increment identity gives $E(x')-E(x)\asymp H/\sqrt L$. The same partial summation on the regular lower cells gives the lower average $(E(x)+E(x'))/2+O(HL^{-6}/\sqrt L)$. For target $T$, the lower average is exactly $(E(x)+E(x'))/2$. Applying the increment calculation (3) to the whole interval of the pair gives $|a(x')-a(x)|\ll H\lambda/X$. The derivation of (3) only uses the two weighted increments and endpoint scales, which the partial-interval estimates supply with at least the same relative precision.

The ratio $(x+x')/(E(x)+E(x'))$ is an $E$-weighted average of $a(x)$ and $a(x')$. Taking the ratio of the averages of the actual summands therefore proves

$$
\left|\frac{m}{h}-a(x)\right|\ll \frac{H\lambda}{X}. \tag{5}
$$

For a prescribed slope, the signed gain between retained mesh starts and (5) localize the starts to width $O(H)$, since the within-cell oscillation $Ms=O(Y\lambda L^{O(1)}/X)$ is $o(H\lambda/X)$. There are $O(1)$ possible $H$-separated starts for that slope. Moreover (2) and (5) confine the slopes to an interval of width $O(\lambda)$ for the entire octave. With $h\le D$, there are $O(D^2\lambda+D)$ candidate fractions, by counting the possible integer numerators in an interval of length $O(h\lambda)$ separately for each denominator. Here $D=O(H/L)$ in the $P$ rows and $D=O(H)$ in the $C$ row. In particular there are

$$
O(H^2/L^{5/2})\quad\text{or}\quad O(H^2/L^2)
$$

retained starts, respectively. These bounds count actual overlaps in the critical groups and use no condition on their arithmetic factors.

## The final split

Use $X^{1/3}L^{5/6}$ as the gap cutoff in the $P$ rows and $X^{1/3}L^{2/3}$ in the $C$ row. The total length of all consecutive overlap gaps in the octave is at most $X$, so starts from a group at or above the respective cutoff contribute $O(X^{2/3}L^{-5/6})$ and $O(X^{2/3}L^{-2/3})$. For the smaller groups above $X^{0.321}$, sum the bounds on retained starts as geometric series in $H^2$. The exceptional costs, summed over $O(L)$ groups, and the small-gap count from (4) are smaller. This proves (1) after including the last overlap.

The slope localization requires a consecutive pair. For the isolated case, the norm $8(P(p)-P(B))+1=u^2-2z^2$ is a necessary condition at a three-way overlap. The adjoining construction shows that even imposing two norms, the exact prime jump, and the prime-sum expansions to all logarithmic orders leaves integral candidates for nearby sums. [An exact prime jump with two small norm representations](ExactPrimeJumpAndTwoSmallNorms.md)
