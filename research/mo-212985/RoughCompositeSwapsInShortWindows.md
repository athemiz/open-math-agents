# Exact prefix shifts by rough composites

Write $P(x)=\sum_{p\le x}p$, summed over primes, and let $P^-(n)$ be the least prime factor of $n>1$. Fix $17/30<\theta<1$, $M>0$, and $0<c<\theta/(1+e^{\theta/2})$. Put $H=x^\theta$. For all sufficiently large $x$ and every even integer $|\Delta|\le Mx$, there is a set of integers obtained from the primes by swaps inside $(x-H/2,x+H/2)$ with these properties:

- Every swap removes a prime and inserts a composite $n$ with $P^-(n)>n^c$.
- The count in each half of the window and the sum over the full window agree exactly with the corresponding prime data. At the central cutoff $x$, the prefix sum changes by exactly $\Delta$. At every cutoff outside the window, both count and sum agree with the prime data.
- There are $O(1+|\Delta|/H)$ swaps. At every intermediate cutoff, the count and sum change by at most $O(1+|\Delta|/H)$ and $O(x(1+|\Delta|/H))$, respectively.

One can use $c=6/25$ throughout the stated range of $\theta$. The inserted composites then each have at most four prime factors counted with multiplicity.

## Rough composites in each band

Every band $I$ of length $h\asymp H$ at distance $O(H)$ from $x$ contains $(1+o(1))h/\log x$ primes, uniformly in its location. If a band is above the upper cutoff in the short-interval theorem, subdivide it into intervals of comparable lengths $x^{0.98}$ and sum their estimates. [Guth–Maynard, Corollary 1.3](https://arxiv.org/html/2405.20552v1#S1)

To count composites, sieve all integers of $I$ by the primes below $z=x^{c'}$ for a fixed $c'>c$. Choose a fixed level $D=x^a$ with $a<\theta$. One residue class is removed per prime. For each squarefree $d$ supported below $z$ the count in that residue class is $h/d+O(1)$, uniformly. The dimension-one product hypothesis follows from Mertens' theorem. With $s=\log D/\log z=a/c'$ fixed in $(2,4)$, the lower linear sieve and Mertens' product give

$$
\#\{n\in I:P^-(n)\ge z\}
\ge h\prod_{p<z}(1-1/p)\bigl(f(s)+o(1)\bigr)-O(D)
=\left(\frac{2}{a}\log\left(\frac{a}{c'}-1\right)+o(1)\right)\frac{h}{\log x},
$$

where $f(s)=2e^\gamma\log(s-1)/s$ in that range. The $O(D)$ remainder follows from the lower weights supported on $d\le D$ and bounded by one. Choose $c'$ sufficiently close from below to $\theta/(1+e^{\theta/2})$, with $c'>c$, and choose $a$ sufficiently close from below to $\theta$. Then $2<s<4$ and the displayed coefficient exceeds one. For a fixed numerical choice use $c'=241/1000$ and $a=113/200$. The coefficient exceeds one because $2\log(324/241)>2(83/241)-(83/241)^2=33117/58081>113/200$. [Iwaniec, Rosser's sieve, Theorem 1, (1.8)–(1.10), §2.2 and (3.5)–(3.7)](https://doi.org/10.4064/aa-36-2-171-202)

Subtracting the genuine prime count leaves $\gg h/\log x$ composites with $P^-(n)\ge z>n^c$. This reservoir exceeds $x/H$ by a power of $x$ since $\theta>1/2$.

## Exact adjustment inside a half-window

Consider a subwindow $(a,a+h)$ with $a=x+O(H)$ and $h\asymp H$. Use the two bands at normalized positions $[1/16,2/16]$ and $[3/16,4/16]$. For a positive shift, pair primes from the first with distinct rough composites from the second. For a negative shift, reverse the roles of the bands. Each swap changes the sum in the requested direction by an absolute amount between $h/16$ and $3h/16$. Stop when the remainder $R$ has $|R|\le 3h/16$. This takes at most $16|\Delta|/h+1$ swaps, with the sign protected against overshooting. The remainder stays even.

For the last correction choose three distinct rough composites $c_1,c_2,c_3$ in the band $[a+9h/16,a+10h/16]$. The target $N=c_1+c_2+c_3-R$ is odd, and $N/3$ lies in $[a+8h/16,a+11h/16]$. The theorem on three almost equal primes gives a representation of $N$ with the three primes at distance $O(x^{\theta'})$ from $N/3$, for any fixed $11/20<\theta'<\theta$. They therefore lie inside the same subwindow and above the two previous bands. Distinctness follows from the quantitative convolution lower bound in the proof. In the notation of that proof the auxiliary length $N_0$ is $\asymp x^{\theta'}/W$, with $W=(\log x)^{O(1)}$. Proposition 3.1 gives convolution $\gg N_0^2$. The weights are $O(\log x)$, and the repeated-prime terms number $O(N_0)$, since the repeated value determines the third. Their weighted contribution is $o(N_0^2)$. Removing three distinct genuine primes of sum $N$ and inserting the three chosen composites changes the sum by $R$. [Matomäki–Maynard–Shao, Theorem 1.1 and proof of Theorem 2.1 via Proposition 3.1](https://arxiv.org/abs/1610.02017)

Apply the adjustment with $\Delta$ and $-\Delta$ in disjoint subwindows of lengths comparable to $H$ strictly inside the left and right halves of the original window. This also leaves $x$ itself untouched. The count and sum bounds follow by counting swaps. The dependence on $|\Delta|/H$ is optimal up to a constant. If $D(u)$ is the change in the count at a real cutoff $u$ in the left half, partial summation gives $\Delta=-\int_{x-H/2}^{x}D(u)\,du$ since the count differences vanish at both endpoints. In particular some cutoff has $|D(u)|\ge 2|\Delta|/H$ and each swap changes its count by at most one.

## Prescribing the number of prime factors

For any fixed integer $k\ge3$, the same shifts can instead use squarefree composites $n$ with exactly $k$ prime factors and $P^-(n)>n^{1/(2(k-1))}$. In particular, $k=3$ gives the exponent $1/4$ and keeps both the Möbius and Liouville values equal to $-1$ at every selected summand.

To see this, take $k-1$ disjoint fixed bands in $(1,1+\varepsilon_k)$ with $(1+\varepsilon_k)^{k-1}<4/3$. Choose one prime from each band rescaled by $x^{1/(2(k-1))}$. By the prime number theorem and unique factorization these give $\gg_k\sqrt x/\log^{k-1}x$ distinct products $w$ between $\sqrt x$ and $4\sqrt x/3$. For a band $(a,a+h]$ around $x$ put $j=\lfloor a/w\rfloor$ and $y=\lfloor h/(2\sqrt x)\rfloor$. Since $a=x+O(H)$, all $j$ lie in $[0.65\sqrt x,1.30\sqrt x]$ for large $x$. Each $j$ comes from $O(1)$ integers $w$, because the derivative of $a/w$ in this range is bounded away from zero. Corollary 1.4 of Guth–Maynard applies at this common length $y$ since $\theta-1/2>1/15$. If necessary for the upper cutoff, first subdivide the band into lengths comparable to $x^{0.99}$. Its exceptional set contains $O(\sqrt x\exp(-c_0(\log x)^{1/4}))$ integer cutoffs $j$. Equivalently the same bound follows from the exceptional measure on real cutoffs, since moving $j$ by less than one changes the number of primes counted at fixed length $y$ by at most two. [Guth–Maynard, Corollary 1.4](https://arxiv.org/html/2405.20552v1#S1)

Consequently all but $o(\sqrt x/\log^{k-1}x)$ of the products $w$ have $\gg h/(\sqrt x\log x)$ primes $q$ in $(j,j+y]$. For each such pair we have $a<wq\le a+wy\le a+2h/3$. The new prime $q\asymp\sqrt x$ is strictly larger than the other $k-1$ primes. It and the disjoint small-prime bands yield unique factorization for each product, and each small prime exceeds $n^{1/(2(k-1))}$ by a fixed factor for large $x$. Thus each band has $\gg h/\log^k x$ eligible composites. This still exceeds $x/H$ by a power of $x$, so the construction of the exact shifts applies with this choice of composites.

## Consequence for modified prime prefixes

At any sufficiently large genuine prime $p$, choose the first triangular index reaching $P(p)$ and advance it by at most three to an index $t$ with $T(t)\equiv P(p)\pmod2$. Choose the first nonprime cutoff $B$ for which $C(B)=T(B)-P(B)\ge T(t)$. If the parity of $C(B)$ disagrees with $T(t)$, advance to the next odd composite, at most six steps away since a sufficiently large odd multiple of three lies within that distance. Before this odd composite, any increments of $C$ are even. Thus $B>t$, $B\sim t\sim p/\sqrt{\log p}$, and the needed changes $C(B)-T(t)$ and $T(t)-P(p)$ are even and of size $O(B)$ and $O(p)$, respectively.

The windows around $B$ and $p$ are disjoint at large $p$. Apply the shift in each, which is independently balanced outside its own window. The resulting set $\mathcal S$ keeps the genuine prime at $p$ and the genuine nonprime at $B$. It satisfies

$$
P_{\mathcal S}(p)=T(t)=T(B)-P_{\mathcal S}(B),
$$

with the same genuine prime counts at both distinguished cutoffs. Choosing successive $p$ sufficiently far apart yields infinitely many such encounters in a single modified set. These equalities are for $P_{\mathcal S}$, with the composite insertions invisible to divisibility tests by primes up to the stated power of their scale.
