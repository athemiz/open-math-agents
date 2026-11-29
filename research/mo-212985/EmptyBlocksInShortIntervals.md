# Empty blocks inside prescribed short intervals

Write $C(b)$ for the sum of the positive nonprimes through $b$, including 1, and $T(t)=t(t+1)/2$. For every fixed $\epsilon>0$, every sufficiently large $X$, and

$$
 X^{17/30+\epsilon}\le H\le X,
$$

the interval $[X,X+H]$ contains at least $c\sqrt H$ **consecutive integer cutoffs** $b$ for which

$$
 \min_{t\in\mathbb Z_{\ge0}} |C(b)-T(t)|\ \ge\ c' H/\log X .
$$

The constants $c,c'>0$ may be chosen independently of $H$. For a fixed $H$ in the larger range $X^{2/15+\epsilon}\le H\le X$, the same conclusion holds in $[u,u+H]$ for all but $O_\epsilon(X\exp(-c_0(\log X)^{1/4}))$ integer starts $u\in[X,2X]$. Thresholds in these statements are asymptotic. Other cutoffs in each interval can still contain coincidences.

## The slope change needed to tune the block

Take the first even integer $x$ at or above the proposed start, put $L=\log x$, and take $h$ to be the largest even integer at most $H/2$. First suppose $H\le X^{0.99}$. The argument uses the count estimate

$$
 \pi(x+h)-\pi(x)=h/L+O_\epsilon\big(h\exp(-L^{1/4})\big).
$$

Corollary 1.3 of Guth and Maynard supplies it at every start in the first range, using $\epsilon/2$ to absorb rounding and the factor of two. Corollary 1.4 supplies it at almost all starts in the second range. There $h$ is fixed as $u$ varies. The first-even-integer map has multiplicity at most two. Endpoints off the dyadic band by one add at most a constant to the exceptional count. [Guth–Maynard, Corollaries 1.3 and 1.4](https://arxiv.org/html/2405.20552v2#S1)

Let $P(x)$ sum the primes through $x$ and set $v(x)=2P(x)/x^2$. Globally $v(x)=1/L+1/(2L^2)+O(L^{-3})$. On the short interval, weighting each new prime by $x+O(h)$ gives

$$
 P(x+h)-P(x)=xh/L+o(xh/L^2).
$$

Here $h/x\ll X^{-0.01}$. Expanding $(1+h/x)^{-2}$ and retaining the common value of $v(x)$ gives

$$
 v(x+h)-v(x)=\frac{2h}{x}\big(1/L-v(x)\big)+o\big(h/(xL^2)\big)
              \sim-h/(xL^2).
$$

The global remainder contributes only after multiplication by $h/x$ in this difference. In particular we never subtract two unrelated global estimates with errors larger than the signal. Write $\lambda(b)=b/\sqrt{2C(b)+1/4}$, the local rate of change of the inverse triangular index per nonprime added. Since $\lambda(b)=(1+1/b+1/(4b^2)-v(b))^{-1/2}$, we have $\lambda(x+h)-\lambda(x)\sim-h/(2xL^2)$. Also $\lambda-1\sim1/(2L)$ throughout. Thus for $\sigma=1/(\lambda-1)$,

$$
 \sigma(x+h)-\sigma(x)\sim2h/x.
$$

Uniformly at consecutive even indices in the whole interval, $|\lambda(b+2)-\lambda(b)|=O(1/x)$, because $C(b+2)-C(b)=O(x)$ and the denominator is comparable to $x$. [Global prime-sum estimate](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf)

## Choosing an integer denominator

If $X^{0.99}<H\le X$, partition $[x,x+h]$ into even-ended intervals of comparable lengths $\ell\asymp X^{0.98}$. The formula for the change in $\sigma$ applies uniformly at their left endpoints $z$, giving $(2+o(1))\ell/z$ on each part. Summation gives

$$
 (2-o(1))\,h/(x+h)\le\sigma(x+h)-\sigma(x)\le(2+o(1))\,h/x.
$$

This longer range uses the every-interval count estimate. In both length ranges set $a=\lceil8x/h\rceil$ and fix a sufficiently large absolute $K$. Consider

$$
 f(b)=(a+K\sqrt{a/b})\,\sigma(b).
$$

The second summand is $O_K(L/\sqrt H)=o(1)$ uniformly. Therefore $f(x+h)-f(x)>8$: even for the longer range the lower bound is $(2-o(1))ah/(x+h)-o(1)$ and $h\le x/2$. Choose an integer $q$ strictly between the endpoint values. It satisfies $q\sim2aL$. Among consecutive even cutoffs there is a pair bracketing this level, regardless of any oscillations. At one of those cutoffs $B$, the consecutive-even step bound for $\lambda$ gives

$$
 \lambda(B)=1+a/q+(K/q)\sqrt{a/B}+O(1/X).
$$

Indeed the sign of the difference reverses at the bracketing step, and the change of the target there is $O_K(\sqrt a/(qX^{3/2}))$. No coprimality of $q$ and $a$ is needed.

## Turning the near-rational slope into a run of misses

Let $B_r$ be the $r$-th nonprime after $B$, with $B_0=B$, and write $\rho_r=T^{-1}(C(B_r))$. The exact rank expansion proved in the companion note gives

$$
 |\rho_r-\rho_0-\lambda(B)r|
 \le \frac{r/2+r^2|1-\lambda(B)^2|/2+rQ_R}{\rho_0+1/2}
 \qquad(0\le r\le R),
$$

where $Q_R$ bounds the number of primes in $(B,B_R]$. Choose $s=\sqrt{B/a}\asymp\sqrt H$ and $R=\lfloor2s/K\rfloor$. We have $B_R-B\le2R$ and $\log R\gg\log X$ even in the almost-all range. Brun–Titchmarsh gives $Q_R\ll R/\log X$. Thus

$$
 q\rho_r=q\rho_0+(q+a)r+Kr/s+O(K^{-2})+o(1)
$$

uniformly for $0\le r\le R$. In detail, $q\asymp aL$, $|1-\lambda^2|\ll1/L$, and $\rho_0\asymp B$. The quadratic and omission errors together are $O(aR^2/B)=O(K^{-2})$, and the linear and rounded-slope errors are $O(qR/B)=O(L/\sqrt H)=o(1)$. The constant in $O(K^{-2})$ is absolute for fixed exponent floor $2/15$: for each fixed $K$, eventually $\log R\ge(\log X)/16$. [Exact expansion and Brun–Titchmarsh bound](pivot_sieve244_resonant_blocks.md)

Take $K$ so the total error is below $1/8$ for sufficiently large $X$. The phase $Kr/s$ traverses one unit by $r=\lceil s/K\rceil$ with step $o(1)$. Select a rank there or earlier at which the ideal fractional part is $1/2+o(1)$. Over the next $\lfloor s/(16K)\rfloor$ consecutive ranks its change is at most $1/16$. All those ranks satisfy $\|q\rho_r\|\ge1/4$, where $\|\cdot\|$ is distance to the nearest integer. Hence $|\rho_r-t|\ge1/(4q)$ for every integer $t$. Multiplication by the triangular mean gives $|C(B_r)-T(t)|\gg X/q\asymp H/L$ for $t\ge0$.

Every physical cutoff between the first and last selected nonprimes has one of these prefix sums. This interval contains $\gg s\asymp\sqrt H$ consecutive cutoffs. Its last cutoff is at most $x+h+2R$, which falls within the proposed interval since $h\le H/2$ and $R=O(\sqrt H)$. This proves both assertions.

## A finite check of the construction

For $X=10^{12}$ and $H=10^{11}$, take $K=100$. The integer denominator chosen by the endpoint test is $q=8446$ with $a=160$. The change of sign occurs between the even cutoffs 1,024,708,988,372 and 1,024,708,988,374. The central phase selects relative nonprime ranks 399 through 449. Direct enumeration of all 53 corresponding physical cutoffs gives a minimum absolute distance of **1,728,606,673** from a triangular number. Both Deléglise–Rivat and Lagarias–Miller–Odlyzko give the same prime sum at the anchor. The check verifies the phase inequality by squaring integers at every physical cutoff. [Reproduction](check_short_interval_resonance.py) · [Exact finite results](short_interval_resonance.json)
