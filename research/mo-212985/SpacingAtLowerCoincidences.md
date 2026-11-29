# How a lower coincidence sits in a prime jump

Let $P(n)$ be the sum of the primes through $n$, $T(t)=t(t+1)/2$, and $C(B)=T(B)-P(B)$. Suppose $Y=T(t)=C(B)$, with $B\ge400{,}000{,}000$. Let $p$ be the first prime for which $S=P(p)\ge Y$, so $S-p<Y\le S$. Put $U=P(B)$.

The two genuine quantities $S$ and $S+U$ are both triangular **if and only if $S=Y$**. This holds to arbitrarily large cutoffs. In particular, if the prime sum jumps past $Y$, at least one of the two actual endpoint discriminants $8S+1$ and $8(S+U)+1$ is a nonsquare. The assertion that every remaining lower coincidence has such a nonsquare is equivalent to the original conjecture. The equivalence leaves that assertion open. [Endpoint theorem](lower-pair-spacing/PrimeJumpAtLowerPair.lean) · [Reduction of the original integer sets](lower-pair-spacing/LowerPairReduction.lean)

## Distances between triangles of a fixed difference

Consider another pair of triangular numbers $Z=T(a)$ and $Z+U=T(c)$. Let $h=B-t$. The lower bounds on the distance from $Y$ are

$$
\begin{aligned}
Z<Y&\quad\Longrightarrow\quad 2(h+1)^2(Y-Z)\ \ge\ (2h+1)t(B+1),\\
Z>Y&\quad\Longrightarrow\quad h\ge2,\quad
 2(h-1)^2(Z-Y)\ \ge\ (2h-1)(t+1)B .
\end{aligned}
$$

For instance, in the downward case let $d=t-a$ and $k=B-c$. The equality of the two differences gives $d>k$ and $2(Y-Z)=d(2t+1-d)=k(2B+1-k)$. The integer gap $d-k\ge1$ gives the quantitative lower bound. Both bounds are attained by integer pairs. For the downward case use $t=(h+1)s$, $B=t+h$, $a=hs-1$, $c=hs+h$, with $h,s\ge1$. For the upward case take $t=(h-1)s-1$, $B=(h-1)(s+1)$, $a=hs$, $c=hs+h-1$, with $h\ge2$ and $s\ge1$. [Both proofs and the symmetric distance criterion](lower-pair-spacing/LowerPairSpacing.lean)

It suffices for uniqueness inside the jump that $(h+2)p\le t(B+1)$. To prove this at actual lower coincidences, write $L=\log B$. The Lean proof gives

$$
t\ge0.92B,\qquad hL\le1.5B,\qquad p<0.6 B L,\qquad 60L\le B .
$$

Consequently $(h+2)p\le0.6B(1.5B+2L)\le0.92 B^2\le t(B+1)$. This applies even when the two triangular numbers being tested are formed using the fixed $U$ from the original lower cutoff, without a canonical-cutoff assumption at the upper endpoint. [Scale estimates](lower-pair-spacing/PrimeJumpScales.lean)

## Explicit prime-sum estimates in Lean

Let $\theta(x)=\sum_{q\le x}\log q$, summed over primes. From Mathlib's $\theta(x)\le(\log4)x$ and the decrease of $(\log q)/q$ for $q\ge3$, the proof obtains $P(n)\log n\le1.39n^2$ for $n\ge4$. The term $q=2$ uses $(\log 4)/4=(\log2)/2$. At the opposite end, $\theta(n)\ge n\log2-\log(n+1)-2\sqrt n\log n\ge0.690n$ for $n\ge400{,}000{,}000$. Subtracting the upper bound for $\theta(\lfloor n/4\rfloor)$ and retaining only the primes above $n/4$ yields

$$
 P(n)\log n\ \ge\ 0.085n^2 .
$$

The lower identity $2P(B)=(B-t)(B+t+1)$ gives the first two scale estimates. The upper crossing gives $P(p)<T(B)+p$. Applying the lower mass bound and monotonicity of $(\log x)/x$ rules out $p\ge0.6B\log B$. The entire calculation uses inequalities verified by the Lean kernel. [Formal prime-mass bounds](lower-pair-spacing/LogPrimeMass.lean) · [Estimates at the true cutoffs](lower-pair-spacing/PrimeJumpAtLowerPair.lean)

## Distance to every larger genuine lower coincidence

Let $Z=T(t')=C(B')>Y$ be another genuine coincidence, allowing the prime sum $P(B')$ to differ from $U$. The discrete proof yields

$$
Z-Y\ \ge\ \left\lfloor \frac35 B\log B\right\rfloor .
$$

In particular the jump $(S-p,S]$ contains at most one common value of the triangular and nonprime sums with lower cutoff at least 400,000,000. If such a value lies strictly inside the jump, the upper endpoint cannot be another one. An earlier result obtained isolation by integrating an inverse-index function. This proof uses only finite sums and explicit inequalities and covers the stated cutoff in Lean. [Discrete separation theorem](lower-pair-spacing/GenuineJumpSpacing.lean) · [Earlier inverse-index result](IntegerLevelsAtPrimeEndpoints.md)

For the discrete argument, let $d$ count the new nonprimes and let $j=t'-t$. The $i$-th new nonprime lies between $B+i$ and $B+2i$, since every even integer beyond 2 is nonprime. Summing gives $dB+T(d)\le Z-Y\le dB+d(d+1)$. The first inequality forces $j>d$. Comparing the other bound with $T(t+d+1)-T(t)$ gives $2(t+1)\le 2d(B-t)+d(d-1)$. If $Z-Y$ were smaller than the proposed bound, then $d<0.6\log B$. The scale estimates and $9(\log B)^2\le B$ would force the right side to be at most $1.84B\le2t$, a contradiction. [Envelope and integer argument](lower-pair-spacing/GenuinePairSpacing.lean)

## Prime witnesses among the sieving primes

For each false target $Y$ choose a nonsquare endpoint discriminant $D$ from the first result. Since $Y\le S<Y+p$, $t\ge0.92B$ and $p<0.6B\log B$, both discriminants have size comparable to $B^2$. They are $1$ modulo 8. The Jacobi character modulo the entire odd integer $D$ is nonprincipal. Quadratic reciprocity and Pollack's Theorem 1.1 therefore give, for each $\epsilon>0$ and all sufficiently large $B$, more than $B^\delta$ primes $\ell\le B^{1/(2\sqrt e)+\epsilon}$ with $(D/\ell)=-1$, for some $\delta>0$ depending on $\epsilon$. The exponent $1/(2\sqrt e)$ is about 0.3033. Taking $\epsilon$ small places all these witnesses below $\sqrt B$. The result requires a false target. At an exact coincidence the two discriminants are both squares and have no nonresidue witnesses. The estimate for the small primes uses the cited analytic theorem separately from the Lean proof. [Pollack, *Bounds for the first several prime character nonresidues*](https://arxiv.org/abs/1508.05035)

At the sixth recorded crossing, the first discriminant reduces to 6 modulo 11 and the second to 3 modulo 7. Each is a nonresidue at its respective prime. Across the 20 archived lower coincidences starting at 28, each of the two discriminants separately was square only at 28. At the 19 skipped targets the first had a nonresidue witness at a prime at most 47 and the second at a prime at most 11. [Sixth crossing in Lean](lower-pair-spacing/SixthUpperTriangles.lean) · [All endpoint discriminants](lower-pair-spacing/upper_triangles.json)

## Reproduction

The build uses Lean 4.33.1, Mathlib and the earlier certified research objects. Run the following commands from the project root. [Previous certificates](SixthCrossingAndWindows.md) · [Endpoint controls and independent prime-sum inputs](TwoEarlierPrimeSums.md)

~~~powershell
& ./work/lower-pair-spacing/build.ps1
python -B work/lower-pair-spacing/check_upper_triangles.py
~~~
