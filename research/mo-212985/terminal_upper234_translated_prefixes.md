# Divisibility at the upper prime with two moving prefixes

Write $T(a)=a(a+1)/2$, let $P(x)$ be the sum of primes through $x$, and put $C(x)=T(x)-P(x)$ and $J(x)=x-\pi(x)$ at integer $x$. Among the primes $p$ for which $P(p)$ is triangular, the only one dividing $P(p)$ is $5$, with $P(5)=10=T(4)$. No triple overlap can have $p\mid P(p)$, since $C(4)=5<10<C(6)=11$ at consecutive nonprime cutoffs. For $p\ge7$,
\[
 P(p)\le ((p+1)/2)^2+1<T(p-1),
\]
by summing all odd numbers through $p$ and replacing 1 by 2. A nonzero triangular value divisible by $p$ cannot occur at a positive index below $p-1$. The values at $p=2,3$ are $2,5$, both strictly between successive triangular numbers. At a triple with $p>2B$, the further conclusions $p\nmid P(B)$ and $p\nmid C(p)$ follow from $2P(B)=(B-t)(B+t+1)$ and $C(p)\equiv-P(p)\pmod p$. These factorization observations are already used in the report.

Lean independently checks the complete classification of $5$ and rules out a divisible upper prime at a triple, using the positive nonprimes $1,4,p-1$ to bound the prime sum for $p\ge7$. [Lean proof](PrimoTerminalDivisorDaSoma.lean)

The existing translation result keeps $P(B)$ fixed and asks for a common multiple of $p$ by which two triangular values can move. The following extension moves the lower cutoff across actual prime and nonprime summands, and also moves the upper cutoff across genuine primes. [Fixed lower prime sum](RigidityOfTranslatedTriangularPairs.md) · [Exceptional smaller moduli](isolated_arithmetic_translation_primes.md)

## An exact strip about a genuine lower triangular prefix

Suppose $Y=C(B)=T(t)>0$ with $B$ nonprime and $h=B-t>0$. Let $p$ be the first prime with $P(p)\ge Y$, let $p^-$ be its predecessor when defined, and put $\rho=P(p)-Y$. For a positive nonprime cutoff $b$ put $j=J(b)-J(B)$ and $d=|b-B|$. For any prime $q$ put
\[
 E(b)=C(b)-T(t+j),\qquad D(q)=P(q)-P(p)-p(\pi(q)-\pi(p)).
\]
Assume $t+j\ge0$ and
\[
 d<h,\qquad D(q)+\rho<h,\qquad d(h+d)+D(q)+\rho<p. \tag{1}
\]
Then
\[
 p\mid C(b)-T(t+j)-P(q)+Y
 \quad\Longleftrightarrow\quad
 b=B,\qquad q\in\{p,p^-\},\qquad\rho=0. \tag{2}
\]

For $b>B$, let $n_1<\cdots<n_j$ be the nonprimes of $(B,b]$. The exact termwise differences are $n_i-(t+i)=h+\pi(n_i)-\pi(B)$, hence $h\le E(b)\le d(h+d)$. For $b<B$, list the $-j$ nonprimes of $(b,B]$ in decreasing order as $n_1,\ldots,n_{-j}$. The termwise differences are $n_i-(t-i+1)=h-[\pi(B)-\pi(n_i)]$, in $[h-d,h]$. Thus $-dh\le E(b)<0$. If $b=B$ then $E(b)=0$. The strict signs use that both cutoffs are nonprime, so crossing to a distinct such cutoff adds or removes at least one nonprime.

For $q>p$, $D(q)$ is the sum of $r-p$ over primes $p<r\le q$. For $q<p$, it is the sum of $p-r$ over primes $q<r\le p$. It is nonnegative in both directions and vanishes exactly at $p$ and $p^-$. The expression on the left of (2) is congruent to $E(b)-D(q)-\rho$ modulo $p$. Its absolute value is less than $p$ by (1). The termwise bounds show that it can vanish only as specified in (2). This proof uses the exact summands at both ends.

## Size of the strip at any sufficiently large potential hit

Put $L=\log p$. The prime number theorem and $0\le\rho<p$ give $B\sim t\sim p/\sqrt L$, and $h=(2P(B))/(B+t+1)\sim p/(2L^{3/2})$. Fix $0<\eta<1$ and assume $\rho\le(1-\eta)h$. Uniformly at all sufficiently large such lower prefixes, (1) holds throughout
\[
 |b-B|\le (1-\eta)p/h,\qquad
 |\pi(q)-\pi(p)|\le \left\lfloor\frac{\eta p^{19/40}}{16L^{3/2}}\right\rfloor. \tag{3}
\]
The first radius is asymptotic to $2(1-\eta)L^{3/2}$. For the second, Baker, Harman and Pintz give a lower bound of $0.09x^{21/40}/\log x$ primes in $(x,x+x^{21/40}]$ for all sufficiently large $x$. Apply it at $p$ and $p-2p^{21/40}$. Both intervals provide many more primes than required in (3), so $|q-p|\le2p^{21/40}$. The sum defining $D(q)$ has at most the number of terms in (3), each at most $2p^{21/40}$. Thus $D(q)\le\eta p/(8L^{3/2})<\eta h$ for large $p$. Also $d^2+D(q)+\rho=o(p)$ and $dh\le(1-\eta)p$. This proves (1). The cited bound is a lower count, which is stronger than the maximum-gap corollary alone. [Baker–Harman–Pintz, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)

The proof also accommodates offsets of the translated triangular index. Replace $t+j$ on the left of (2) by $t+j+s$, with integer $s$. Shrink the lower radius to $(1-\eta)t/h$ and impose $|s|\le (1-\eta)p/t$. The same conclusion then holds with the additional necessity $s=0$. In fact, for $s\ne0$ the absolute change in the triangular value is at least $t-O(L+\sqrt L)$ and at most $(1-\eta+o(1))p$. The other term $E(b)-D(q)-\rho$ has absolute value at most $(1-\eta+o(1))t$. It cannot cancel the change, and the difference of the two signed terms has absolute value less than $p$ since $t=o(p)$. The lower and triangular-index radii here are asymptotic to $2(1-\eta)L$ and $(1-\eta)\sqrt L$.

## Genuine checks and the threshold

The strict inequality $D(q)+\rho<h$ has genuine boundary illustrations. At $(B,t,p)=(9,7,11)$, take $b=10$ and $q=13$. We have $j=1$ and $E(b)=38-36=2$, while $D(q)=13-11=2=h$ and $\rho=0$. At $(B,t,p)=(34,29,59)$, take $b=35$ and $q=59$. We have $C(34)=435$, $P(59)=440$, $C(35)=470$ and $T(30)=465$. Thus $E(b)=5=\rho=h$ even though the genuine prefixes at the two original cutoffs do not coincide.

The script [`terminal_upper234_translated_prefixes.py`](terminal_upper234_translated_prefixes.py) regenerates the prime data for all eight lower triangular prefixes with $h>0$ and $B\le300000$. It checks six pairs satisfying (1). It also checks 9,212 pairs for the independently centered version, in which the numerator in (2) is $E(b)-P(q)+P(p)$ and the two bounds in (1) use $\rho=0$. For that version the center is compared to the actual prefix $P(p)$ at each of the eight anchors and the proof is identical.

The result restricts translated congruences around each true lower triangular prefix, including any possible isolated triple. It permits the center with $\rho=0$ and therefore does not exclude a new triple. The separate genuine divisibility $p\mid P(p)-P(B)$ is not covered by it. For that condition the norm congruence at a triple is $2(2t+1)^2-(2B+1)^2\equiv1\pmod p$, a conic which does not reduce to the two branches of a single triangular congruence. The known hit has $P(11)-P(9)=11$. Existing actual canonical-cutoff checks also have this divisibility at $p=97$ and $3257$ without a triple. [Existing genuine interval controls](MediaNoIntervaloPrimo.md) · [Cross-products in the terminal jump](ProdutosCruzadosDoSalto.md)
