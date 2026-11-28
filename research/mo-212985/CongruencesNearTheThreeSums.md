# Congruences close to a common value of the three sums

Write $T(n)=n(n+1)/2$, $P(n)=\sum_{q\le n,\ q\ {\rm prime}}q$, and $C(n)=T(n)-P(n)$, with 1 included among the positive nonprimes. For every prime $p$, put $Y=P(p)$. Let $A$ and $B$ be the least positive integers satisfying $T(A)\ge Y$ and $C(B)\ge Y$, respectively. Write $e_T=T(A)-Y$ and $e_C=C(B)-Y$.

## Both excesses can be even and close to zero

Along one sequence of intervals $[H,2H)$, each of the four pairs of parities occurs for at least $c\varepsilon^2 H/\log H$ primes with $0<e_T<\varepsilon A$ and $0<e_C<\varepsilon B$. Here $c>0$ is absolute. The estimate holds for $0<\varepsilon\le1/2$ when $\varepsilon^2\sqrt{\log H}\to\infty$, including $\varepsilon=(\log H)^{-\gamma}$ for fixed $0<\gamma<1/4$.

To see how the jumps at the lower primes enter, let $a$ vary continuously with target $T(a)$, let $b=T^{-1}(T(a)+P(B))$, and put $k=\pi(B)$. The function $g=b-a-k$ is continuous because $b$ and $k$ increase by one at the same jump. Between jumps its derivative is asymptotic to $-1/(2\log H)$. At successive levels $g=v+\delta$ with fixed $|\delta|\le\varepsilon/8$, the integer $v$ decreases by one. When a desired parity difference cannot occur for any class of $A$, the integer $k$ must lie in a single class $v+c_0$ modulo four. Two successive such failures would require $k$ to increase by at least three. Its mean increase per level tends to two, so a positive fraction of levels allow the desired difference. Inside the permitted regions the upper prime index alternates in parity and the fractional triangular endpoint follows an irrational rotation on the chosen intervals. This gives the stated count. The full argument proves the bounds uniformly in $\delta$ and controls the rounding when $\varepsilon$ shrinks. [Proof for the four parity classes](recorrencia_das_duas_paridades.txt).

For a small independent arithmetic check, in $2^{22}\le p<2^{23}$ there are 715 primes for which both excesses are positive, even and below one tenth of their respective indices. The other parity pairs give 650 (even, odd), 676 (odd, even), and 706 (odd, odd). These finite counts use all primes in that interval. [Exact integer verification script](check_joint_excess_parities.py).

## A fixed modulus on the difference

Fix an integer $m\ge2$, a residue $r\pmod m$, a parity $s$, and a real $0<\gamma<1/4$. There are arbitrarily large $H$ such that at least $H^{1-o(1)}$ distinct primes in $[H,2H]$ satisfy all four conditions

$$
0<e_T<A(\log H)^{-\gamma},\qquad
0<e_C<B(\log H)^{-\gamma},\qquad
e_C-e_T\equiv r\pmod m,\qquad e_T\equiv s\pmod2 .
$$

In particular, with $m$ even and $r=s=0$, both excesses are positive and even, and they agree modulo $m$. The same sequence of intervals works for every $r,s$ once $m$ is fixed. The proof produces these primes with $B-A\equiv1\pmod{2m}$.

### Intervals on which the lower prime sum is constant

Put $D=\operatorname{lcm}(4,m)$, $\omega=(\sqrt5-1)/2$, and take $H=\exp((Dn+D\omega/2)^2)$ for positive integers $n$. Write $L=\log H$, $X=H/\sqrt L$, and $\eta=L^{-\gamma}$.

Take $z=\lfloor L/\sqrt{\log L}\rfloor$ and $Q=\prod_{q\le z,\ q\ {\rm prime}}q$. There is a class $c\pmod Q$ such that, for each $u\equiv c\pmod Q$ in $[5X/4,3X/2]$, the next $\lceil24mL\rceil$ integers are composite. Indeed the covering length for one class per prime up to $z$ is $\gg z\log z\,\log_3 z/\log_2 z$, which exceeds $24mL+1$ for all sufficiently large $n$. Translate the covering by the Chinese remainder theorem. Each covered integer exceeds $z$. The prime number theorem gives $\log Q\sim z$, so these intervals are disjoint and their number is $\gg X/Q=H^{1-o(1)}$. Here $\log_k$ is the $k$-fold iterated logarithm. [Ford, Green, Konyagin, Maynard and Tao, Definition 1 and the covering bound before Section 2](https://arxiv.org/abs/1412.5029).

Fix such an interval. Put $U=P(u)$. For real $x$ inside it use the coordinate $a=T^{-1}(T(x)-U)$ and let $d=x-a$. Then

$$
d=\frac{2U}{x+a+1},\qquad \frac{d}{dx}(x-a)=-\frac{d}{a+1/2}
       =-\frac{1+o(1)}{2L}.
$$

The error is uniform because $x\asymp X$, $x-u=O_m(L)$, $\log x\sim L$, and $U\sim x^2/(2\log x)$. The middle half of the interval thus spans $(6m+o(1))$ units of $d$. It contains an integer $h\equiv1\pmod{2m}$ with room on both sides for $|d-h|<\eta/16$. The corresponding interval of $a$ has length $\asymp\eta L$, since $da/dx=1+O(1/L)$. All constants here are uniform over the chosen composite intervals.

### Sampling at consecutive upper primes

Let $a_j=T^{-1}(P(p_j))$ for the $j$-th prime. All $a_j$ in this $a$-interval correspond to $H<p_j<2H$, by $T^{-1}(P(v))\sim v/\sqrt{\log v}$ and monotonicity, since $a/X\in[5/4-o(1),3/2+o(1)]$. Uniformly in this range and at its immediate neighbors,

$$
a_{j+1}-a_j=\frac{2p_{j+1}}{a_{j+1}+a_j+1}=\sqrt L+O(L^{-1/2}).
$$

Indeed $P(v)=v^2/(2\log v)(1+O(1/\log v))$, and $p_{j+1}=p_j(1+O(L^{-2}))$. The latter follows by differencing the prime number theorem with classical remainder at $v$ and $v+v/(\log v)^2$. These estimates also show that the interval contains $\gg\eta\sqrt L$ consecutive $a_j$, including both index parities. [Axler, equations (1.2)–(1.4)](https://numdam.org/item/10.5802/jtnb.1081.pdf).

Choose an integer $t_0$ with $t_0\equiv U+r-1\pmod m$ and use its class modulo $D$. Restrict to indices $j\equiv T(t_0)+1-s\pmod2$. Then $P(p_j)\equiv j-1\pmod2$, because only 2 is an even prime. Every two steps $a_j/D\pmod1$ advances by $\omega+O_m(L^{-1/2})$. For $K=\lceil c_D/\eta\rceil$ successive indices of this parity, the positions differ from the first $K$ points of the rotation by $\omega$ by $O_m(K/\sqrt L)=o(\eta)$. All $K$ fit inside the interval because $\eta^2\sqrt L\to\infty$.

The largest gap among $K$ consecutive points of the ideal rotation is at most $6/K$. Choose the largest Fibonacci denominator $F\le K$, so $F>K/2$, and a convergent with denominator $F$ differs from $\omega$ by less than $1/F^2$. The first $F$ points are within $1/F$ of a translated grid with spacing $1/F$. Thus, choosing $c_D$ sufficiently large, some $a_j\pmod D$ lies in $(t_0-\eta/2,t_0-\eta/3)$. This conclusion holds for every initial phase.

At that index $A=\lceil a_j\rceil\equiv t_0\pmod D$. The corresponding $x$ obeys $|x-a_j-h|<\eta/16$, so $B=\lceil x\rceil=A+h$ because both integer neighbors of $x$ are in the composite interval and $C(B-1)<Y<C(B)$. The strict inequalities for the two excesses follow from $0<A-a_j<\eta$, $0<B-x<\eta$, and

$$
T(A)-T(a_j)=(A-a_j)(A+a_j+1)/2,
$$

with the same identity for $B,x$. More explicitly $A-a_j<\eta/2$ and $B-x<9\eta/16$, leaving room for the factors $1+1/(2A)$ and $1+1/(2B)$ after normalization. Finally

$$
e_C-e_T=hA+T(h)-U\equiv A+1-U\equiv r\pmod m .
$$

Since $4\mid D$, $T(A)\equiv T(t_0)\pmod2$ and $e_T\equiv s\pmod2$. Different composite intervals supply different $B$, hence different primes. This proves the count.

The scale $A(\log H)^{-\gamma}$ still grows without bound. The positive excesses produced here explain why combining a prescribed congruence of their difference with a small relative tolerance can leave arbitrarily late candidates. The original question requires simultaneous exact zero. [Original MathOverflow question](https://mathoverflow.net/q/212985).
