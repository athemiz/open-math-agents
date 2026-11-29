# Quartic curves at triangular nonprime prefixes

Let $P(x)=\sum_{\ell\le x,\ \ell\ \mathrm{prime}}\ell$, $T(x)=x(x+1)/2$, and $C(B)=T(B)-P(B)$ at integer cutoffs. At a nontrivial lower overlap $Y=C(B)=T(t)>1$, take $B$ to be nonprime and let $p$ be the first prime with $P(p)\ge Y$. Thus
$$
P(p-1)<Y\le P(p)<Y+p.
\tag{1}
$$
The first three entries in the nonprime list are $1,4,6$, and their prefix sums are $1,5,11$. Hence $B\ge8$. The differences $C(n)-P(n)$ at $8,\ldots,13$ are $2,11,21,10,22,9$. Any six consecutive integers above $n\ge8$ contain at most two primes, since primes above 3 occupy only the classes 1 and 5 modulo 6. Advancing from $n$ to $n+6$ increases $C-P$ by at least $4(n+1)-2(n+6)>0$. Thus $C(B)>P(B)$, and $t<B<p$.

Put
$$
a=4t(t+1),\qquad d=4B(B+1),\qquad f=4p(p+1).
$$
The quartic $W^2=X(X+a)(X+d)(X+f)$ gives an elliptic curve $E$ over $\mathbb Q$. Curves associated with distinct lower overlaps are nonisogenous over $\overline{\mathbb Q}$ if both cutoffs satisfy $B\ge152{,}603{,}617$. Also, a curve with cutoff $B>400{,}000{,}000$ is nonisogenous to the curve of any other nontrivial lower overlap, at any cutoff. [Companion result for exact three-way overlaps](IsogenySupportAtTwoHits.md)

## Growth before the last upper prime

Set $b_0=152{,}603{,}617$ and $G(x)=x^2/(2\log x)$. For $x\ge b_0$ we have
$$
G(x)<P(x)<G(x)\left(1+\frac1{\log x}\right).
\tag{2}
$$
The lower bound follows from Axler's Corollary 3.3. For the upper bound, $x\ge b_0$ is in the domain of Theorem 1.1 and $\log x>18$. After division by $G(x)$, the coefficient of $1/\log x$ beyond the leading 1 is at most $1/2+1/36+53/(40\cdot18^2)<1$. The logarithm bound follows from $e<11/4$ and $(11/4)^{18}<b_0$. [Axler, Theorem 1.1 and Corollary 3.3](https://numdam.org/item/10.5802/jtnb.1081.pdf)

Suppose $B\ge b_0$, and put $L=\log B$, $w=\log p$, and $U=P(B)$. The inequality $\log B=2\log\sqrt B\le2(\sqrt B-1)$ gives $100L\le B$. From (2),
$$
U<\frac{19}{648} B^2,
\qquad C(B)>\frac{305}{648}B^2+\frac B2,
\qquad P(4B)<\frac{304}{648}B^2.
$$
Monotonicity and $P(p)\ge C(B)$ give $p>4B$. Also $C(B)>T(9B/10)$, so $t>9B/10$. The exact identity $2U=(B-t)(B+t+1)$ then gives
$$
B-t<\frac{3B}{5L}.
\tag{3}
$$
Indeed $2U<(19/18)B^2/L$ and $B+t+1>19B/10$.

If $q$ is the prime immediately preceding $p$, Bertrand's postulate and (1) give $p<2q\le2P(q)<2Y$. The lower bound $U>B^2/(2L)>B/2$ yields $2Y<B^2$. Consequently $p<B^2$ and $L<w<2L$. The two outer bounds in (1) and (2) now give
$$
p^2<2wP(p)<w(B^2+2p)<3wB^2<6LB^2,
$$
so $p<3B\sqrt L$. In particular, with $Q=B^2/L$,
$$
\frac{p^2}{2w^2}<\frac{B^2+2p}{2w}<\frac{51}{100}Q.
\tag{4}
$$
For the last bound use $6\sqrt L<2L\le B/50$.

Take $s=t/p>0$. The elementary inequality $\log(1+s)\le s$ gives
$$
G(p+t)-G(p)
\ge \frac{p^2}{2w}s\,\frac{2+s-1/w}{1+s/w}
>\frac9{10}\frac{pt}{w}>\frac{81}{50}Q.
$$
The middle comparison follows by subtracting $(9/5)(1+s/w)$ from the numerator. The remainder is $(1/5-1/w)+(1-9/(5w))s>0$. The last comparison uses $p>4B$, $t>9B/10$, and $w<2L$. Applying (2) at the two endpoints and using (4) yields
$$
P(p+t)-P(p)>\frac{111}{100}Q>2\bigl(P(B)+B+1\bigr).
\tag{5}
$$
Here $P(B)+B+1<(19/36+1/50)Q<(11/20)Q$, since $B+1\le2B\le Q/50$. As $P(p)\ge Y$, (5) implies
$$
P(p+t)>T(B+1).
\tag{6}
$$
This estimate at $p+t$ lets us use the strict lower end of the prime-sum bracket at a later cutoff.

## Distinct lower overlaps have distinct upper cutoffs

Take a second lower overlap with $B'>B\ge b_0$, triangular index $t'$, and value $Y'=C(B')=T(t')$. Let $k$ be the number of nonprime integers in $(B,B']$. If the two upper cutoffs were the same $p$, (1) would give $Y'-Y<p$. Each of the $k$ added nonprimes exceeds $B$, so $kB<Y'-Y<p<3B\sqrt L$.

The $i$-th new nonprime is at least $B+i>t+i$, hence $Y'-Y>T(t+k)-T(t)$ and $t'\ge t+k+1$. Group the new integers in consecutive pairs, each containing an even nonprime. If the length is odd, the unpaired final integer is the nonprime endpoint. Hence $B'\le B+2k$. Bounding the sum of the $k$ distinct new integers by the largest possible sum ending at $B'$ gives
$$
(k+1)t+T(k+1)\le Y'-Y\le kB'-T(k-1)\le k(B+2k)-T(k-1).
$$
This forces $k(B-t+k-1)\ge t+1$. Yet (3) and $k<3\sqrt L$ give
$$
k(B-t+k-1)<\frac95\frac B{\sqrt L}+9L<\frac{54}{100}B<t+1,
$$
since $\sqrt L>4$, $100L\le B$, and $t>9B/10$. This proves injectivity. The upper cutoff is nondecreasing with $Y$, so it is strictly increasing among these lower overlaps.

## Separation by the denominator of the $j$-invariant

The substitution $x=adf/X+ad$, $y=adfW/X^2$ gives the model $E:y^2=x(x+A)(x+D)$, where $A=a(f-d)$ and $D=d(f-a)$. Its invariants satisfy
$$
\Delta=16[a d f(f-a)(f-d)(d-a)]^2,
\qquad c_4=16(A^2-AD+D^2).
$$
The differences factor as
$$
f-a=4(p-t)(p+t+1),\qquad
f-d=4(p-B)(p+B+1),\qquad
d-a=4(B-t)(B+t+1).
$$
At $p>4B$, the numbers $a,d,d-a,f-a,f-d$ are $p$-units and $v_p(f)=1$. Since $A\equiv D\equiv-ad\pmod p$, also $v_p(c_4)=0$. Thus $v_p(j(E))=-2$.

Isogenous elliptic curves over $\overline{\mathbb Q}$ have the same primes of nonintegrality of $j$. To see this, factor an isogeny into prime-degree isogenies and extend the given prime valuation to the algebraic closure. For each step the second $j$-invariant satisfies the modular polynomial, monic in its second variable with integer coefficients after treating the first variable as a parameter in $\mathbb Z[X]$. Integrality at the valuation passes to the second invariant, and a dual isogeny gives the reverse implication. A prime of nonintegrality of $j=c_4^3/\Delta$ must divide the discriminant of the displayed integral model. [Sutherland, Definition 19.15 and Theorem 19.17](https://math.mit.edu/classes/18.783/2023/LectureNotes19.pdf) · [Sutherland, Theorem 20.3](https://math.mit.edu/classes/18.783/2023/LectureNotes20.pdf)

For two lower overlaps with $B'>B\ge b_0$, injectivity gives $p'>p$. Isogeny would force $p'\mid\Delta$ and $p\mid\Delta'$. In the displayed factors for $\Delta$, only $p+t+1$ and $p+B+1$ can have a prime divisor greater than $p$. The factor $p+1$ is even and composite. Both possible factors are less than $2p$, so $p'$ must equal one of them. In particular,
$$
h:=p'-p\in\{t+1,B+1\},\qquad p'<5p/4+1.
$$
Since $B'<p'/4$, we have
$$
2B'+1<5p/8+3/2<p,\qquad p'+B'+1<25p/16+9/4<2p.
$$
In the factors for $\Delta'$, those coming from $a',d',d'-a'$ are therefore all below $p$, apart from the harmless constant 4. The factors $p',p'+1,p'+t'+1,p'+B'+1$ lie strictly between $p$ and $2p$. Divisibility by $p$ requires $p'-t'=p$ or $p'-B'=p$, giving $h\in\{t',B'\}$. On the other hand, $p'-1\ge p+t$. Combining (1) for the second overlap with (6) for the first gives
$$
T(t')=Y'>P(p'-1)\ge P(p+t)>T(B+1).
$$
Hence $B'>t'>B+1\ge h$, a contradiction.

## One cutoff above 400 million and a small cutoff

It remains to compare a cutoff $B>400{,}000{,}000$ with a nontrivial lower overlap whose cutoff $B_0$ is below $b_0$. Its value is at most $T(200{,}000{,}000)<10^{18}/42$. By (2), $P(10^9)>10^{18}/42$, since $e>27/10$ and $(27/10)^{21}>10^9$. Thus the small upper cutoff $p_0$ is at most $10^9$, and every prime dividing its factored discriminant is at most $p_0+B_0+1<1{,}200{,}000{,}001$. The large upper cutoff satisfies $p>4B>1{,}600{,}000{,}000$ and is a prime of nonintegrality of its own $j$-invariant. This separates the two isogeny classes without a finite inventory of lower overlaps.

The result excludes using an isogeny to transfer a potential new three-way overlap to the known overlap at 28 or to any other lower overlap. A new three-way overlap could still have its own isogeny class.

## The remaining small cutoffs

The archived enumeration lists all lower overlaps through the nonprime cutoff $36{,}200{,}000{,}000{,}000$. It contains 16 nonsingular cases through $400{,}000{,}000$ and 20 nonsingular cases overall. For each of the 20, the verifier evaluates the rational number $c_4^3/\Delta$ in lowest terms and checks that the upper prime divides its denominator. In each of the 190 pairs, at least one of the two upper primes fails to divide the other denominator. This includes all pairs among the 16 small curves. Combining that finite enumeration with the large-cutoff argument above gives pairwise nonisogeny for **every** nontrivial triangular nonprime prefix. The finite enumeration and these denominator comparisons are computational. [Archived interval and methods](ContinuousCoverage36200.md) · [Input rows](cobertura_36t.json) · [Exact rational check](check_lower_quartic_denominators.py)

Run `python check_lower_quartic_denominators.py` beside `cobertura_36t.json`. The excluded row has $t=B=1$, giving a repeated root of the quartic.
