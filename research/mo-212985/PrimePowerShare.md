# The largest prime power in the primitive product

Let $T(x)=x(x+1)/2$, let $P(x)$ be the sum of the primes up to $x$, and put $C(x)=T(x)-P(x)$. In a positive coincidence $Y=T(t)=P(p)=C(b)$, take $p$ to be the last prime and $b$ the last nonprime. Set

$$
(h_0,J_0,D_0,E_0)=(b-t,b+t+1,p-t,p+t+1),qquad
g=\gcd(h_0,J_0,D_0,E_0),qquad Q=\frac{P(b)C(p)}{g^4}.
$$

**Theorem.** The number $Q$ is a positive integer. For every prime $\ell$ the part of $Q$ free of $\ell$ satisfies

$$
Q_{\ell'}:=\frac{Q}{\ell^{v_\ell(Q)}}\ \ge\ \frac{Q^{5/12}}{512}.
$$

Equivalently, $\ell^{v_\ell(Q)}\le512Q^{7/12}$. Along any sequence of coincidences with $b\to\infty$, the normalized product $Q$ tends to infinity. Both conclusions hold for arbitrary $g$.

Lean 4.33.1 checks the final algebraic implication from the product estimate, the baseline cofactor estimate, and the four cases proved below, in the integer-exponent form $Q^5\le(512Q_{\ell'})^{12}$. The analytic bounds for prime sums and the divisibility argument are given in this note. [Lean lemma](CotaDaPotenciaNoProduto.lean)

## Endpoint estimates

The certified search through $b_0=33\cdot10^{12}$ leaves only $(t,b,p)=(7,9,11)$. Here $g=1$, $Q=646$, and the smallest $Q_{\ell'}$ is $34$, so the asserted inequality holds. The rest of the argument considers $b>b_0$. [Continuous coverage](ContinuousCoverage.md), [certificate for the final segment through $b_0$](cobertura_33t.json).

Write $z_x=T(x)/P(x)$, $w=\log x$, and $u=1/w$. For $w\ge29$, Axler's prime-sum bounds put $2P(x)/x^2$ between

$$
F_{3/10}(u)\quad\text{and}\quad F_{53/40}(u),
\qquad F_c(u)=u+u^2/2+u^3/2+cu^4.
$$

Since $z_x=(1+1/x)/(2P(x)/x^2)$, these bounds give $w-0.52<z_x<w-0.50$. In fact, $(w-0.52)F_{53/40}(u)<1$ because its coefficient corrections are $-u/50+6u^2/25+213u^3/200-689u^4/1000$ and $u\le1/29$. Also $(w-0.50)F_{3/10}(u)>1+u^2/4>1+1/x$, using $e^w>w^3/6$. [Axler, Theorems 1.1 and 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf).

Set $U=P(b)$, $V=C(p)$, $s=Y/U$, and $\delta=V/Y-s$. We have $s=z_b-1>\log b-1.52>29$. The last inequality follows from $b_0>e^{31}$, as $e<68/25$ and $68^{31}<b_0\,25^{31}$. Since $Y>U$ and $Y<T(b)$, we have $p>b>t$. The relations

$$
\delta=z_p-z_b,\qquad
\left|\delta-\log(p/b)\right|<0.02,qquad
\frac{p(p+1)}{b(b+1)}=s\left(1+\frac{\delta}{1+s}\right)
$$

give $(p/b)^2>s-0.02>28$. Therefore $p>5b$ and $\delta>0$. Taking logarithms and applying $\log(1+x)\le x$ gives

$$
\left(1-\frac1{2(1+s)}\right)\delta<\tfrac12\log s+0.021.
$$

The coefficient on the left exceeds $59/60$, and $(0.52\cdot59/60-1/2)\log s>0.021$. Consequently $\delta<0.52\log s$, and the identity for the endpoints gives $p/b<2\sqrt{s}$.

## Normalized geometry

The pairs $(h_0,J_0)$ and $(D_0,E_0)$ each have opposite parities, so $g$ is odd. Divide the four factors by $g$ and call the results $h,J,D,E$. The identities $h_0J_0=2U$ and $D_0E_0=2V$ give $Q=hJDE/4\in\mathbb{Z}_{>0}$. We have

$$
1\le h<J<D<E,\qquad G:=J-h=E-D,\qquad h+E=J+D,
\qquad\gcd(h,J,D,E)=1.
$$

Indeed $D_0>4b$ and $J_0\le2b$. A prime dividing three of the normalized factors would divide the fourth by the additive identity. Each prime thus occurs in at most two factors.

Put $R=J/h$ and $A=G^2-g^{-2}$. From $8Y+1=g^2G^2$ and the formulas for $U,V$ we get

$$
s=\frac{A}{4hJ}<\frac R4,\qquad R>116,qquad
16hDE=\frac{A^2}{J}+4hA\delta.
$$

Here $J^2-2hJ\le A<J^2$. The last identity and $0<\delta<0.52\log s$ give

$$
16DE/J^2\ge R-4,qquad
\left|\frac{16hDE}{J^3}-1\right|\le \frac{3\log R}{R}.
\tag{1}
$$

For the error bound, $0\le J^3-A^2/J\le4hJ^2$ and $0<4hA\delta<2.08hJ^2\log R$. Solving the quadratic for $D$ and using $G<J$ now gives

$$
\frac DJ\ge\frac{\sqrt{R-4}}4-\frac12\ge\frac{\sqrt R}{8},
\qquad \frac EJ=\frac{E_0}{J_0}<\frac pb<2\sqrt{s}<\sqrt R.
$$

The bound $D/J\ge\sqrt R/8$ uses $\sqrt{R-4}\ge\sqrt R-1$ and $\sqrt R\ge6$.

We will use the resulting bounds

$$
\frac{h^4R^4}{256}\le Q\le h^4R^4.
\tag{2}
$$

In particular $Q\ge R^4/256>(\log b-1.52)^4$, proving the assertion about $b\to\infty$.

For a positive integer $a$ write $a_{\ell'}=a/\ell^{v_\ell(a)}$. Then $Q_{\ell'}=h_{\ell'}J_{\ell'}D_{\ell'}E_{\ell'}/4_{\ell'}$, where $4_{\ell'}$ is $1$ for $\ell=2$ and $4$ otherwise. If one upper factor is free of $\ell$, it contributes at least $D$ and a second free factor contributes at least $h$. If both upper factors are divisible by $\ell$, then $h,J$ are free of it. In that case $m=\ell^{\min(v_\ell(D),v_\ell(E))}\mid G$, so the upper factor with the smaller valuation contributes its free part at least $D/m>D/J$. In both cases

$$
Q_{\ell'}\ge hD/4\ge h^2 R^{3/2}/32.
\tag{3}
$$

When $R\le65536$, equations (2) and (3) already give $Q_{\ell'}\ge Q^{5/12}/256$, since $h\ge1$ and $R^{1/6}<8$.

## A rational gap near 1

Assume now $R>65536$. For either $L=D$ or $L=E$, and for either $B=J$ or $B=G$, define $Z_B=16hL^2/B^3$. We claim

$$
\tfrac12<Z_B<2,\qquad 0<|Z_B-1|<8/\sqrt R.
\tag{4}
$$

The functions $(16+3\log R)/\sqrt R$ and $3\log R/\sqrt R$ decrease for $R\ge65536$. At $65536$ they are less than $1$ and $1/4$, respectively, using $\log 2<0.7$. By (1), $16DE/J^2\le R+3\log R$. Solving the quadratic for $E$ gives $E/J\le \sqrt{R+3\log R+4}/4+1/2\le\sqrt R/4+1$. Also $L^2-DE$ is $LG$ or $-LG$. Therefore

$$
|Z_J-1|\le \frac4{\sqrt R}+\frac{16+3\log R}{R}<\frac5{\sqrt R},
\qquad
|Z_J-1|\ge\frac{2(1-1/R)}{\sqrt R}-\frac{3\log R}{R}>\frac1{\sqrt R}.
$$

For $B=G$, we have $Z_G=Z_J(1-1/R)^{-3}$. For $x=1/R$, we have $1-(1-x)^3\le3x$ and $(1-x)^3>3/4$, so $(1-1/R)^{-3}-1\le4/R$. As $Z_J<2$, the change is less than $8/R$. This proves (4), including the strict nonzero gap for both choices of $B$.

## Isolating the power of one prime

Whenever $J$ and an upper factor are both free of $\ell$, or both upper factors are free of $\ell$, we have $Q_{\ell'}\ge JD/4\ge h^2R^{5/2}/32\ge Q^{5/12}/32$. This also covers primes absent from all four factors. The remaining possibilities are as follows.

- One upper factor $F$ is free of $\ell$, and the other upper factor $L$ and the lower factor $J$ are divisible by $\ell$. Thus $h$ is free of $\ell$. Write $J=j\ell^a$ and $L=l\ell^c$ with $j,l$ their free parts. Taking $B=J$ gives $Z_B=(16hl^2/j^3)\ell^{2c-3a}$ and $Q_{\ell'}\ge hFjl/4\ge h^2R^{3/2}jl/32$.
- Both upper factors are divisible by $\ell$. In this case $h,J$ are free of $\ell$. Let $m=\ell^a$ be the smaller of their full $\ell$-powers, and let $L=l\ell^c$ be the upper factor with the greater valuation, taking either in case of equality. The other upper factor $L_0$ has $\ell$-free part $L_0/m$. Since $m\mid G$, put $G=jm$. Then $L_0/m=jL_0/G\ge jD/J$. Taking $B=G$ gives $Z_B=(16hl^2/j^3)\ell^{2c-3a}$ and $Q_{\ell'}\ge hJjl(D/J)/4\ge h^2R^{3/2}jl/32$.

We have reduced both possibilities to $Z_B=(16hl^2/j^3)\ell^n$ for an integer $n$, and

$$
Q_{\ell'}\ge\frac{h^2R^{3/2}jl}{32}.
\tag{5}
$$

If $n\ge0$, the nonzero distance of $Z_B$ from $1$ is at least $1/j^3$. By (4), $j>R^{1/6}/2$. Equation (5) gives $Q_{\ell'}>h^2R^{5/3}/64\ge Q^{5/12}/64$.

If $n<0$, the displayed denominator of $Z_B$ is $j^3\ell^{-n}$. By $Z_B>1/2$ it is less than $32hl^2$, so the nonzero distance from $1$ is greater than $1/(32hl^2)$. By (4), $l>R^{1/4}/(16\sqrt h)$. Equation (5) gives $Q_{\ell'}>h^{3/2}R^{7/4}/512$. For $h\le\sqrt R$ this is at least $Q^{5/12}/512$, by (2) and $h^{3/2}R^{7/4}\ge h^{5/3}R^{5/3}$. For $h>\sqrt R$ the bound (3) gives $Q_{\ell'}\ge h^{5/3}R^{5/3}/32\ge Q^{5/12}/32$. This completes the proof.
