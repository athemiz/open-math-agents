# The primitive cofactor of a common prefix sum

Let $T(x)=x(x+1)/2$, let $P(x)$ be the sum of the primes up to $x$, and put $C(x)=T(x)-P(x)$. Consider a positive coincidence

$$
Y=T(t)=P(p)=C(b),
$$

where $p$ is the last prime and $b$ the last nonprime in the corresponding prefixes. Set

$$
(h_0,J_0,D_0,E_0)=(b-t,\ b+t+1,\ p-t,\ p+t+1),
\qquad g=\gcd(h_0,J_0,D_0,E_0),
\qquad Q=\frac{P(b)C(p)}{g^4}.
$$

For each prime $\ell$, let $Q_{\ell'}=Q/\ell^{v_\ell(Q)}$. The number $Q$ is a positive integer. Every coincidence beyond $Y=28$ has $Q_{\ell'}>62$ for every prime $\ell$. At $Y=28$, $Q=646=2\cdot17\cdot19$. The minimum over all positive coincidences and all primes $\ell$ is $34$, attained only at $(Y,\ell)=(28,19)$.

An exact enumeration strengthens the lower bound for any other coincidence to $Q_{\ell'}>100{,}000$.

## Geometry of the normalized factors

The finite computational input is the accumulated coverage through $b=33\cdot10^{12}$, where the sole positive coincidence has $(t,b,p)=(7,9,11)$. It has $(h_0,J_0,D_0,E_0)=(2,17,4,19)$, so $g=1$. For primes $2,17,19$, the cofactors are $323,38,34$, respectively. For every other prime the cofactor is $646$. [Continuous coverage](ContinuousCoverage.md), [final segment through $33\cdot10^{12}$](cobertura_33t.json).

For $b>33\cdot10^{12}$, write $z_x=T(x)/P(x)$ and $w=\log x$. We use

$$
w-0.52< z_x < w-0.50 \qquad (w\ge29).
\tag{1}
$$

To verify the constants in (1), set $u=1/w$ and $F_c(u)=u+u^2/2+u^3/2+cu^4$. Axler's Theorems 1.1 and 1.2 give $F_{3/10}(u)<2P(x)/x^2<F_{53/40}(u)$ in this range. The product $(w-0.52)F_{53/40}(u)$ is less than $1$, since

$$
(w-0.52)F_{53/40}(u)
=1-\frac{u}{50}+\frac{6u^2}{25}+\frac{213u^3}{200}-\frac{689u^4}{1000}
\quad\text{and}\quad
\frac{6}{25\cdot29}+\frac{213}{200\cdot29^2}<\frac1{50}.
$$

Also $(w-0.50)F_{3/10}(u)>1+u^2/4>1+1/x$. The first inequality follows by expansion as $u<1/3$. The second follows from $e^w>w^3/6>4w^2$. These two product inequalities give (1) via $z_x=(1+1/x)/(2P(x)/x^2)$. [Axler, *On the sum of the first $n$ prime numbers*](https://numdam.org/item/10.5802/jtnb.1081.pdf).

Set $U=P(b)$, $V=C(p)$, $s=Y/U$, $r=V/Y$, and $\delta=r-s$. We have $s=z_b-1>\log b-1.52>29$. For the last comparison, $e<68/25$ by the exponential series and $68^{31}<(33\cdot10^{12})25^{31}$, so $\log b>31$. As $C(b)>P(b)$, monotonicity of $P$ gives $p>b$. Also $t<b$ because $T(t)=T(b)-P(b)<T(b)$. Now $\delta=z_p-z_b>\log(p/b)-0.02>-0.02$, and the exact identity

$$
\frac{p(p+1)}{b(b+1)}=s\left(1+\frac{\delta}{1+s}\right)
$$

gives $(p/b)^2>s-0.02>28$. In particular $p>5b$ and $\delta>\log 5-0.02>0$. This proves $D_0>4b$, $J_0\le 2b$, and $E_0-D_0=2t+1<2b$.

Taking logarithms in the same identity and using $\log(1+y)\le y$ gives

$$
\left(1-\frac1{2(1+s)}\right)\delta
<\tfrac12\log s+0.02+\frac1{2b}
<\tfrac12\log s+0.021.
$$

Since $s>29$, the left-hand coefficient exceeds $59/60$. Also $(0.52\cdot59/60-1/2)\log s>0.021$, so $\delta<0.52\log s$. In particular $\delta<1+s$, and the identity for $p(p+1)/[b(b+1)]$ now gives $(p/b)^2<4s$.

The factorizations $h_0J_0=2U$ and $D_0E_0=2V$ have opposite parities in each pair. In particular $g$ is odd. Equivalently,

$$
g=\gcd(2t+1,2b+1,2p+1),
$$

since the sums and differences of the original factors give these three odd integers, and each original factor is half a sum or difference of two of them. Set $(h,J,D,E)=(h_0,J_0,D_0,E_0)/g$. We obtain

$$
1\le h<J<D<E<\tfrac32 D,\qquad h+E=J+D,\qquad E-D=J-h,
\qquad \gcd(h,J,D,E)=1.
$$

Both $hJ/2=U/g^2$ and $DE/2=V/g^2$ are integers, so $Q=hJDE/4$. Set $R=J/h$ and $A=(J-h)^2-g^{-2}$. The square identity $8Y+1=g^2(J-h)^2$ gives

$$
s=\frac{A}{4hJ}<\frac R4,\qquad R>116,\qquad r=\frac{4DE}{A},
\qquad 16hDE=\frac{A^2}{J}+4hA\delta.
$$

Moreover $E/J=E_0/J_0<p/b<2\sqrt{s}<\sqrt R$, so $hE^2<J^3$.

Because $g\ge1$ and $h\ge1$, we have $A\ge J^2-2hJ>0$. Since $\delta>0$, the last identity gives $16DE/J^2\ge R-4$. Solving the quadratic relation for $D$ and using $0<E-D<J$ yields

$$
\frac DJ\ge\frac{\sqrt{DE}}J-\frac12\ge\frac{\sqrt{R-4}}4-\frac12.
\tag{2}
$$

## A lower bound for every prime-free cofactor

For a positive integer $a$, define $a_{\ell'}=a/\ell^{v_\ell(a)}$. This operation is multiplicative. In particular

$$
Q_{\ell'}=\frac{h_{\ell'}J_{\ell'}D_{\ell'}E_{\ell'}}{4_{\ell'}}
\ge\frac{h_{\ell'}J_{\ell'}D_{\ell'}E_{\ell'}}4.
$$

The denominator $4_{\ell'}$ equals $1$ for $\ell=2$ and $4$ for odd $\ell$. If a prime divides three of $h,J,D,E$, the identity $h+E=J+D$ forces it to divide all four, contrary to primitivity. Thus at least two factors are free of $\ell$.

- If a factor in $\{D,E\}$ is free of $\ell$, that factor is at least $D$ and a second free factor is at least $h$. This includes the case where $\ell$ divides none of the four factors.
- If $\ell$ divides both $D$ and $E$, then $h$ and $J$ are free of $\ell$. Put $m=\ell^{\min(v_\ell(D),v_\ell(E))}$, so $m\mid E-D=J-h$ and $m<J$. The upper factor $L$ with valuation $v_\ell(m)$ satisfies $L_{\ell'}=L/m>D/J$. Together the three free parts contribute more than $hJ\cdot D/J=hD$.

Both cases give

$$
Q_{\ell'}\ge\frac{hD}{4}\ge \frac{h^2 R}{4}\left(\frac{\sqrt{R-4}}4-\frac12\right).
\tag{3}
$$

For $R>116$, both positive factors on the right increase with $R$. Already at $R=116$ and $h=1$, the bound is $29(\sqrt7-1/2)>62$, since $7\cdot58^2=23548>23409=153^2$. This proves the asserted separation from the cofactor $34$ at $Y=28$.

There is also a height bound. For $R>116$, the bracket in (3) is at least $\sqrt R/8$. If $Q_{\ell'}\le M$, then

$$
\log b < \frac{(32M)^{2/3}}4+1.52,\qquad
D\le \frac{4M}{h},\qquad E<\frac{6M}{h}.
$$

The first inequality follows from (1), $s<R/4$, and (3). The bounds on $D,E$ use $hD/4\le M$ and $E<3D/2$. They provide finite bounds on all four normalized factors for any prescribed cofactor bound $M$, uniformly in $\ell$.

## Exhaustion through cofactor 100,000

Suppose $Q_{\ell'}\le M$ for some prime $\ell$. We have $D>J>116h$, $hD\le4M$, and $D/J\ge\sqrt R/8$. Thus $116h^2<4M$ and $hJ^3\le(32M)^2$, giving the outer bounds on $h,J$. Write $a=(J-h)^2$ and let $n$ be the binary length of $\lfloor a/(4hJ)\rfloor$. Then $s<2^n$, hence $\delta<91n/250$ from $\log 2<0.7$. Also $a-1\le A<a$. The identity for $16hDE$ gives the necessary integer product bounds

$$
(a-1)^2<16hJDE,
\qquad 4000hJDE<250a^2+364n hJa.
\tag{4}
$$

For fixed $h,J$, the verifier first requires $a>116hJ$, which follows from $s>29$. It applies (4) to the increasing quadratic $D(D+J-h)$ using integer square roots, then retains only tuples with $D\le4M/h$, $2E<3D$, $hE^2<J^3$, odd $J-h$, and $\gcd(h,J,D)=1$. The last gcd equals $\gcd(h,J,D,E)$ because $E=D+J-h$. To retain exactly the tuples with a prime-free cofactor at most $M$, it factors $Q=hJDE/4$ and checks $Q/\max_{\ell}\ell^{v_\ell(Q)}\le M$.

For each retained tuple, set $b_0=33\cdot10^{12}$. From $2b+1=g(h+J)$ we have $0<g^{-2}\le\eta$, where $\eta=(h+J)^2/(2b_0+1)^2$. The verifier encloses $s$ in $[(a-\eta)/(4hJ),a/(4hJ)]$ and $r$ in $[4DE/a,4DE/(a-\eta)]$. These intervals enclose $z_b=1+s$ and $z_p=1+r$.

The function `log_endpoint` uses a refinement of (1). For $w\ge29$, Axler's bounds also give

$$
\frac1{4w}-\frac1{w^2}<w-z_x-\frac12<\frac1{4w}+\frac2{w^2}.
\tag{5}
$$

Indeed, put $G_k=w-1/2-u/4+ku^2$ with $u=1/w$. Multiplying $G_1$ by $F_{3/10}(u)$ gives $1+37u^3/40+9u^4/40+17u^5/40+3u^6/10>1+1/x$. Here $x^{-1}<24u^3/w\le (24/29)u^3$ follows from $e^w>w^4/24$. Multiplying $G_{-2}$ by $F_{53/40}(u)$ gives $1-21u^3/20-143u^4/80-213u^5/160-53u^6/20<1$. Together with $z_x=(1+1/x)/(2P(x)/x^2)$ these inequalities imply (5). [Axler, Theorems 1.1 and 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf).

Given $z_x\in[z_-,z_+]$, set $L=z_-+1/2$ and $H=z_++0.52$. Using $L<w<H$ in (5), the verifier encloses $w$ in

$$
\left[L+\frac1{4H}-\frac1{L^2},\quad
\min\left(H,z_++\frac12+\frac1{4L}+\frac2{L^2}\right)\right].
$$

The difference of the enclosures for $\log p$ and $\log b$ must meet

$$
\left[\log\frac{D+E}{h+J},\quad\log\frac{D+E}{h+J}+\frac1{2b_0}\right].
\tag{6}
$$

To see this, use $2p+1=g(D+E)$, $2b+1=g(h+J)$, and $p>b$. The quotient of $p/b$ by $(D+E)/(h+J)$ lies between $1$ and $1+1/(2b)$. The verifier computes the logarithms of the two integer sums in (6) by a rational series with outward rounding. It tests interval intersection using fractions throughout. [Rational logarithm routine](cofator_binario_do_prefixo.py).

For $M=100{,}000$, the verifier examines 136,739 lower pairs and 17,568,798 primitive quadruples after the geometric tests. Exactly 1,604 quadruples have a prime-free cofactor at most $M$. The interval test (6), using (5), leaves one tuple, $(h,J,D,E)=(1,298,1156,1453)$, of cofactor $86{,}122$.

The verifier refines each endpoint by 28 bisection steps for each bound, beginning with the enclosure from (5). For $x\ge b_0$ it uses the two strictly increasing functions of $w=\log x$

$$
L_*(w)=\frac1{F_{53/40}(1/w)}<z_x<
U_*(w)=\frac{1+1/b_0}{F_{3/10}(1/w)}.
$$

For an enclosing interval $[z_-,z_+]$, a rational test point $w_*$ with $U_*(w_*)<z_-$ is a valid lower bound on $w$. A test point with $L_*(w_*)>z_+$ is a valid upper bound. Applying these tests at the bisection points makes the intervals for the last tuple disjoint in (6).

The last rejection can also be checked directly. For this tuple $a=297^2$. The rational comparisons

$$
L_*(75.50432)>1+\frac{a}{4hJ},\qquad
U_*(77.67085)<1+\frac{4DE}{a}
$$

give $\log b<75.50432$, $\log p>77.67085$, and hence $\log(p/b)>2.16653$. In (6) the upper bound is less than $2.16629$. For an exact check, put $q=1155/1454$ and use

$$
\log\frac{2609}{299}+\frac1{2b_0}
\le2\sum_{j=0}^{47}\frac{q^{2j+1}}{2j+1}
+\frac{2q^{97}}{97(1-q^2)}+\frac1{2b_0}
<2.16629.
$$

Thus every coincidence other than $28$ has $Q_{\ell'}>100{,}000$ for every prime $\ell$. From the directory containing the note, run `python3 cofator_da_forma_primitiva.py 100000` to reproduce the calculation. [Verifier](cofator_da_forma_primitiva.py), [recorded results](cofator_da_forma_primitiva.json)

A second enumeration classified the factors by their positions relative to the exceptional prime. Among 116,315 primitive shapes with the prescribed cofactor and elementary geometry, 1,443 passed its directed rational bounds for $\delta$. The final inversion excluded the single surviving shape with a separation greater than 0.0002606574. Run `python3 auditar_cofator_da_forma_primitiva.py 100000 --reference cofator_da_forma_primitiva.json` to repeat the independent comparison. [Independent program](auditar_cofator_da_forma_primitiva.py), [audit record](auditar_cofator_da_forma_primitiva.json)

## The stronger assertion about odd prime support

Section 170 also extends to the normalized integer $Q$. If its prime support is contained in $\{2,\ell\}$ for an odd prime $\ell$, then all four normalized factors have that support because their product is $4Q$. They satisfy the primitivity, parity, and order conditions used by the small-prime enumeration and the large-prime pure and mixed cases. In the ratio estimates, the scale $g$ enters only through $0<g^{-2}\le1$. The small-prime enumeration uses $(J-h)^2-1\le A<(J-h)^2$, so its rejections hold for every such scale. Consequently $Q$ has at least two distinct odd prime factors, regardless of the prime divisors of $g$. [Effective proof](suporte_dois_ell_efetivo.txt), [finite verifier](suporte_de_dois_primos_por_lte.py).

The odd-prime support conclusion uses a finite check through $\ell=10^5$, the analytic exclusion of all $\ell\ge10^{15}$, and the lower analytic cutoff $10^5$ for primes that are non-Wieferich in base $2$. The published computation identifies $1093$ and $3511$ as the only base-$2$ Wieferich primes below $6.7\cdot10^{15}$. Both are in the finite check. The cofactor inequalities (2) and (3) and the exact minimum $34$ follow directly from the geometry and the finite coverage. [Dorais and Klyve, *A Wieferich Prime Search up to $6.7\times10^{15}$*](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.pdf).
