# Quartic curves at distinct common prefixes are nonisogenous

Let $P(x)$ sum the primes up to $x$, let $T(x)=x(x+1)/2$, and set $C(x)=T(x)-P(x)$, counting 1 among the nonprimes. At a positive common value $Y=T(t)=C(b)=P(p)$, take $b$ to be the last nonprime and $p$ the last prime in the respective prefixes. Put

$$
a=4t(t+1),\qquad d=4b(b+1),\qquad f=4p(p+1),
\qquad A=a(f-d),\qquad D=d(f-a).
$$

The quartic $W^2=X(X+a)(X+d)(X+f)$ has elliptic model $E:y^2=x(x+A)(x+D)$. **At distinct positive common values the reduced $j$-denominators have different prime supports, so the curves are nonisogenous over $\overline{\mathbb Q}$.** This rules out a transfer between hits by isogeny. The existence of another hit remains open. [Quartic model](TwoIndependentQuarticPoints.md)

The kernel-checked uniqueness bound is $83\,556\,903\,507\,072\,345>T(400\,000\,000)=80\,000\,000\,200\,000\,000$. Since $C(b)\le T(b)$, every hit besides 28 has $b>400\,000\,000$ and hence $\log b>19$. Here $e<11/4$ and $(11/4)^{19}<400\,000\,000$. [Bounded theorem and reproduction](SingletonThroughFifth.md) · [Kernel audit](fifth-boundary/AuditarCertificadoAposQuinto.log)

## The prime-sum increment

For $x\ge400\,000\,000$ and $\log x\ge19$, Axler's Theorem 1.1 and Corollary 3.3 imply

$$
\frac{x^2}{2\log x}<P(x)<\frac{x^2}{2\log x}\left(1+\frac1{\log x}\right). \tag{1}
$$

For the upper bound in (1), the last three terms of Axler's bound, after division by $x^2/(2\log x)$, are at most $1/\log x$ because $1/2+1/(2\cdot19)+53/(40\cdot19^2)<1$. [Axler, Theorem 1.1 and Corollary 3.3](https://numdam.org/item/10.5802/jtnb.1081.pdf)

At a hit in this range $t<b$, since $P(b)>0$. Applying (1) at $b$ and $4b$ gives $C(b)>(341/722)b^2$ and $P(4b)<(160/361)b^2$. Thus $P(p)=C(b)>P(4b)$ and $p>4b$.

Put $L=\log b$, $W=\log p$, and $v=1/\sqrt W$. By (1), $b(b+1)>2Y>p^2/W$ and $(t+1)^2>2Y>p^2/W$. Thus $L\ge W/2$, since $b>p/\sqrt{2W}$ and $e^W>2W$. Also $t+1>pv$. If $q\ge p+t+1$ and $s=q/p-1$, then $s>v$. By (1) and $\log(1+s)\le s$,

$$
\frac{P(q)}Y>
\frac{(1+s)^2}{(1+s/W)(1+1/W)}
\ge\frac{(1+v)^2}{(1+v^3)(1+v^2)}
>1+v.
$$

The middle inequality uses the increase of $(1+s)/(1+s/W)$ for $W>1$. The last reduces to $v+v^2+v^4<1$, since $v<1/4$. For comparison, set $u=(1+1/L)/L\le20/361$. Then

$$
\frac{P(b)}Y<\frac{u}{1-u}<\frac6{5L}\le\frac{12}{5W},
\qquad
\frac{b+1}Y<\frac{2W}{p}<\frac1{5W}.
$$

The last bound uses $b+1<p$ and $p=e^W>W^4/24>10W^2$. Since $13/(5W)<v$, the relative increase in $P(q)$ exceeds the sum of the last two bounds. Consequently

$$
P(q)>Y+P(b)+b+1=T(b+1) \qquad(q\ge p+t+1). \tag{2}
$$

## Crossed discriminant divisibility

The integral model has

$$
\Delta(E)=16\bigl[a d f(f-a)(f-d)(d-a)\bigr]^2,
\qquad c_4(E)=16(A^2-AD+D^2),
\qquad D-A=f(d-a).
$$

The differences factor as

$$
f-a=4(p-t)(p+t+1),\quad f-d=4(p-b)(p+b+1),\quad
d-a=4(b-t)(b+t+1).
$$

At the terminal prime $p>4b$, the factors $a,d,d-a$ are units and $v_p(f)=1$. Since $A\equiv D\equiv-ad\pmod p$, we have $v_p(c_4)=0$, $v_p(\Delta)=2$, and $v_p(j(E))=-2$.

Isogenous elliptic curves have the same primes of nonintegrality of $j$. Over $\overline{\mathbb Q}$, factor an isogeny into isogenies of prime degree. For degree $\ell$, the second $j$-invariant is a root of the integer modular polynomial $\Phi_\ell$, monic in the second variable after specialization at the first $j$-invariant. Integrality at the chosen valuation follows, and the dual gives the converse. Thus isogeny of the curves from two hits requires $p'\mid\Delta(E)$ and $p\mid\Delta(E')$. [Sutherland, Definition 19.15 and Theorem 19.17](https://math.mit.edu/classes/18.783/2023/LectureNotes19.pdf) · [Sutherland, Theorem 20.3](https://math.mit.edu/classes/18.783/2023/LectureNotes20.pdf)

Order the hits by $p'>p$. The only possible prime divisors of $\Delta(E)$ larger than $p$ are $p+t+1$ and $p+b+1$. Both are less than $2p$, and $p+1$ is even and composite. Thus $h=p'-p\in\{t+1,b+1\}$. Using $b'<p'/4$,

$$
p'+b'+1<\tfrac54(p+b+1)+1<\tfrac{25}{16}p+\tfrac94<2p,
\qquad 2b'+1<\tfrac58p+\tfrac32<p.
$$

In the factored discriminant for $E'$, all factors from $a',d',d'-a'$, apart from the factor 4, lie below $p$. The factors $p',p'+1,p'+t'+1,p'+b'+1$ lie strictly between $p$ and $2p$. So $p\mid\Delta(E')$ requires $p'-t'=p$ or $p'-b'=p$. Either implies $h\in\{t',b'\}$. Yet (2) gives $T(t')=P(p')>T(b+1)$ and therefore $b'>t'>b+1\ge h$. This proves that the two divisibilities cannot both hold.

At $Y=28$, $(t,b,p)=(7,9,11)$ and $(a,d,f)=(224,360,528)$. Direct substitution gives $\Delta(E)=2^{48}3^8 5^2 7^4 11^2 17^2 19^2$. Every other hit has $b>400\,000\,000$. Its terminal prime exceeds 19 and is a prime of nonintegrality of its $j$, so the curve at 28 lies in a different isogeny class.

## Lean checks

The aggregate theorem uses the original integer prefixes and the earlier bounded certificate. Its two analytic hypotheses are the upper and lower prime-sum envelopes for integer arguments at least $400{,}000{,}000$. It recovers the exact cuts of 28 in the finite case and proves the denominator separation in both cases. [Actual prefix inequalities](QuarticSupportFromPrimeBounds.lean) · [Growth audit](QuarticSupportFromPrimeBounds.log) · [Aggregate theorem](fifth-boundary/DistinguishQuarticsAtHits.lean) · [Aggregate audit](fifth-boundary/DistinguishQuarticsAtHits.log)

Lean also checks that rational endpoints connected by a finite chain of bidirectionally monic integer-polynomial relations have the same denominator primes. The intermediate values may lie in any extension field of the rationals. For true prefix hits the aggregate excludes every such chain. The written argument invokes Axler for the two bounds and Sutherland to associate a modular-polynomial chain with an isogeny. [Transfer of integrality](MonicPathsAndDenominators.lean) · [Transfer audit](MonicPathsAndDenominators.log) · [Exclusion of chains](fifth-boundary/NoMonicPathAtHits.lean) · [Exclusion audit](fifth-boundary/NoMonicPathAtHits.log)

The kernel-checked theorem <code>mutual_support_gap</code> proves the two restrictions on $h$ from the factored support and concludes $t'\le b+1$. Its axiom report lists <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. [Factored support](DiscriminantSupport.lean) · [Kernel audit](DiscriminantSupport.log)

The growth companion <code>prime_sum_growth_at_overlap</code> proves the growth implication at $p+h$ from explicit prime-sum envelopes, with $h=t+1$. Its other size hypotheses hold here since $p\ge4b$, $p\le Y$, and $b=e^L>L^4/24>100L$ for $L\ge19$. Its axiom report also lists <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. The use here of Axler's estimates and of the modular-polynomial theorem is in the written proof. [Prime-sum growth](PrimeSumGrowthAtOverlap.lean) · [Kernel audit](PrimeSumGrowthAtOverlap.log)

The Lean companions give the integral Weierstrass model and identify the rational invariant with Mathlib's $j$. The theorem <code>distinct_denominator_primes</code> assumes the separation $p>4b$ at both cuts and the growth inequality at $p+t+1$. Its axiom report lists only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. The same module computes the reduced denominator at 28 as $6\,819\,697\,217\,025$. [Integral model](IntegralQuarticModel.lean) · [Model audit](IntegralQuarticModel.log) · [Reduced denominator](RationalModelDenominator.lean) · [Denominator audit](RationalModelDenominator.log) · [Distinct denominators](DistinctQuarticDenominators.lean) · [Kernel audit](DistinctQuarticDenominators.log)

## Reproduction

Use the Lean 4.33.1 research workspace with the Mathlib imports, `BaseDaProva.olean`, and the preceding bounded certificate available. Compile the modules at the research root in this order: `DiscriminantSupport`, `IntegralQuarticModel`, `RationalModelDenominator`, `DistinctQuarticDenominators`, `PrimeSumGrowthAtOverlap`, `QuarticSupportFromPrimeBounds`, `MonicPathsAndDenominators`. For each, use `lean -j 1 -o NAME.olean NAME.lean` with the research root on `LEAN_PATH`. Then run `./work/fifth-boundary/build.ps1 -Modules DistinguishQuarticsAtHits,NoMonicPathAtHits` from the workspace root. [Preceding bounded certificate](SingletonThroughFifth.md) · [Build script for the final modules](fifth-boundary/build.ps1)
