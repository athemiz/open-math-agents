# An exact prime jump with two small norm representations

Let $P(x)=\sum_{q\le x}q$, where $q$ ranges over the primes, and $T(t)=t(t+1)/2$. There are arbitrarily large actual primes $p$, with actual preceding prime $p^-$, for which integers $t<B$ and constructed values $\widetilde Y=T(t)$ and $\widetilde U=T(B)-T(t)$ have the following properties.

* The integer $B$ is composite.
* For every fixed $A>0$, the differences $\widetilde Y-P(p)$ and $\widetilde U-P(B)$ are $o(p^2(\log p)^{-A})$. The same upper difference is obtained at $p^-$ by assigning the value $\widetilde Y-p$ there.
* Both integers $8(\widetilde Y-\widetilde U)+1$ and $8(\widetilde Y-p-\widetilde U)+1$ have representations $u^2-2z^2$ with $u,z$ positive, $u$ odd, $z$ even, $u\sim2p/\sqrt{\log p}$ and $z\sim p/(\log p)^{3/2}$. Their exact difference is $8p$.

The construction concerns approximations to the two true prime sums. Their exact coincidences remain open.

For the construction, extend $T$ to the reals. Put $Q(x)=\operatorname{li}(x^2)$, $a_0(x)=\sqrt{8Q(x)+1}$, and let $b_0(x)$ be the large positive solution of

$$
T(b_0)-\operatorname{li}(b_0^2)=Q(x).
$$

The smooth function on the left is eventually strictly increasing and unbounded, so $b_0$ is well defined and differentiable for all large $x$. Set $c_0(x)=2b_0(x)+1$, $u_0=2a_0-c_0$, and $z_0=c_0-a_0$. Using $\operatorname{li}(x^2)\sim x^2/(2\log x)$, we obtain $b_0(x)\sim x/\sqrt{\log x}$ and

$$
u_0(x)\sim2x/\sqrt{\log x},\qquad
z_0(x)
=\frac{8\operatorname{li}(b_0(x)^2)}{c_0(x)+a_0(x)}
\sim x/(\log x)^{3/2}.
$$

Differentiating gives $u_0',z_0'=O((\log x)^{-1/2})$. In detail, $Q'(x)=x/\log x$, $a_0'=4Q'/a_0$, and $b_0'=Q'/(b_0(1-1/\log b_0)+1/2)$.

Take arbitrarily large integers $s\equiv1\pmod6$. At $\log x=s^2/2$ and at $\log x=2s^2$ the continuous quotient $(s u_0(x)-2z_0(x))/(2x)$ tends to $\sqrt 2$ and $1/\sqrt 2$, respectively. Choose a point $x_s$ between them where the quotient equals 1. The same asymptotics give $\log x_s\sim s^2$. There is a true prime $p\in(x_s,x_s+O(x_s^{3/5}))$. On this interval the derivative of $s u_0-2z_0-2x$ is bounded, hence

$$
s u_0(p)-2z_0(p)-2p=O(p^{3/5}).
$$

[Guth–Maynard, Corollary 1.3, with a fixed exponent strictly between $17/30$ and $3/5$](https://arxiv.org/abs/2405.20552).

Choose an integer $u=u_0(p)+O(1)$ in the following class modulo 12 and define $z$ by

$$
s u-2z=2p+s^2-2.
$$

The congruence $u\equiv s\pmod4$ makes $u$ odd and $z$ even, since $p$ is odd. Independently choose $u$ modulo 3 so that $(s+1)u-2p-s^2+2\equiv1\pmod3$. This is possible because $s+1\not\equiv0\pmod3$. It gives $u+2z\equiv1\pmod3$. The resulting $z$ satisfies $z=z_0(p)+O(p^{3/5})$. Both $u-2s$ and $z-2$ remain positive and have the same respective asymptotic sizes as $u,z$.

Set $a=u+z$ and $c=u+2z$. The integers $t=(a-1)/2$ and $B=(c-1)/2$ are positive for large $p$, and $B>t$ is a multiple of 3. For the constructed $\widetilde Y,\widetilde U$, one has

$$
8(\widetilde Y-\widetilde U)+1
=2a^2-c^2=u^2-2z^2,
\qquad
u^2-2z^2-\big((u-2s)^2-2(z-2)^2\big)=8p.
$$

In the second equality the coordinate differences are $2s$ and 2, and the defining linear equation gives the last expression. Thus both norms lie in the same asymptotic range as the norm at a putative overlap, even with the exact real prime jump retained. The upper error at $p^-$ is identical to that at $p$ because $P(p^-)=P(p)-p$.

Finally $t-(a_0(p)-1)/2$ and $B-b_0(p)$ are $O(p^{3/5})$. The derivatives of $T$ and $x\mapsto\operatorname{li}(x^2)$ on the relevant range $x\asymp p/\sqrt{\log p}$ give

$$
\big|\widetilde Y-\operatorname{li}(p^2)\big|
+\big|\widetilde U-\operatorname{li}(B^2)\big|
=O(p^{8/5}/\sqrt{\log p}).
$$

The prime number theorem with error for $P$ now proves the asserted comparison with both genuine prime sums. Thus the two simultaneous norm conditions, the genuine prime jump and all fixed logarithmic orders in the prime-sum expansions are compatible. An argument using these inputs still needs a property of the true sums at substantially finer precision to rule out an exact isolated overlap. [Axler, equation (1.3)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)
