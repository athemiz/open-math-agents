# Collisions between two squareclasses in a prime jump

Let $P(a)$ sum the primes through $a$, let $T(a)=a(a+1)/2$, and let $C(a)=T(a)-P(a)$. Fix a positive lower coincidence $Y=T(t)=C(B)$ at the first nonprime cutoff, and put $U=P(B)$. Its canonical prime jump is the integer interval $[l,H]=[P(r)+1,P(p)]$, where $p$ is the first prime with $P(p)\ge Y$ and $r$ is its predecessor. For the initial prime $2$, use the preceding sum zero. Write $\operatorname{sf}$ for the positive squarefree part.

For $B\ge152{,}603{,}617$, the map

$$
x\longmapsto \bigl(\operatorname{sf}(8x+1),\operatorname{sf}(8(x+U)+1)\bigr)
\qquad (l\le x\le H)
$$

has at most one unordered pair of distinct integers with the same image. The image $(1,1)$ occurs only at $Y$. Any pair with the same image requires, for some positive $j$,

$$
\left|\log B-(16j+3/2)\right|<\frac{1}{2\log B}.
$$

There were no collisions in the 20 archived genuine jumps beginning at 28. The small positive lower coincidence 1 has $U=0$ and the two points of its prime jump have different classes. The existence of a collision in an exceptional band remains open. The endpoint identity $Y=P(p)$ is a separate open question at unverified lower coincidences.

## The two defects and the exact finite test

Suppose $x<y$ have the same image. Set $E=y-x$, $A=8x+1$, and $D=A+8U$. The two products $A(A+8E)$ and $D(D+8E)$ are squares. The positive square roots are odd. Taking half their defects from $A+4E$ and $D+4E$ gives positive integers $m,n<2E$ with

$$
m(A+4E-m)=n(D+4E-n)=4E^2.
$$

As in the kernel-checked history inequality, $k=m-n>0$ and $kA^2<32UE^2$. Indeed $8U=k(4E^2/(mn)-1)$, and $8U=k((A+4E-m)(D+4E-n)/(4E^2)-1)>kA^2/(4E^2)$, since both factors in the numerator exceed $A+2E$. [History inequality](../history-class/HistoryClass.lean)

Substituting $m=n+k$ in the two equations gives the exact formulas

$$
4kE^2=(8U+k)n(n+k),\qquad
4k(x+y)=(8U+2k)n+k(k-1).
$$

The second follows from $A+4E=m+4E^2/m$ and $A+4E=4(x+y)+1$. Conversely, positive integral $E,n,k$ with these two identities and integer endpoints $x,y$ in the jump give the two square products, by reversing the two factorizations and completing squares. The verifier uses

$$
1\le k\le\left\lfloor\frac{32U(p-1)^2-1}{(8l+1)^2}\right\rfloor,
\qquad 2l+1\le x+y\le 2H-1.
$$

For each possible $k$, the second formula cuts out an integer interval for $n$. The first determines the only possible positive $E$ for a given $k,n$. Testing these candidates covers the entire jump.

## One possible centre and its two classes

When $k=1$, set $\lambda=8U+1$ and $M=(x+y)/2$. The exact formulas reduce to

$$
(2E)^2=\lambda n(n+1),\qquad 2(x+y)=n(4U+1),\qquad M=n(U+1/4).
$$

The second formula makes $n$ even. The first gives

$$
A=(\sqrt{\lambda n}-\sqrt{n+1})^2,
\qquad D=(\sqrt{\lambda(n+1)}-\sqrt n)^2.
$$

The two terms under square roots in each difference have the same squarefree part. Thus the respective classes are $\operatorname{sf}(n+1)$ and $\operatorname{sf}(n)$. They are coprime and distinct, since positive consecutive integers cannot both be squares. In particular they cannot both equal one. Because $A,D\equiv1\pmod 8$, both of their squarefree parts are $1\pmod 8$. For the odd integer $n+1$ this gives $n+1\equiv1\pmod 8$. For $n$ it gives an even valuation $v_2(n)$, since $\operatorname{sf}(n)$ is odd. Hence $16\mid n$, the odd part of $n$ is $1\pmod 8$, and $v_2(E)=(v_2(n)-2)/2$. Also $\operatorname{sf}(8U+1)=\operatorname{sf}(n(n+1))$ exactly. The genuine lower identity gives the additional expression

$$
8U+1=4(B-t)(B+t+1)+1=(2B+1)^2-(2t+1)^2+1.
$$

## Explicit estimates for the genuine lower cutoff

Set $w=\log B$ and $L=\log p$. For $B\ge152{,}603{,}617$ we have $w\ge18$. Axler's Corollary 3.3 and Theorem 1.1 give, for $a\ge B$ and $v=\log a$,

$$
\frac{a^2}{2v}<P(a)<\frac{a^2}{2v}(1+1/v).
$$

For the upper bound use $1/(2v)+1/(2v^2)+53/(40v^3)<1/v$ for $v\ge18$. In particular $U<(19/648)B^2$ and $Y>(1/2-19/648)B^2>0.47B^2$. Therefore $p>B$. Also $P(B^2)>B^4/(4w)>T(B)$, so $p\le B^2$. Since $P(p)-p<Y$,

$$
\frac{p^2}{4w}\le \frac{p^2}{2L}<P(p)<Y+p\le T(B)+B^2\le2B^2.
$$

In particular $p<3B\sqrt w$ and $L<w+\log 3+(\log w)/2<5w/4$. The last strict inequality holds at 18 and the difference $w/4-\log3-(\log w)/2$ increases thereafter. The inequality $B>48w^{5/2}$ follows at 18 from $e^{18}>2^{18}>48\cdot18^2\cdot5$, and $e^w/w^{5/2}$ is increasing there. Hence

$$
\frac pY<\frac{300\sqrt w}{47B}<\frac{300}{47\cdot48w^2}<0.01.
$$

Consequently $8l+1>8(Y-p)>8\cdot0.99Y$ and $Y>P(p)-p>0.99P(p)$. We have $Y/U>w/(1+1/w)-1>w-2\ge8w/9$ and $2Y/p^2>0.99/L$. Combining the bounds yields

$$
\frac{(8l+1)^2}{32Up^2}>0.99^3\frac89\frac45>\frac12.
$$

This forces $k=1$ for every collision. Also $U>B^2/(2w)>3B\sqrt w>p$. The centre spacing $U+1/4$ for consecutive $n$ therefore exceeds the entire jump width, so there is at most one candidate $n$. Then $E$ and the two endpoints are unique. [Axler, Theorem 1.1 and Corollary 3.3](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

## Explicit excluded bands

The same Axler bounds with their first three terms give

$$
\frac{2wU}{B^2}=F=1+\frac{1}{2w}+\frac{1}{2w^2}+\frac{\delta}{w^3},
\qquad 0<\delta<53/40.
$$

In fact $(w-1/2)F-w=1/(4w)+(\delta-1/4)/w^2-\delta/(2w^3)$ is positive and below $1/(3w)$ for $w\ge18$. Since $T(B)/U=(1+1/B)w/F$, we obtain

$$
-\frac{1}{3w}<\frac{T(B)}U-(w-1/2)<\frac{w}{B}.
$$

If a centre exists, $M,Y$ lie in the same jump and $|M-Y|<p$. Also $n\le(Y+p)/U<w(1+(1+6\sqrt w)/B)<2w$. Thus

$$
\left|n-\frac YU\right|<\frac pU+\frac{n}{4U}<\frac{6w^{3/2}}B+\frac{w^2}{B^2}.
$$

Using $Y/U=T(B)/U-1$, the two estimates give $|n-(w-3/2)|<1/(3w)+8w^{3/2}/B<1/(2w)$. Because $n=16j$, an explicit superset of eligible heights is given by the intervals

$$
\exp\!\left(16j+\frac32-\frac{1}{2(16j+1)}\right)<B<
\exp\!\left(16j+\frac32+\frac{1}{2(16j+1)}\right),\qquad j\ge1.
$$

Every intervening interval excludes collisions for all genuine lower cutoffs in it. The relative widths of the potentially eligible intervals tend to zero. The estimate gives no existence statement about genuine lower coincidences in those intervals.

## Genuine controls and geometric examples

The verifier uses the archived lower coincidences and the two verified preceding prime masses in the history data. Over all 20 jumps it finds two candidates surviving the centre interval. At $B=9$, $(k,n)=(2,3)$ gives a nonintegral sum of endpoints. At $B=160$, $(k,n)=(1,4)$ fails $16\mid n$. The verifier also recomputes the squarefree parts at every point of the three smallest jumps by trial division. [Exact outputs](results.json) · [Input controls](../history-crossing/controls.json) · [Lower-pair inventory](../cobertura_36t.json)

The midpoint condition after imposing $16\mid n$ can hold at the predicted scale and in a genuine prime jump if the lower shift is only required to satisfy the triangle identity. Take large positive $n\in16\mathbb Z$ and set $\alpha=2n+1+2\sqrt{n(n+1)}$. Take $h$ nearest to $2e^{n+3/2}/(\alpha+1)$. Choose the adjacent integers $J_-,J_+$ in the class $1-h\pmod4$ bracketing the larger root of

$$
J^2+h^2-(4n+2)Jh=2n+1.
$$

For each choice set $b=(J+h-1)/2$, $t=(J-h-1)/2$, $U_*=hJ/2$, $Y=T(t)$, and $M=n(U_*+1/4)$. The cuts $b_-,b_+$ are even and differ by two. They satisfy $T(b)-T(t)=U_*$ and $b=e^{n+3/2}+O(n)$, since the larger root is $\alpha h+O(1/h)$. The difference $8(Y-M)$ is the quadratic on the left minus $2n+1$, so $Y_-\le M_-<M_+\le Y_+$. If neither $(Y_-,M_-)$ nor $(Y_+,M_+)$ belonged to a single prime jump, each of $[Y_-,M_-)$ and $[M_+,Y_+)$ would contain a genuine prime prefix sum. These sums would be distinct, above $P(2b_+)$ by the Axler upper bound, and less than $Y_+-Y_-<2b_+$ apart. Distinct such sums differ by more than $2b_+$, a contradiction. The two examples in the verifier use $n=48,64$ and check the integer inequalities needed by this argument. Their artificial shifts $U_*$ come from the triangular geometry alone and the examples verify the centre condition.

The two algebraic square conditions by themselves also admit collisions. For example, with $n=16$ and any positive odd $q$, take $U_*=(17q^2-1)/8$, $M=16U_*+4$, and $x=M-17q$, $y=M+17q$. Then the exact two-product identities hold with $k=1$. This example verifies the square identities with a freely chosen shift.

Run from the workspace root.

```powershell
python -B work/lower-class-collision/check_collisions.py --output work/lower-class-collision/results.json
```

To regenerate the input controls and independently recompute the preceding masses, run the history verifier first. Omitting `--primesum` uses the exact archived masses and still rebuilds the controls.

```powershell
python -B work/history-crossing/check_history.py outputs/cobertura_36t.json --primesum work/primesum-1.8/primesum.exe --output work/lower-class-collision/regenerated_history.json
python -B work/lower-class-collision/check_collisions.py --data work/lower-class-collision/regenerated_history.json --output work/lower-class-collision/regenerated_results.json
```
