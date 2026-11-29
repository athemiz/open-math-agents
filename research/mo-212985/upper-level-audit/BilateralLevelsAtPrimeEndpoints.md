# Two phase levels around a prime-prefix endpoint

Let $T(x)=x(x+1)/2$, let $P(x)$ sum the primes through an integer cutoff, and set $C(x)=T(x)-P(x)$. For real heights $s\ge2$, let $B(s)$ be the first cutoff with $C(B(s))\ge s$. Write $U(s)=P(B(s))$ and $k(s)=\pi(B(s))$. The two nonnegative inverse triangular indices and the phase are

$$
a(s)=T^{-1}(s),\qquad b(s)=T^{-1}(s+U(s)),\qquad
h(s)=b(s)-a(s),\qquad \Phi(s)=k(s)-h(s).
$$

The phase is continuous and strictly increasing. The fractional part of the last phase level before a given endpoint yields a unilateral obstruction. Using both sides gives an equivalence at a mesh that depends only on the size of the terminal prime. [Integer levels inside a prime-prefix jump](../IntegerLevelsAtPrimeEndpoints.md) · [Unilateral test and exact lower cells](EarlierLevelsAtTriangularPrimeEndpoints.md)

## An exact bilateral test

Let $S=P(p)$, where $p$ is prime, and let $p^+$ be the next prime. Fix an integer $q\ge2$. Assume there is a level of $q\Phi$ in each of $(S-p,S)$ and $(S,S+p^+]$. Let $s_-$ and $s_+$ be the closest such heights on the left and right, and put $m_-=q\Phi(s_-)$ and $m_+=q\Phi(s_+)$. Strict increase and continuity give

$$
m_-=\lceil q\Phi(S)\rceil-1,\qquad m_+=\lfloor q\Phi(S)\rfloor+1,\qquad
m_+-m_-=1+\mathbf 1_{q\Phi(S)\in\mathbb Z}.
$$

For every integer $S\ge2$ with $U(S)>0$, rationality of $\Phi(S)$ implies both triangular identities and the lower equality. In fact $h=b-a>0$ is rational and $2U=h(2a+h+1)$ makes $a$ rational, hence $b$ rational. The positive rational numbers $2a+1$ and $2b+1$ have integer squares $8S+1$ and $8(S+U)+1$. They must be odd integers. Thus $a$ and $b$ are integers. The canonical nonprime cutoff satisfies $B(S)-1<b\le B(S)$, so $b=B(S)$ and $S=C(B(S))$. The converse follows immediately from integer $a$ and $b$.

It follows that **the label difference is 2 exactly at a triple coincidence, and 1 otherwise**. The difference alone suffices because $S$ is integral. Equivalently the residues of the two labels are $(-1,1)\pmod q$ at a triple, and the pair of residues characterizes it for all $q\ge2$ when both samples exist. The last and first labels translate by the same integer multiple of $q$ if the count is normalized relative to $k(S)$.

The Lean proof takes the two strict neighboring labels given by the floor and ceiling formulas. For any fixed positive denominator and integer normalization, the original conjecture is equivalent to label difference one at every prime endpoint other than 28. The distance and sample-existence bounds below use separate analytic estimates. [Kernel proof of the equivalence](BilateralPrimeGrid.lean) · [Original rationality criterion](../FaseDosDoisRadicais.lean)

## Size of a sufficient grid and physical separation

Let $L=\log p$. The prime number theorem gives $p^+/p\to1$, $P(p)\sim p^2/(2L)$, and $C(x)\sim x^2/2$. Therefore uniformly on $[S-p,S+p^+]$,

$$
a(s)\sim b(s)\sim B(s)\sim p/\sqrt L,\qquad
U(s)\sim p^2/(2L^2),\qquad h(s)\sim p/(2L^{3/2}).
$$

On each smooth piece,

$$
\Phi'(s)=\frac{h(s)}{(a(s)+1/2)(b(s)+1/2)}\sim\frac1{2p\sqrt L}.
$$

Each of the two adjacent jumps consequently has phase width $(1+o(1))/(2\sqrt L)$. For every fixed $\varepsilon>0$, the grid $q=\lceil(2+\varepsilon)\sqrt L\rceil$ has both samples for all sufficiently large $p$.

An explicit bound is $q=\lceil4\sqrt L\rceil$ for $L\ge32$. Theorem 1.1 and Corollary 3.3 of Axler give $x^2/(2\log x)<P(x)<x^2(1+1/\log x)/(2\log x)$ when $\log x\ge29$. Use $p^+<2p$ and $p>100L$. Throughout the interval,

$$
0.98p^2/L<2s+1/4<1.073p^2/L.
$$

Thus $a(s)>0.9p/\sqrt L$, and $B(s)\ge a(s)$ gives $\log B(s)>29$. Also $B(s)\le p$ because $C(p)>P(p)+2p$ by the upper bound. Write $B=B(s)$ locally. Then $2U(s)<B^2/27$ and $2s>B^2-B-2U(s)>0.95B^2$. Hence $B<1.07p/\sqrt L$ and both $a(s)+1/2$ and $b(s)+1/2$ are below $1.1p/\sqrt L$. Since $2U(s)>B^2/L$, the exact identity for $h(s)$ gives

$$
\Phi'(s)>\frac{0.9^2}{2.2\cdot1.1^2}\frac1{p\sqrt L}>\frac1{4p\sqrt L}.
$$

Each interval has length at least $p$ and thus contains an interior grid point at the claimed resolution. [Axler's bounds on prime sums](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Set $d_-=S-s_-$ and $d_+=s_+-S$. The same uniform asymptotic gives

$$
d_-+d_+=(2+o(1))\frac{p\sqrt L}{q}(m_+-m_-).
$$

For sufficiently large $p$, a threshold $3p\sqrt L/q$ therefore distinguishes the two cases using just the physical distance between the certified levels. At a triple the two distances separately satisfy $d_-,d_+\sim 2p\sqrt L/q$. The grid construction decides the exact finite test before the estimate is needed.

## What the genuine lower increments control

Suppose a triple occurs and set $A=a(S)+1/2$, $D=B(S)+1/2$, and $f_0=A^{-1}-D^{-1}$. Write $M(s)=P(B(s))-P(B(S))$, the signed mass of lower primes crossed. Then the asymmetry of the two physical distances satisfies

$$
\begin{aligned}
d_--d_+={}&\frac{D^{-3}}{f_0}\int_{s_-}^{s_+}|M(s)|\,ds\\
&-\frac12\left(A^{-2}+A^{-1}D^{-1}+D^{-2}\right)(d_-^2+d_+^2)
+O(L^3/p).
\end{aligned}
$$

Indeed $B(s)$ changes by $O(\sqrt L)$ in the two jumps, since at least every other lower integer is nonprime, of size $\asymp p/\sqrt L$. Therefore $M(s)=O(p)$. For $v=s-S$, expand the exact derivative

$$
\Phi'(s)=(A^2+2v)^{-1/2}-(D^2+2(v+M(s)))^{-1/2}.
$$

It is $f_0+D^{-3}M(s)-(A^{-3}-D^{-3})v+O(p^2/B(S)^5)$. Integrate on both sides, use that the phase rises by $1/q$ on each side, and divide by $f_0\asymp1/(p\sqrt L)$. This gives the stated error. The integral weights each crossed prime by its distance in height from the outward grid level. When no lower prime is crossed, the derivative is strictly decreasing and $d_+>d_-$ exactly. If the distance of a lower prime transition from the outward grid level divided by $B(S)$ tends to infinity, its mass term dominates the $O(L)$ curvature term and gives $d_->d_+$ for sufficiently large $p$.

These are tests on certified phase heights. Local prime words and upper masses alone leave an additive constant in the lower prefix. In each of the nine false controls, keep the true upper masses and all local prime indicators and set $\widehat P(d)=P(d)+e$ locally near the lower cutoff, with $e=C(B(S))-S>0$. The associated artificial lower sum satisfies $\widehat C(B(S))=S$ with the same canonical cutoff. It has precisely the same genuine local increments as $C$. This shows the need for an absolute lower anchor when using local prime patterns. The bilateral characterization leaves the existence of further coincidences open.

## Minimum grids on the ten published controls

The verifier uses the exact anchors described in the unilateral note. It computes the next prime by trial division, forms $P(p^+)=S+p^+$, and enumerates the genuine nonprime cells in both jumps. Each grid is tested from $q=2$ upward. Exact floor and ceiling computations at the endpoints independently check the range of labels found by enumerating the cells. The output records both rational heights, both distances, and the first grid with two samples. [OEIS A066527](https://oeis.org/A066527/b066527.txt) · [Exact output](bilateral_results.json)

The fresh Lean import checks the labels at the concrete inputs $(S,U)=(28,17)$ and $(10,10)$. To rebuild it with the earlier research objects available, run the commands below from the research workspace. [Concrete import](BilateralGridAudit.lean) · [Audit log](BilateralGridAudit.log)

~~~powershell
& ./work/rodar_lean_pesquisa.ps1 -Source work/upper-level-audit/BilateralPrimeGrid.lean -Jobs 1 -Object
& ./work/rodar_lean_pesquisa.ps1 -Source work/upper-level-audit/BilateralGridAudit.lean -Jobs 1
~~~

| $p$ | $p^+$ | Least $q\ge2$ | $(m_-\bmod q,m_+\bmod q)$ | $m_+-m_-$ |
|---:|---:|---:|:---:|---:|
| 5 | 7 | 2 | (0, 1) | 1 |
| 11 | 13 | 4 | (3, 1) | 2 |
| 1,327 | 1,361 | 5 | (1, 2) | 1 |
| 8,539 | 8,543 | 3 | (1, 2) | 1 |
| 1,207,429 | 1,207,439 | 5 | (1, 2) | 1 |
| 767,241,479 | 767,241,491 | 5 | (2, 3) | 1 |
| 5,122,568,573 | 5,122,568,593 | 7 | (1, 2) | 1 |
| 44,467,195,021 | 44,467,195,033 | 6 | (2, 3) | 1 |
| 3,698,556,899,839 | 3,698,556,899,857 | 7 | (4, 5) | 1 |
| 8,895,645,933,511 | 8,895,645,933,607 | 6 | (0, 1) | 1 |

The two samples at 28 are $213073/10368$ and $598689/15488$. The first uses lower mass 17 at cutoff 9 and the second uses lower mass 28 at cutoff 12. The intervening lower prime 11 changes the mass between the samples.

Run from the directory containing `two_index_windows.json` and the `upper-level-audit` folder.

```powershell
python -B upper-level-audit/check_bilateral_levels.py --output upper-level-audit/bilateral_results.json
```
