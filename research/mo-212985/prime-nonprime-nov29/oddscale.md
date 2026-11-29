# Excluding the two odd scales of the 13-smooth primitive shape

Write \(P(x)=\sum_{p\le x}p\). The primitive shape \((m,n)=(176,175)\) has \(V=5{,}405{,}400\). Its two remaining branches have the equations

\[
K\in\{61601,61951\},\qquad B=(Kg-1)/2,\qquad P(B)=Vg^2,
\]

where \(g\) is a positive odd integer with all prime factors at most 13. Both branches are impossible.

## Coarse localization

Set \(r_K=4V/K^2\). A solution has \(B\ge30800\) and satisfies

\[
r_K\le Q:=P(B)/B^2=r_K(1+1/(2B))^2
 \le Q_{\max}:=r_{61601}(1+1/61600)^2.
\]

The exact sieve through 30,800 gives \(P(30800)=47{,}924{,}378>Q_{\max}\,70841^2\). Monotonicity of \(P\) excludes \(B<70841\). From 70,841 through 905,238,547 the Massias–Robin lower bound gives \(Q\ge1/(2\log B)>1/42>Q_{\max}\), using \((27/10)^{21}>905{,}238{,}547\) and \(e>27/10\). [Axler, opening of Section 3](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

For \(B\ge905{,}238{,}547\), Axler's Theorems 1.1 and 1.2 give \(f_{1.2}(\log B)<Q<f_{5.3}(\log B)\), where

\[
f_c(L)=\frac1{2L}+\frac1{4L^2}+\frac1{4L^3}+\frac{c}{8L^4}.
\]

These functions decrease on \(L>0\). The exact comparisons \(f_{1.2}(88)>Q_{\max}\) and \(f_{5.3}(90)<r_{61951}\) give \(88<\log B<90\). In this interval \(B>(27/10)^{88}>10^{37}\), and hence \(0<Q-r_K<2/B<10^{-36}\). [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

## Enclosure of the prime sum

Let \(a=e^{60}\) and \(a\le t\le e^{90}\). Broadbent, Kadiri, Lumley, Ng and Wilk give \(|\psi(t)-t|<(1.12\cdot10^{-9})t\) on the larger interval \([e^{50},e^{100}]\). For any prime base \(p\le\sqrt t\), the total weight of its proper powers is at most \(\log t\), since the number of exponents is at most \(\log t/\log p\). Summing over those bases gives \(0\le\psi(t)-\theta(t)\le\sqrt t\log t\). The relative bound \((\log t)/\sqrt t\) decreases on this interval and is at most \(60e^{-30}<60(10/27)^{30}\). Consequently \(|\theta(t)-t|<\epsilon t\) for \(\epsilon=1.13\cdot10^{-9}\). [Broadbent et al., Table 8](https://arxiv.org/pdf/2002.11068#page=26)

For \(h(t)=t/\log t\), Abel summation and integration by parts yield

\[
P(B)=P(a)+\int_a^B h(t)\,dt+E,\qquad
|E|\le\epsilon\left(Bh(B)+ah(a)+\int_a^B t h'(t)\,dt\right)
 \le 2\epsilon Bh(B).
\]

The bound uses \(h'(t)>0\) on \([a,B]\). In particular \(|E|/B^2<2\epsilon/88\), and \(0\le P(a)/B^2\le(a/B)^2<e^{-56}\).

Write \(L=\log B\). The substitution \(v=L-\log t\) gives

\[
B^{-2}\int_a^B h(t)\,dt=\int_0^{L-60}\frac{e^{-2v}}{L-v}\,dv.
\]

Expand \((L-v)^{-1}=\sum_{j=0}^7 v^j/L^{j+1}+v^8/[L^8(L-v)]\) on this interval. Integrating the polynomial terms through infinity gives

\[
F(L)=\sum_{j=0}^7\frac{j!}{2^{j+1}L^{j+1}}.
\]

The omitted polynomial tail beyond \(L-60\) is at most \(e^{-28}\sum_{j=0}^7 j!/88^{j+1}\), since \(e^{-2v}\le e^{-28}e^{-v}\) there. The positive remainder is at most \(8!/(2^9\,88^8\cdot60)\). Together with the Abel-summation error and the initial contribution, these bounds give

\[
\left|P(B)/B^2-F(L)\right|<3\cdot10^{-11}\qquad(88<L<90).
\]

The verifier checks both error directions with rational arithmetic, substituting \(27/10\) for \(e\) in the negative exponential bounds. For each branch it then checks

\[
F(l)-3\cdot10^{-11}>r_K+10^{-36},\qquad
F(u)+3\cdot10^{-11}<r_K.
\]

Because \(F\) decreases, \(l<L<u\) is necessary. A Taylor sum for the exponential through degree 256, with the omitted tail bounded by its first term times \((1-x/258)^{-1}\) at \(x=l,u\), gives the following enclosing intervals for \(g=(2e^L+1)/K\). [Exact verifier](oddscale.py)

| \(K\) | \(l\) | \(u\) | Inclusive lower bound for \(g\) | Inclusive upper bound for \(g\) |
|---:|---:|---:|---:|---:|
| 61601 | 88.2550183 | 88.2550194 | \(6920057\cdot10^{27}\) | \(6920065\cdot10^{27}\) |
| 61951 | 89.2549854 | 89.2549866 | \(1870377\cdot10^{28}\) | \(1870381\cdot10^{28}\) |

## Exhaustive smooth-number check

Every eligible integer factors uniquely as \(uv\), where \(u=3^i5^j\) and \(v=7^a11^b13^c\), with all exponents nonnegative. For each group the script generates every product through twice the largest upper endpoint in the table. Inductively, the first prime power ranges over all powers through the current limit, and the remaining primes use the integer quotient of the limit by that power. Every \(g\) in either interval has both factors within the generated limit. For each of the 7,977 possible \(v\), binary search selects every \(u\) between \(\lceil g_{\min}/v\rceil\) and \(\lfloor g_{\max}/v\rfloor\) from the sorted list of 1,854 products.

Both intervals are empty of odd 13-smooth integers. The immediate predecessor and successor of each interval are included in the exact results. Each neighbor is itself within the generation limit, so any closer number would also have both factors within that limit. [Enumeration output](oddscale.json)

Run from this directory with Python 3 and its standard library.

```powershell
python -I ./oddscale.py
```
