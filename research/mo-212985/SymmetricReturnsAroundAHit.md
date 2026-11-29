# Near and distant prime prefixes around an exact intersection

Let $T(t)=t(t+1)/2$, let $P_i$ be the sum of the first $i$ primes, and let $C(b)$ sum the positive nonprimes through $b$, including 1. Write $p=p_i$. Suppose $Y=T(t)=C(B)$, where $B$ is a nonprime, and write $\rho=P_i-Y$. An exact triple has $\rho=0$. We first allow any $\rho$ to make the finite assertions testable at genuine intersections of the two lower sequences.

## Exact bilateral bounds

Index the nonprimes around $b_0=B$ by consecutive signed ranks $v$. Put $H(v)=v(v+1)/2$ for every integer $v$. On any block whose smallest nonprime is at least 4, successive nonprimes differ by one or two since every even integer there is composite. Thus

$$
 T(t+u)-Y=ut+H(u),\qquad C(b_v)-Y=vB+R_v,\qquad H(v)\le R_v\le2H(v).
$$

For $v=-d<0$, the removed terms are $B,b_{-1},\ldots,b_{-(d-1)}$. Their distances below $B$ lie between $0,1,\ldots,d-1$ and twice these quantities, which proves the signed formula. We always require the indices to exist, with $t+u\ge0$. Similarly let $W_N=\max(p_{i+N}-p,p-p_{i-N})$ when $i>N$. Then

$$
 P_{i+r}-P_i=rp+D_r,\qquad 0\le D_r\le |r|W_N\quad(|r|\le N).
$$

For any positive integer $Q$ there exist $1\le k\le Q^2$ and integers $m,n$ with $|kp-mt|\le t/Q$ and $|kp-nB|\le B/Q$. Indeed take the fractional parts of $(up/t,up/B)$ for $u=0,\ldots,Q^2$ in the $Q^2$ equal square boxes. Subtract two points in the same box. For $N=Mk$, every signed integer $j$ with $|j|\le M$ satisfies

$$
\begin{aligned}
|P_{i+jk}-T(t+jm)-\rho|
 &\le |j|\,|kp-mt|+\max(|jk|W_N,H(jm)),\\
|P_{i+jk}-C(b_{jn})-\rho|
 &\le |j|\,|kp-nB|+\max(|jk|W_N,2H(jn)).
\end{aligned}
$$

The maximum bounds the difference of two nonnegative remainders. The *same* $k,m,n$ work in both directions for all these multiples. Lean verifies the simultaneous approximation, the signed arithmetic inequalities and the two curvature bounds for lists of gaps of size 1 or 2. The accompanying derivation identifies these lists with successive nonprimes and bounds the prime increments. [Simultaneous approximation](RetornoSimultaneoDeDirichlet.lean) · [Finite bounds in Lean](DesviosBilateraisDoRetorno.lean)

## Polynomial accuracy and the first possible return

Here and below assume a sufficiently large genuine triple. Put $L=\log p$ and $\theta=21/40$. The prime number theorem and partial summation give $P(x)\sim x^2/(2\log x)$. Consequently $t\sim B\sim p/\sqrt L$, $B-t=2P(B)/(B+t+1)\sim B/(2L)$, and $\delta=p(B-t)/(tB)\sim1/(2\sqrt L)$. Baker, Harman and Pintz give $\pi(x+x^\theta)-\pi(x)\gg x^\theta/\log x$. Apply this at $x=p$ and at $x=p-2p^\theta$ to obtain $W_N\le2p^\theta$ for $N\le p^{1-\theta}$ and all sufficiently large centers. [Prime sum asymptotic, Axler](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf) · [Short-interval prime count, Baker–Harman–Pintz, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)

Take $Q=\lfloor p^{19/120}L^{-1/6}\rfloor$ and $1\le M\le Q$. Then $Mk\le Q^3\le p^{1-\theta}$, and $m,n\ll k\sqrt L$. All the indices above exist since even the total lower rank excursion is $O(Q^3\sqrt L)=o(B)$. Each signed error for $j\ne0$ is

$$
 O\left(|j|\,p^{101/120}L^{-1/3}\right).
$$

Indeed $B/Q\asymp Q^2p^\theta\asymp p^{101/120}L^{-1/3}$, and the quadratic remainder $O(j^2 Q^4 L)$ is smaller uniformly, since $Q^6L/B\to0$. Taking $M=\lfloor Q/L\rfloor$ gives a bilateral progression of increasing length on which every prime prefix lies within $O(B/L)$ of both displayed lower terms. Those terms are uniquely nearest for large $p$, by their local spacings $(1+o(1))B$. The sign of a difference from its nearest term can vary.

The rank step must itself grow. The approximation gives $|k\delta-(m-n)|\le2/Q$. For every $k\ge1$, $k\delta\ge\delta>2/Q$ eventually, hence $m-n\ge1$ and $k\ge(2-o(1))\sqrt L$. Moreover, fixing the positive integer $m-n$ pins $k$ to an interval of length $4/(Q\delta)=o(1)$.

## A lower bound for all nearby ranks

For an integer $r$, let $e_T(r)$ and $e_C(r)$ be the distances from $Z=P_{i+r}$ to their nearest triangular and nonprime prefix values. At a genuine triple, uniformly for $1\le|r|\le R=\lfloor p^{19/40}\rfloor$,

$$
 \frac{e_T(r)}t+\frac{e_C(r)}B\ \ge\ \|r\delta\|-
 O\left(\frac{r^2 L}{t}+\frac{|r|p^\theta(B-t)}{tB}\right),
$$

where $\|x\|$ denotes distance to the nearest integer. The error tends uniformly to zero. In fact the first term is $O(p^{-1/20}L^{3/2})$, and the second is $O(L^{-1/2})$.

To prove this, write $s=Z-Y=rp+D_r$. Since $|s|=O(|r|p)=o(B^2)$, the nearest indices $t+u,b_v$ are in a range with all summands comparable to $B$. For example, the triangular cutoffs $t/2,2t$ and the nonprime cutoffs nearest $B/2,2B$ have prefix values differing from $Y$ by order $B^2$, using the even nonprimes. Intermediate step sizes are $O(B)$. The nearest errors are thus $O(B)$, and $|u|+|v|=O(1+|r|p/B)=O(|r|\sqrt L)$. The two signed formulas imply

$$
 \left|s(1/t-1/B)-(u-v)\right|
 \le e_T(r)/t+e_C(r)/B+H(u)/t+2H(v)/B.
$$

Substituting $s=rp+D_r$ and $D_r\le2|r|p^\theta$ proves the claim. In particular, a second exact triple at rank difference $r$ must fall inside the indicated shrinking neighborhood of an integer.

For every fixed $0<a<1/2$, at least a fraction $1-2a-o(1)$ of the ranks $1\le r\le R$ have $e_T(r)/t+e_C(r)/B\ge a-o(1)$, and likewise on the negative side. Indeed the increments of $r\delta$ are exactly $\delta\to0$, with $R\delta\to\infty$. Each complete unit interval contains $1/\delta+O(1)$ samples, of which $(1-2a)/\delta+O(1)$ have fractional part in $[a,1-a]$. For example at least half the ranks have one of the two normalized distances at least $1/8-o(1)$.

These results constrain the neighborhood of an exact center. The error bounds at a returning rank still grow in absolute units, and the distance bound vanishes at the center. An analysis of second differences gives explicit examples of why cancellation loses information about the original equality. [Second differences and the determinant test](determinant241_bilateral.md)

## Integer controls

The test used 20 actual triangular/nonprime pairs from lower cutoff 9 onwards. It reconstructs the surrounding primes and nonprimes with a segmented Eratosthenes sieve and checks 218 signed companions. The absolute central surplus is supplied by the previous continuous search. At the largest sampled upper prime, 106,016,100,865,679, the selected parameters are $Q=93,k=4295,m=24215,n=23809,M=8$. The largest error after subtracting the central surplus is 709,432,841,730, against the largest finite bound 747,313,917,320 and lower spacing about 19,124,668,901,030. The central surplus there is 38,766,980,862,476. Only the control at 28 is an exact triple. [Exact controls](symmetric_prefix_returns.json) · [Verification program](check_symmetric_prefix_returns.py) · [Input prefixes](cobertura_36t.json)

```sh
python3 -B check_symmetric_prefix_returns.py cobertura_36t.json symmetric_prefix_returns.json
```
