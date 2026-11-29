# What the neighboring prime increments can determine about an overshoot

Fix a genuine lower coincidence $Y=T(t)=C(B)$ with first upper crossing at $p=p_j$. Write $S_j=P(p_j)$, $U=P(B)$ and $E=S_j-Y$. Then $0\le E<p$. Keep the true indices, target factors, and signed prime increments $D_k=S_{j+k}-S_j$ fixed. Consider which positive integers $1\le e<p$ would be rejected by the strong neighbor tests if substituted for $E$. This count only varies the error in the congruences. At the actual prime crossing there is only one actual $E$.

The two basic families use moduli dividing $Y$ or $T(B)=Y+U$. Three further families use $U$, $(2t+1)^2$, and $(2B+1)^2$. Each family has a linear expression $aS_j+c$ whose value at $S_j=Y$ is divisible by its moduli. The strong test at neighbor $k$ asks for a divisor that divides $a(e+D_k)$ and fails to divide $aD_k$. The model applies to all five families at once. [The five tests and the 19 genuine errors](../duas-fatoracoes-reais/ResiduosDosDoisCortes.md)

**Even with the actual increments in a growing neighborhood, these tests leave $p^{1-o(1)}$ positive integer errors compatible with all their divisibility comparisons when $R=o(\log p/\log\log p)$.** Here one can use all indices $0<|k|\le R$, on both sides, and all prime powers in all five families. For each fixed $R\ge1$ at least $c_R p/(\log\log p)^{2R}$ errors survive for all sufficiently large $p$. The count permits independent information about the absolute prime sum or its rank to discard more errors.

## The general sieve

Let $D_1,\ldots,D_K$ be nonzero signed integers, with $K\le2R$. Let $M\ge2$ contain the permitted target divisors as divisors, with $\log M=O(\log p)$. One may use the product of the five family values above, since $B,t<p$ at all sufficiently large genuine lower crossings by the prime number theorem. A sufficient condition to pass all the tests is

$$v_\ell(e+D_i)\le v_\ell(D_i)\qquad(\ell\mid M,\ 1\le i\le K).$$

Use $v_\ell(0)=+\infty$. The scale factor $a$ adds the same valuation on both sides. Failure of divisibility for a composite test modulus requires failure at one prime power. We impose the displayed comparison at every power, regardless of the exponent in $M$.

For each prime $\ell\mid M$ with $\ell\le2K$, among $0\le j\le\lfloor K/(\ell-1)\rfloor$ at least one level has at most $\ell-2$ of the $D_i$ of valuation exactly $j$. Choose a nonzero residue $u\pmod\ell$ different from every $-D_i/\ell^j$ at that level. Take $e\equiv u\ell^j\pmod{\ell^{j+1}}$. Equal valuations now have no cancellation, and unequal ones give $v_\ell(e+D_i)=\min(j,v_\ell(D_i))$. The Chinese remainder theorem combines these restrictions into one progression of modulus $Q$. Chebyshev's bound and partial summation give

$$\log Q\le\sum_{\ell\le2K}\left(1+\frac{K}{\ell-1}\right)\log\ell=O(K\log(2K)).$$

For each remaining $\ell\mid M$ avoid all $\nu_\ell\le K$ distinct residues $-D_i\pmod\ell$. Put $x_\ell=\nu_\ell/\ell<1/2$, $s=\sum x_\ell$, and $\delta=\prod(1-x_\ell)\ge\exp(-2s)$. Intersecting one choice of forbidden class at each prime of a subset with the progression modulo $Q$ gives a single class modulo $Q\prod\ell$. Its count in $[1,p-1]$ differs from $(p-1)/(Q\prod\ell)$ by at most one.

Take an odd integer $H$ between $16(s+1)$ and $16(s+1)+2$. In the inclusion-exclusion formula the Bonferroni truncation through $H$ is a lower bound. Its normalized main term is at least $\delta/2$, since the discarded absolute tail is at most $\sum_{m>H}s^m/m!<e^{-2s}/2$. This follows from $m!\ge(m/e)^m$ and a geometric tail once $m>16(s+1)$. The sum of all counting errors is bounded by $(1+K\omega(M))^{H+1}$, where $\omega(M)$ is the number of distinct primes dividing $M$.

If $K\ge\sqrt{\log p}$, the reciprocal-prime sum from $2K$ to $(\log p)^2$ is $O(1)$ by Chebyshev's estimate and partial summation. Larger prime divisors contribute $O(\omega(M)/(\log p)^2)$. Thus $s=O(K)$. If $K<\sqrt{\log p}$, the estimate $s=O(K\log\log p)$ suffices. In either range, $K=o(\log p/\log\log p)$ gives $\log Q+s=o(\log p)$ and $(H+1)\log(1+K\omega(M))=o(\log p)$. The lower bound $(p-1)\delta/(2Q)-p^{o(1)}$ is $p^{1-o(1)}$. For $K=0$ all positive errors survive.

For fixed $K$, use complete inclusion-exclusion. Its counting error is at most $(K+1)^{\omega(M)}=p^{o(1)}$, since $M\ge(\omega(M)+1)!$. The small-prime modulus $Q$ is bounded in terms of $K$. For $2K<\ell\le(\log p)^2$, compare $1-K/\ell$ with $(1-1/\ell)^K$. Their ratio is $1+O_K(\ell^{-2})$, so Mertens' product theorem gives a lower bound $\gg_K(\log\log p)^{-K}$. The product over larger prime divisors is bounded below by a positive constant for large $p$. This proves the fixed-radius version. [Mertens' product estimate](https://archive.numdam.org/articles/10.5802/jtnb.687/)

## Known congruences of the genuine error

The same counting bounds hold after imposing any fixed congruence $e\equiv a\pmod N$ unless it already forces a tested witness. To state the exception precisely, let $m_{i,\ell}$ be the largest effective exponent available at increment $D_i$: a test at level $w\le m_{i,\ell}$ asks whether $\ell^w\mid e+D_i$ and $\ell^w\nmid D_i$. For the five families the multipliers are units at their tested primes. For $\ell^v\Vert N$ write $u=v_\ell(D_i)$. A witness is forced by this congruence if $u+1\le\min(v,m_{i,\ell})$ and $\ell^{u+1}\mid a+D_i$. This condition is sufficient by substitution.

In its absence consider first $v_\ell(a)<v$. Every $e$ in the class has the same valuation and leading unit as $a$. A witness at $\ell$ would require $u=v_\ell(a)$ and cancellation at the first permitted level $u+1\le v$, already ruled out. For $\ell\le2K$ with $\ell^v\mid a$, choose the valuation of $e$ among $v,\ldots,v+\lfloor K/(\ell-1)\rfloor$ by the unit argument above. This gives one progression $e=b+Qz$ extending the prescribed one, with $\log(Q/N)=O(K\log(2K))$.

In fact **$N$ can grow up to $p^{1-\eta}$ for any fixed $\eta>0$**. For each large $\ell\mid M$ put $v=v_\ell(N)=v_\ell(Q)$, including $v=0$. If $\ell^v\mid b$, increments with valuation less than $v$ are safe automatically. For increments divisible by $\ell^v$ exclude the classes

$$ (b+D_i)/\ell^v + (Q/\ell^v)z\equiv0\pmod\ell.$$

The coefficient of $z$ is a unit, so there are at most $K$ forbidden classes of $z$ per prime just as before. If $v_\ell(b)<v$ the preceding fixed-valuation argument applies. Run the same inclusion-exclusion on the interval of $z$ corresponding to $1\le e<p$. Its main term loses a factor of $N$, and its absolute counting error is still $p^{o(1)}$. Consequently at least $(p/N)p^{-o(1)}$ formal positive errors survive; the error term is absorbed uniformly since $p/N\ge p^\eta$. For fixed radius the bound is $\gg_{R,\eta}(p/N)/(\log\log p)^{2R}$. Thus such a congruence either forces a specific local witness already at a permitted prime power dividing $N$, or leaves many positive errors consistent with the comparisons.

In particular the genuine rank fixes $E\equiv\pi(p)-1-Y\pmod2$ because all primes after 2 are odd. If this residue is odd, the immediate neighbors detect it in the five families since at least one of $Y,U,T(B)$ is even. If it is even, the lower bound still holds **after imposing this actual rank-parity constraint**. Eleven of the 19 missed catalog targets have odd error. The other eight have even error and still have actual immediate witnesses at odd primes.

## The two immediate neighbors

For $R=1$ the increments are $-p$ and $q$, where $q$ is the prime following $p$. For the two basic families and any positive $e<p$, a strong witness exists exactly when

$$\gcd\bigl(T(t)T(B),(p-e)(q+e)\bigr)>1.$$

Indeed $0<p-e<p$ and $q<q+e<2q$. Thus a prime dividing either factor cannot divide that neighbor's own prime increment. For all five families replace $T(t)T(B)$ by $T(t)T(B)U(2t+1)(2B+1)$. Only the distinct primes matter at these two immediate neighbors. Factors from the two squared centers are odd, so the coefficient 8 introduces no exception. [Lean gcd equivalence and translation](ImmediateGcd.lean)

The computation counts such positive errors by exact inclusion-exclusion at the 20 nonunit catalog rows. A second direct count checks every positive error wherever $p<200000$. For the largest recorded lower coincidence, at $B=19124668901030$ and $p=106016100865679$, **8,519,382,648,543** positive errors pass the two basic families and **8,158,398,651,170** pass all five. The actual error, 38,766,980,862,476, is detected. A known prime-rank parity or an absolute prefix sum can constrain $e$ independently of this model. [Counts at every endpoint](counts.json) · [Reproducible computation](count_offsets.py)
