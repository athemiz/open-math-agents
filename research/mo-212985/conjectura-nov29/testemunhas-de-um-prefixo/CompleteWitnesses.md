# When a later prime prefix can always witness a missed triangular target

Let $Y=T(t)=C(B)\ge2$ be a genuine lower coincidence and let $S_j=P(p_j)$ be the first prime prefix with $S_j\ge Y$. Put $a=t/\gcd(t,2)$ and $b=(t+1)/\gcd(t+1,2)$. They are coprime and $ab=Y$.

**Every miss has infinitely many witnesses using just one of the factors $a,b$, and an exact hit has none.** A witness consists of a later index $k$ and a choice $d\in\{a,b\}$ such that $d\mid S_k$ but $d\nmid S_k-S_j$. The difference is the sum of the intervening primes. In fact, for each fixed missed target one can use the same factor at a positive lower proportion of all prime indices $k$. The density constant depends on the target. This statement gives completeness when the permitted distance is unrestricted. The finite catalog separately measures how close a witness actually occurs.

## Common zero residues for the two sequences

Fix a modulus $m\ge2$. A positive lower proportion of primes $q$ have all three properties

$$q\equiv1\pmod{2m},\qquad P(q-1)\equiv0\pmod m,\qquad C(q-1)\equiv0\pmod m.$$

More generally, for each fixed residue $u$ modulo $m$ the pair of residues $(P(q-1),C(q-1))=(u,-u)\pmod m$ occurs with positive lower proportion. Shiu gives arbitrarily long runs of consecutive primes congruent to 1 modulo $2m$. Maynard's Theorem 3.3 gives a positive proportion of starting primes for runs of $m$ such primes, for fixed $m$. Traversing the run, the mass immediately preceding each prime advances by 1 modulo $m$, so it takes each residue exactly once. At each of the primes $q$ in the run, $m$ divides $T(q-1)$ since $2m$ divides $q-1$. This proves the assertion about both sequences. A chosen $q$ belongs to at most $m$ candidate starting positions for a run of this length. To count $q\le X$, restrict the starts in Maynard's theorem to $X/2$; its run diameter is $O(\log X)$, so this loses only a constant factor in the lower bound. The prime immediately before $q$ gives precisely the prefix $P(q-1)$. [Shiu, *Strings of congruent primes*](https://doi.org/10.1112/S0024610799007863) · [Maynard, *Dense clusters of primes in subsets*, Theorem 3.3](https://doi.org/10.1112/S0010437X16007296)

## Application at the first upper crossing

We have $Y\le S_j<2Y$. For $p_j=2$ or $3$, the assertion follows from $Y\ge2$ and the two prefix sums 2 and 5. For $p_j=5$, the previous sum is 5, and $Y>5$. Starting with $P(5)=10$, Bertrand's postulate gives $P(p)\ge2p$ for every prime $p\ge5$ by induction: if $p'$ is the next prime, then $p'<2p\le P(p)$ and hence $P(p')>2p'$. It follows for every later crossing that its last prime is smaller than $Y$, since the previous prefix is already at least that prime. Thus the overshoot is smaller than $Y$. [Formal statement of Bertrand's postulate](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html)

If $S_j=Y$, either factor divides $S_j$ and therefore divides $S_k-S_j$ whenever it divides $S_k$. If $S_j>Y$, the interval bound shows $Y\nmid S_j$. Since $a,b$ are coprime, at least one of them, say $d$, fails to divide $S_j$. Apply the positive-proportion result with the fixed modulus $m=Y$ and $u=0$. Each resulting later index $k$ has $Y\mid S_k$, so $d\mid S_k$ and $d\nmid S_k-S_j$. This also gives the same lower nonprime endpoint $q-1$ with $Y\mid C(q-1)$ at every one of these witnesses.

The recurrence modulo $m$ and the equivalence between a miss and the existence of arbitrarily late witnesses are separate Lean statements. The latter takes arbitrarily late multiples of $Y$ as a hypothesis. The argument above supplies it for the prime prefix sequence from Maynard's theorem. Neither the density constant nor the waiting time is uniform in $Y$. The existence theorem still allows a second exact hit. [Formal arithmetic](WitnessCompleteness.lean)

## When a prime modulus suffices

For the first upper crossing of **any** triangular target $Y=T(t)\ge2$, a single-prime witness exists exactly when $\operatorname{rad}(Y)\nmid S_j$, where $\operatorname{rad}$ is the product of the distinct prime factors. Indeed, if a prime factor $\ell\mid Y$ fails to divide $S_j$, later prefixes with residue zero modulo $\ell$ give witnesses; that prime factor belongs to exactly one of $a,b$. Conversely, if every prime dividing $Y$ divides $S_j$, then every such prime divides $S_k-S_j$ whenever it divides $S_k$. For arbitrary prime powers the analogous statement describes precisely which levels work: $\ell^v$ detects the miss exactly when $v_\ell(S_j)<v\le v_\ell(Y)$. If the radical is at least the crossing prime $p_j$, every miss is visible with a prime modulus because $0<S_j-Y<p_j$.

There is an unconditional absolute bound on the number of indices that can fail this last sufficient size test. As $X$ grows, among $X\le t\le 2X$ at most

$$
O\!\left(\sqrt{X}\exp\!\left(C\sqrt{\frac{\log X}{\log\log X}}\right)\right)
$$

have $\operatorname{rad}(T(t))<p_j$. In particular at most $O_\epsilon(X^{1/2+\epsilon})$ indices in the band can miss the prime prefix while remaining invisible to *all* prime-modulus witnesses. The assertion is an absolute count of indices; it makes no density assumption within the much smaller subset that also satisfies $T(t)=C(B)$.

To prove it write $\rho(n)=n/\operatorname{rad}(n)$ and $L=\log X$. At the first upper crossing, $P(p_j)-T(t)<p_j$ and the prime number theorem gives $p_j\sim t\sqrt{\log t}$. Since $\gcd(t,t+1)=1$ and $\operatorname{rad}(t(t+1))\le2\operatorname{rad}(T(t))$, any exceptional index has

$$
\rho(t)\rho(t+1)\gg X/\sqrt L.
$$

One of $t,t+1$ must therefore have $\rho(n)\gg\sqrt X/L^{1/4}$. For $0<\delta<1/4$ put $\alpha=1-\delta$. Write $\rho(n)^\alpha=\sum_{d\mid n}g(d)$, with $g$ multiplicative, $g(\ell)=0$ at primes, and $g(\ell^k)=\ell^{(k-1)\alpha}-\ell^{(k-2)\alpha}$ for $k\ge2$. The terms are nonnegative. It follows that

$$
\sum_{n\le 3X}\rho(n)^\alpha
\le 3X\prod_{\ell}\left(1+
 \frac{\ell^\alpha-1}{\ell^2(1-\ell^{-\delta})}\right).
$$

Each increment in the product is at most $1/[\ell(\ell^\delta-1)]$. The primes at most $z=\delta^{-1/2}$ contribute $O(z\log(1/\delta))$ to its logarithm. The rest contribute $O(1/(\delta\log z))$, using $\ell^\delta-1\ge\delta\log\ell$ and $\sum_{\ell>z}1/(\ell\log\ell)\ll1/\log z$ by partial summation and $\pi(x)\ll x/\log x$. The logarithm of the product is thus $O(1/(\delta\log(1/\delta)))$ as $\delta\to0$. Applying the moment bound at the stated threshold and taking $\delta=(L\log L)^{-1/2}$ proves the estimate, since each $n$ accounts for at most two indices. [Prime number theorem estimates](https://arxiv.org/abs/2204.01980)

An independent sieve through triangular index one million found 999,994 missed upper crossings and five hits for $2\le t\le10^6$. Only 506 targets had radical below their crossing prime. None of the misses was invisible to all prime factors, including among those 506 targets. The sieve computes radicals from scratch and evaluates the actual prime prefixes. [Direct verifier](radical_check.py) · [Exact short witnesses for the 19 missed lower targets](README.md)

## A prescribed factor can require a long search

Fix any $d\ge2$ and put $r=\lfloor d/2\rfloor$. There are arbitrarily large genuine prime crossings of triangular targets at which $d\mid t/\gcd(2,t)$, the prime prefix misses the target modulo $d$, and the nearest prefix divisible by $d$ lies exactly $r$ rank steps from the crossing.

Indeed choose $d+2r+1$ successive primes all congruent to 1 modulo $2d$. Leave the first $r$ and last $r+1$ prefixes aside. The central $d$ prime prefixes take all residues modulo $d$. Pick a central prime $p_j$ with $S_j\equiv r\bmod d$. For $-r\le k\le r+1$ we then have $S_{j+k}\equiv r+k\bmod d$. The first zero looking backwards occurs at distance $r$, and the first looking forwards occurs at distance $d-r$. The triangular indices whose first upper crossing occurs at this $p_j$ form a consecutive interval of length $(1+o(1))\sqrt{\log p_j}$, since $S_j\sim p_j^2/(2\log p_j)$ and $S_j-S_{j-1}=p_j$. For a sufficiently large run this interval contains a multiple $t$ of $2d$. Then $d\mid t/\gcd(2,t)$ and $S_j\not\equiv T(t)\bmod d$, as required.

Thus the growing-distance obstruction already occurs for genuine prime streams and genuine triangular targets. It applies to the chosen factor. Another target factor can provide a closer witness, and the construction imposes no equality with the nonprime prefix.

## A triangular target whose closest witness lies 997,772 ranks away

Take $t=999958$ and $Y=T(t)=499958500861$. Its two coprime factors are the primes 499979 and 999959. The first upper crossing occurs at prime 3826517, of rank 271763, where the prefix is 499960356780. Among **all** positive-rank prime prefixes and both target factors, the nearest witness is 997772 steps forwards. The prime there is 19982251, and its prefix 12251147430196 is divisible by 499979. The prefix of rank zero is excluded because it has no last prime, as in the conjecture.

The verifier first constructs an Eratosthenes sieve and checks every positive rank within the reported radius. Its independent mode streams all primes through 19982251 from primesieve, searches both factors again, and cross-checks the endpoint sums and ranks using two prime-sum and two prime-count algorithms. The lower sums bracket $Y$ strictly, with $C(1039664)=499958141657$ and $C(1039665)=499959181322$. This example shows why a radius of 52 for genuine lower coincidences needs an argument using their lower equality. [Reproducible calculation](radius_control.py)
