# Two distinct large prime factors at actual triangular prefixes

Suppose $B\ge4$ is a nonprime and its nonprime prefix is triangular, $C(B)=T(t)$. Put

$$
g=\gcd(B+t+1,B-t),\qquad m=(B+t+1)/g,\qquad n=(B-t)/g.
$$

**At least two of $m,n,m-n,m+n$ have a prime divisor greater than 5.** The four integers are pairwise coprime, so these prime divisors are distinct. This applies to the lower side of every positive triple in the original question. At 28 the four numbers are $17,2,15,19$. The additional prime-prefix equality is still needed to distinguish 28 from the other lower coincidences. [Original problem](https://mathoverflow.net/questions/212985)

## Why a large ratio precludes three smooth factors

The two unnormalized factors have opposite parity, and $t<B$ since $P(B)>0$. Thus $m>n>0$ are coprime and of opposite parity. Any three of the four forms satisfy one of the primitive equations with summands and sum

$$
(n,m-n,m),\quad(m,n,m+n),\quad(m-n,2n,m+n),\quad(m-n,m+n,2m).
$$

In the last two equations the oddness of $m-n$ and the coprimality of $m,n$ give coprime summands. If any three forms are 5-smooth, the corresponding equation is among the 17 primitive 5-smooth sums in the table of von Känel and Matschke. Inverting all four substitutions, with both orders where relevant, gives 37 different pairs. The maximum $m/n$ is 80, attained at $(80,1)$. [Seventeen source triples](https://bmatschke.github.io/solving-classical-diophantine-equations/s-unit-equation/solutions_2_3_5.txt) · [Reconstruction](three_smooth_forms.py) · [Counts, extremes and lists](three_smooth_forms.json)

The identity $2P(B)=(B-t)(B+t+1)$ gives

$$
\frac{8P(B)}{(2B+1)^2}=\frac{4mn}{(m+n)^2}.
$$

The expression $4R/(R+1)^2$ decreases for $R>1$. For $B\ge1{,}500{,}000{,}000$, $w=\log B>21.1$. Axler's upper bound gives

$$
\frac{8P(B)}{(2B+1)^2}<\frac{2P(B)}{B^2}<
\frac1w+\frac1{2w^2}+\frac1{2w^3}+\frac{53}{40w^4}
<\frac{320}{6561}=\frac{4\cdot80}{81^2}.
$$

Hence $m/n>80$ throughout this range. A separate one-worker segmented sieve checked all 1,425,273,471 genuine nonprime cutoffs from 4 through 1.5 billion. It found 18 triangular values. At $B=9$ and $B=34$ exactly two forms were 5-smooth. At the other 16 cutoffs none were. All 18 values agree with the prior lower-pair inventory. Deléglise–Rivat independently reproduced the boundary prime sum 54,569,260,920,066,583. [Axler, Theorem 1.1](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf) · [Sieve](check_lower_forms.go) · [All finite cases](lower_forms.json) · [Prior inventory](../cobertura_36t.json)

In particular, at least two distinct primes greater than 5 divide $P(B)(2t+1)(2B+1)$. If both normalized centers $(2t+1)/g$ and $(2B+1)/g$ are 5-smooth, the two primes divide $m$ and $n$ separately, so both divide the actual lower prime sum $P(B)$.

## Growth of two separate prime factors

For any coprime positive $m>n$ of opposite parity, order the four largest prime divisors of $m,n,m-n,m+n$, counting the largest prime divisor of 1 as 1. Let $Q_2$ be the second largest. As $m\to\infty$,

$$
Q_2\ \ge\ (3-o(1))\log\log m .
$$

To prove this, leave out a form with the largest prime divisor. The corresponding primitive equation above has largest entry at least $m$, and all its prime divisors are at most $\max(2,Q_2)$. The unconditional smoothness bound for coprime sums of Lagarias and Soundararajan, Theorem 2.2, now gives the inequality. For each fixed $\epsilon>0$, only finitely many primitive sums have largest prime divisor below $(3-\epsilon)\log\log H$, where $H$ is the largest entry. The four substitutions have finite fibers, so the exceptional sums cannot persist as $m$ grows. [Lagarias and Soundararajan, Theorem 2.2](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.757.pdf)

This bound applies to both types of triangular prefix separately. For a nonprime prefix $C(B)=T(t)$ the prime number theorem and partial summation give $P(B)\sim B^2/(2\log B)$, so $t\sim B$, $B-t\sim B/(2\log B)$ and $m/n\sim4\log B$. Thus $m$ is at least a constant times $\log B$. For a prime prefix $P(p)=T(t)$ use $(m,n)=(p+t+1,p-t)/\gcd(p+t+1,p-t)$. Here $t\sim p/\sqrt{\log p}$, and $(m-n)/m\sim2/\sqrt{\log p}$. Since $m-n\ge1$, $m$ is at least a constant times $\sqrt{\log p}$. In either case

$$
Q_2\ \ge\ (3-o(1))\log\log\log x
$$

along any unbounded sequence of the corresponding genuine coincidences, with $x=B$ or $x=p$. The two primes are distinct within each set of four forms. The argument gives no upper bound on $x$ when the factors grow. [Prime-sum asymptotic, equation (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

## Reproduction

The finite scan starts from 1 and needs only Go. Supplying the archive asks it to compare the complete set of hits after the scan. Supplying `-primesum PATH` also checks the final prime mass. The 37 primitive possibilities can be reconstructed from the authors' S-unit table with the Python command below. The Lean file proves the algebra that turns a strict bound on $8P(B)/(2B+1)^2$ into the bound $m/n>80$. The published S-unit table and the analytic estimates are separate inputs to the mathematical proof. [Algebra in Lean](OrdinaryFormRatio.lean) · [Axiom audit](OrdinaryFormRatio.log)

```powershell
go run work/prime-nonprime-nov29/check_lower_forms.go -archive outputs/cobertura_36t.json -out work/prime-nonprime-nov29/lower_forms.json
python -B work/prime-nonprime-nov29/three_smooth_forms.py work/sunit-53.txt work/prime-nonprime-nov29/three_smooth_forms.json
& ./work/prime-nonprime-nov29/build.ps1
```
