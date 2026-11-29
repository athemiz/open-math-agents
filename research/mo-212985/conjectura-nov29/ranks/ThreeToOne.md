# Lean proves uniqueness with up to three times as many nonprime summands

Let \(i\) be the number of prime summands and \(j\) the number of positive nonprime summands, including 1. Among common values of the three original sums, **28 is the only one with \(j\le3i\)**. This holds at every height. The Lean theorem uses the filtered integer sums in the accepted statement. Its axiom report contains only \(\mathtt{propext}\), \(\mathtt{Classical.choice}\) and \(\mathtt{Quot.sound}\). [Formal theorem](ThreeToOne.lean) · [Accepted problem statement](https://github.com/lefttosolve2/open-math-agents/pull/12158)

## An upper bound for each prescribed ratio

The same proof supplies a finite upper bound on *all* common values of the prime and nonprime sums with \(j\le ri\). Triangularity is needed only in the last step to isolate 28. Write
\[
    I_r=(2\cdot4^{r^2+2}+1)(r^2+1+r),\qquad J_r=rI_r .
\]
Then \(i\le I_r,\ j\le J_r\), and the common value is at most \(J_r(J_r+1)\). These inequalities hold for every integer \(r\ge0\). The bound grows rapidly with \(r\). [Formal inequalities for the ranks](ChebyshevRanks.lean)

For the proof, write \(\pi_{<}(x)\) for the number of primes strictly below \(x\). For every nonnegative integer \(h\), Chebyshev's inequality \(\theta(x)\le x\log4\) gives
\[
         h\pi_{<}(x)\le x+h4^h .
\]
Indeed each prime at least \(4^h\) contributes at least \(h\log4\) to \(\theta(x)\), and fewer than or equal to \(4^h\) primes are smaller than \(4^h\). Lean uses Mathlib's proof of Chebyshev's inequality. [Prime count lemma](RankCountEnvelope.lean)

Let \(p_n,b_n\) denote the prime and positive nonprime of rank \(n\), counted from zero for this paragraph. Below \(p_n\) there are exactly \(n\) primes. Below \(b_n\) the integers partition into zero, the \(n\) positive nonprimes and the primes. Thus
\[
  hn\le p_n+h4^h,\qquad (h-1)b_n\le hn+h(4^h+1).
\]
Sum these inequalities over the \(i\) prime and \(j\) nonprime terms. When the two sums are equal, for every integer \(h\ge1\) one obtains
\[
   (h-1)i^2-j^2\le(2\cdot4^h+1)((h-1)i+j).
\]
Taking \(h=r^2+2\) gives \(i^2\le I_r i\) and hence the bound on the positive prime rank. The \(n\)-th positive nonprime, still indexed from zero, is at most \(2(n+1)\). Summing gives the stated mass bound.

At \(r=3\) this gives \(i\le109\,051\,917\), \(j\le327\,155\,751\), and a common sum of at most **107,030,885,739,529,752**. The existing Lean certificate proves uniqueness of 28 up to **210,306,232,365,867,099**, which covers that entire interval. At 28 the witness uses five prime summands and five nonprime summands. [Finite certificate used by Lean](../../excesso-zero-nov29/lean/Reproduction.md) · [Rank conversion for the official sums](EqualRanks.lean)

Two independent prime/nonprime scans also identify the other values in this ratio range before applying triangularity. They are 5, 71,208 and 74,139. A rank monotonicity argument extends the pairwise classification to ratios through approximately 4.299. [Full pairwise classification and replay](../encontros-3-para-1/README.md)

## Reproduction

With the earlier finite certificate and its imported objects built, run the following from the research directory using the same Lean toolchain and Mathlib checkout. The driver rebuilds four modules and checks their printed axiom reports.

~~~sh
python3 -B conjectura-nov29/ranks/replay_rank_proof.py --lean "$LEAN" --mathlib "$MATHLIB" --out "$BUILD"
~~~

[Rebuild script](replay_rank_proof.py) · [Earlier finite bound and build instructions](../../excesso-zero-nov29/lean/Reproduction.md)
