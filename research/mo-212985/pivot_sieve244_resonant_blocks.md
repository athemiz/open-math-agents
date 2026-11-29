# Exact empty blocks from one lower prime-sum checkpoint

Let \(P(x)\) be the prime prefix sum, \(T(t)=t(t+1)/2\), and \(C(x)=T(x)-P(x)\), with 1 among the nonprime terms. The following holds unconditionally. There is an absolute \(c>0\) such that every sufficiently large dyadic interval \([X,2X]\) contains an interval of at least \(c\sqrt X\) consecutive physical lower cutoffs \(b\) having

\[
 \min_{t\ge0,\ t\text{ integer}} |C(b)-T(t)|\gg X/\log X.             \tag{1}
\]

The interval can be certified from one exact prime sum at a nearby even anchor, without processing the primes or nonprimes in the interval. Consequently the canonical triangular pivots with lower cutoff in these intervals form a genuinely infinite excluded class. When the two gap observations of the preceding pivot test hold, their actual tail sum in \((B,p]\) fails the growing congruence modulo \(B\), by the exact converse and the nonzero lower excess. This application imposes no divisibility hypothesis on the tail. [Two-gap converse](pivot_sieve244_exact.md)

## An exact bound for a block in nonprime rank

Fix a nonprime anchor \(B_0\ge4\) with known \(P(B_0)\). Use the nonnegative triangular inverse \(\rho_0=T^{-1}(C(B_0))\), put \(d_0=\rho_0+1/2\), and define \(\lambda=B_0/d_0\). Let \(B_r\) be the \(r\)-th nonprime after \(B_0\), with \(B_0\) itself corresponding to \(r=0\), and write \(\rho_r=T^{-1}(C(B_r))\). Consecutive nonprimes are at most two apart beyond this anchor, so \(B_r\le B_0+2r\). The exact expansion in the adjusted lower count is

\[
 C(B_r)-C(B_0)=rB_0+T(r)+M_r,
\]

where \(M_r\) is the number of pairs in \((B_0,B_r]\) with a prime before a nonprime. The \(j\)-th lower term is \(B_0+j\) plus the number of primes skipped before it. Hence if \(Q_R\) is any bound for the number of primes before the \(R\)-th lower term, then \(M_r\le rQ_R\) for \(r\le R\). The exact triangular difference for the model is

\[
 T(\rho_0+\lambda r)-T(\rho_0)=rB_0+\tfrac12\lambda^2 r^2.
\]

Both inverse indices in the comparison are at least \(\rho_0\), so subtraction and division by the triangular mean give

\[
 |\rho_r-(\rho_0+\lambda r)|
 \le \frac{r/2+\tfrac12r^2|1-\lambda^2|+r Q_R}{d_0}.              \tag{2}
\]

One may always take \(Q_R=R\). For \(R\ge1\), Brun–Titchmarsh additionally gives \(Q_R\le4R/\log(2R)\) using the entire raw interval \((B_0,B_0+2R]\). For integer arithmetic an upper bound for the count in that raw interval is \(\lceil8R/\lfloor\log_2(2R)\rfloor\rceil\). In (2) one can use the minimum of this bound and \(R\), since the bound counts only up to \(B_R\). To translate an interval of lower ranks back to raw indices without computing the cutoffs, use the raw-interval bound itself. [Montgomery and Vaughan, The large sieve, equation (1.12)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

## Locating an anchor with nearly rational slope

For any even \(b\ge4\), put \(\lambda(b)=b/\sqrt{2C(b)+1/4}\). Uniformly as \(b\to\infty\), the prime-sum asymptotic gives

\[
 \lambda(b)=1+\frac1{2L}+\frac5{8L^2}+O(L^{-3}),\qquad L=\log b.       \tag{3}
\]

Indeed, \(2P(b)/b^2=L^{-1}+(2L^2)^{-1}+O(L^{-3})\) by partial summation of the prime number theorem with its classical remainder. Substitute this in \((2C(b)+1/4)/b^2=1+b^{-1}+(4b^2)^{-1}-2P(b)/b^2\) and expand the inverse square root. The term \(5/8\) is \(1/4+3/8\). Two consecutive even arguments change \(\lambda\) by only \(O(1/b)\), since the exact increment of \(C\) is between zero and \(2b+3\) and the denominator of \(\lambda\) is asymptotic to \(b\). This step estimate does not assume monotonicity. [Axler, prime-sum inputs and prime number theorem, equations (1.2)–(1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Fix \(K=100\). For each sufficiently large integer \(m\), bracket the equation

\[
 \lambda(b)=1+1/m+K/(m\sqrt b)                                      \tag{4}
\]

between even indices nearest \(e^{m/2+1}\) and \(e^{m/2+2}\). At \(L=m/2+c\) for \(1\le c\le2\), the left side minus \(1+1/m\) is \((5/2-2c)/m^2+O(m^{-3})\). The further subtraction \(K/(m\sqrt b)\) is negligible. Thus the signs are opposite. This brackets a discrete sign transition between adjacent even indices, so one can choose an actual even \(B_m=B_0\) with

\[
 \lambda(B_0)=1+\frac1m+\frac K{m\sqrt{B_0}}+O(B_0^{-1}),\qquad
 \log B_m=m/2+5/4+O(m^{-1}).                                      \tag{5}
\]

The latter follows by inserting the first bound in (3) on the indicated bracket. The bracket can be refined by bisection of signs, keeping opposite signs at the ends, with no monotonicity hypothesis. Each sign needs just the true \(P(b)\) and integer arithmetic. Explicitly, if \(D=8C(b)+1\), the sign is nonnegative exactly when

\[
 F=4m^2b^3-D((m+1)^2b+K^2)\ge0,
 \qquad F^2\ge4D^2(m+1)^2K^2b.
\]

This follows by squaring \(2mb/\sqrt D\ge m+1+K/\sqrt b\) and then isolating the remaining nonnegative radical.

## A full empty interval with a distance margin

Take \(R=\lfloor2\sqrt{B_0}/K\rfloor\). Formula (2) and (5) give, uniformly for \(0\le r\le R\),

\[
 m\rho_r=m\rho_0+(m+1)r+Kr/\sqrt{B_0}\ +\ E_r,
 \qquad |E_r|\le (68+o(1))/K^2+o(1).                              \tag{6}
\]

Here the slope-rounding error contributes \(O(mR/B_0)=o(1)\). In the right side of (2), multiplication by \(m\) makes the linear term \(o(1)\), the quadratic term at most \((1+o(1))R^2/B_0\), and the prime-pair term at most \((16+o(1))R^2/B_0\). These constants use \(m\sim2\log B_0\), \(m|1-\lambda^2|\sim2\), \(d_0\sim B_0\), and \(\log(2R)\sim(\log B_0)/2\). Since \(R^2/B_0\le4/K^2\), this proves (6).

The grid \(Kr/\sqrt{B_0}\) traverses a full unit in the first \(\lceil\sqrt{B_0}/K\rceil\) samples and has spacing \(o(1)\). Choose \(r_*\) there so that the fractional part of \(m\rho_0+Kr_*/\sqrt{B_0}\) is \(1/2+o(1)\). For the next \(H=\lfloor\sqrt{B_0}/(8K)\rfloor\) lower ranks, the ideal phase increases by at most \(1/8\). All these ranks remain within the bound \(R\). With \(K=100\), (6) gives \(\|m\rho_r\|\ge1/4\) throughout \(r_*\le r\le r_*+H\).

For a completely physical interval, let \(Q\) be the integer raw-interval prime bound after (2). For all sufficiently large anchors, \(Q=o(H)\), and every integer in

\[
 [B_0+r_*+Q,\ B_0+r_*+H]                                            \tag{7}
\]

has actual lower rank relative to \(B_0\) between \(r_*\) and \(r_*+H\). Indeed this rank is its raw advance minus the number of actual primes passed. This proof includes indices that are themselves prime, where the lower sum stays constant. For every integer \(t\ge0\), the phase separation gives \(|\rho-t|\ge1/(4m)\); multiplication by the triangular mean, at least \(\rho/2\), proves (1). The interval length is \(\gg\sqrt{B_0}\). Finally (5) gives \(B_{m+1}/B_m\to e^{1/2}<2\). In every sufficiently large octave one can start with an anchor \(B_m\in[X,(e^{1/2}+o(1))X]\), and its displacement \(O(\sqrt{B_m})\) in (7) leaves the full interval inside the octave. Thus the theorem describes genuine intervals in every large dyadic band, rather than a classification conditional on a rare divisibility property.

For canonical pivots whose lower cutoff is in (7), their lower excess is at least a constant times \(B/\log B\). There are \(\gg\sqrt{B_0}\) distinct such pivots in each block by monotonicity and the size of the nonprime increments. For any of these pivots satisfying the two observed gaps, \(E_C+E_P\) is a positive integer in \([1,B-1]\), so the tail residue modulo the actual \(B\) is excluded. The theorem gives no exclusion in all windows outside this class.

## Exact finite filter that retains possible counterexamples

The estimate (2) also gives an exact filter for arbitrary finite windows given a true start sum. Every possible hit in the next \(R\) lower ranks must have \(\|\rho_0+\lambda r\|\le\epsilon\), where \(\epsilon\) is the right hand side of (2) with \(r=R\). Compute integer floors of \(Q_0\rho_0,Q_0\lambda\) for \(Q_0=B_0^4\), using just integer square roots. Enlarge the radius by \((R+1)/Q_0\), and use rational upper bounds for \(\epsilon\) obtained by taking endpoint values in the expression for \(|1-\lambda^2|\) and a lower bound for \(d_0\). This turns the necessary near-integer test into a union of two endpoint residue intervals for a single arithmetic progression modulo \(Q_0\).

For such a progression \(Ar+C\), the number of residues less than \(u\) for \(0\le r<n\) is

\[
 n+\sum_{r<n}\left\lfloor\frac{Ar+C}{Q_0}\right\rfloor
  -\sum_{r<n}\left\lfloor\frac{Ar+C+Q_0-u}{Q_0}\right\rfloor.
\]

Each floor sum takes \(O(\log Q_0)\) Euclidean divisions. Counting prefixes and binary searching the positions of surviving residues then enumerates the \(k\) candidates in \(O((k+1)\log(R+1)\log Q_0)\) arithmetic operations, independently of unlisted primes and cutoffs. There is also a cheaper option if many residues survive. Remove the integral advance \(r\), enumerate the integer levels met by the remaining progression of rate \(\lambda-1\asymp1/\log B_0\), and solve the interval of admissible ranks at each level by two divisions. When \(R\) is on the square-root scale with a sufficiently small constant, the tube radius is smaller than half of \(\lambda-1\), by (2) and (3). At most one candidate lands near any given integer level. In that regime the candidate count and the direct generation work are \(O(R/\log B_0+1)\), in arithmetic operations on integers of logarithmic bit length. When there are no candidates, only polylogarithmic work is required in addition to the anchor. This covers, in particular, the resonant subblocks above when applying (2) to the entire ranks of the original nearby anchor and then restricting the rank interval to the certified phase block. The explicit logarithm rounding in the integer code takes \((8\log 2+o(1))R/\log(2R)\) in place of \(4R/\log(2R)\), still giving phase error at most \((100+o(1))/K^2\) in (6).

The prototype takes exact \(P,\pi\) oracles. It inverts \(b-\pi(b)\) only at surviving ranks and checks \(8C(b)+1\) by integer square root. At an actual triangular lower prefix it inverts \(P\) by bisection and checks equality. This gives a complete counterexample search in any supplied finite window, with output-sensitive candidate generation. Its end-to-end runtime includes the exact oracles and is not claimed to be uniformly sublinear in the window width. One can locate and certify the special empty blocks with \(O(\log B)\) evaluations of \(P\); each evaluation has a theoretical \(\widetilde O(\sqrt B)\) bound, or an existing exact checkpoint can be reused. None of these qualified bounds establishes a faster sweep of an unrestricted frontier. [Exact prime-sum algorithm, Hirsch, Kessler and Mendlovic, Corollary 1](https://arxiv.org/pdf/2212.09857)

The local literature uses exact lower interpolation between two endpoints to constrain the middle of an already anchored chord. The lower-factor certificates enumerate the true gaps of successive primes and factor the corresponding constant sums. This filter uses one arbitrary nonprime anchor and derives a modular list of rank positions without enumerating either actual gaps or actual interior primes. [Lower chord tests](ShortSpansForTriangularNonprimePrefixes.md), [Lower-factor certificate](LowerFactorCertificate.md)

The independent controls recover the genuine hit \((t,B,p)=(7,9,11)\). With the documented \(P(36\cdot10^{12})\) as anchor, there are no candidates within the first 10,000 relative ranks, which covers the first 10,000 physical cuts. For the first 20,000 relative ranks the only candidate is 12,800. The exact segmented-sieve control places it at \(B=36{,}000{,}000{,}013{,}243\), where the discriminant exceeds its floor square by 141,635,325,472,525. The sieve independently checked all the first 20,000 physical cuts. This interval is already in earlier coverage and was used only as a control. [Anchor](cobertura_36t.json), [Prototype](pivot_sieve244_tube.py), [Executed controls](pivot_sieve244_tube_controls.py)
