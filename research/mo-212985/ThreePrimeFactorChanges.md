# Preserving the Möbius and Liouville signs of every selected number

Let \(11/20<\alpha<1\), \(H=\lfloor x^\alpha\rfloor\), and fix a positive \(c\) satisfying
\[
 c<\min\{1/3,\ \alpha-1/2,\ (20\alpha-11)/18\}.
\]
Every sufficiently large center \(x\) admits each even \(O(x)\) shift of the left prefix sum in its radius-\(H\) window, with counts preserved on either side and total sum restored across the window. One may require **each added label to be the product of exactly three distinct primes greater than \(x^c\)**. Within each window every inserted integer may even have the same two designated prime factors. Hence all selected numbers, including the alterations, have Möbius and Liouville value \(-1\). Only \(O(1+x/H)\) labels in the window change. For example \(\alpha=17/30\) permits any \(c<1/54\). This construction also works in windows with exponent strictly between \(11/20\) and \(17/30\).

## Proof

For a large size parameter \(v\) and fixed \(\theta>11/20\) below 1, put \(L=v^\theta\). Every sufficiently large odd integer of size \(3v\), with the window centered at its own third, has at least \(L^{2-o(1)}\) ordered representations by three primes within \(O(L)\) of that center. This quantitative consequence follows from Matomäki, Maynard and Shao's Proposition 3.1 and their deduction of Theorem 2.1. They use a progression modulus \(W=\prod_{p\le0.1\log\log v}p=v^{o(1)}\), progression length \(\asymp L/W\), and nonnegative weights \(O(\log v)\) supported on primes. Dividing the convolution lower bound by the cube of this maximum weight in a single compatible triple of residue classes suffices. If \(F\) specified primes are forbidden, the number of representations using one of them or repeating a prime is \(O((F+1)L)\). Indeed fixing one summand leaves only \(O(L)\) choices for the second, and two equal summands similarly leave one free parameter. A representation by distinct fresh primes therefore exists whenever \(F=O(L^{1-\epsilon})\) for some fixed \(\epsilon>0\). [Matomäki, Maynard and Shao, Proposition 3.1 and proof of Theorem 2.1](https://arxiv.org/pdf/1610.02017#page=5)

Choose two distinct primes in \((x^c,4x^c]\) and let \(d\) be their product. All insertions will be \(d\) times a third prime. Split the desired shifts on either side into even chunks \(e\) of absolute value at most \(H/16\), using \(O(1+x/H)\) chunks in total. For a left chunk use reference point \(m=x-H/2\), and for a right chunk \(m=x+H/2\). Choose an odd multiple \(S\) of \(d\) with \(|S-3m|\le d\). The restriction on \(c\) gives \(d=o(H)\). Remove three genuine primes adding to \(S-e\), and insert \(d\) times three primes adding to \(S/d\). These operations give the required change \(e\). Both prescribed totals for the ternary representations are odd.

For the removed primes, choose a fixed exponent \(\theta_1\) strictly between \(\max(11/20,1-\alpha)\) and \(\alpha\). Their positions differ from \((S-e)/3\) by \(O(x^{\theta_1})=o(H)\). The number \(O(1+x/H)\) of earlier sources is smaller by a fixed power than their window length.

For the inserted cofactors, choose a fixed exponent \(\theta_2\) with
\[
 \max\!\left\{11/20,\frac{1-\alpha}{1-2c}\right\}
 <\theta_2<\frac{\alpha-2c}{1-2c}.
\]
The interval is nonempty by the two strict bounds \(c<\alpha-1/2\) and \(c<(20\alpha-11)/18\). Cofactors have size \(\asymp x^{1-2c}\), and their window length is \(\asymp x^{(1-2c)\theta_2}\). This exceeds the number of already used cofactors by a fixed power. Upon multiplication by \(d\) the error in each position is \(o(H)\). The cofactor exceeds both designated primes for large \(x\) since \(c<1/3\). Removing earlier choices, repeated summands and coincidences with either designated prime still leaves a representation. All positions stay on the correct side of \(x\), since \(|e|\le H/16\) and both representation radii after scaling are \(o(H)\). The left and right totals cancel. This proves the assertion.

## Consequences for the three prefix sums

The two-center construction applies to every sufficiently large triangular target, with only three-prime-factor insertions. There are also two one-center consequences:

* If \(Y=T(t)=P(p)\) already holds for genuine primes at a sufficiently large cutoff, choose a parity-compatible lower cutoff \(B\) and alter the lower window only. Every prime prefix beyond that window, including the prefix through \(p\), has its original count and value.
* If \(Y=T(t)=C(B)\) already holds for genuine nonprimes, choose a parity-compatible upper cutoff \(p\) and alter the upper window only. Every genuine label up through \(B\) stays in place.

The cutoff choices and separation follow from the same parity argument and prime number theorem as in the companion note. These implications apply whenever the indicated true pair exists. They do not require an infinitude of genuine triangular pairs. The common small factors in the constructions expose exactly how primality fails. [Choice of cutoffs and two-window argument](LocalPrimeLabelChanges.md)

Two finite examples attain the minimum of four changed labels for a single window with nonzero shift and conserved side counts. The checker independently enumerates both original sequences, factors all changes, and reruns both sums with the new labels.

| Genuine equality kept | Other cutoff | Other sum before edits | Replacements of primes by products of three primes |
|:---|---:|---:|:---|
| \(T(328777)=P(1207429)=54{,}047{,}322{,}253\) | \(B=343101\) | \(54{,}047{,}412{,}573\) | \(205529\to19\cdot23\cdot677,\quad449971\to19\cdot23\cdot823\) |
| \(T(29210)=C(30808)=426{,}626{,}655\) | \(p=96731\) | \(426{,}653{,}067\) | \(95021\to19\cdot23\cdot157,\quad97259\to19\cdot23\cdot283\) |

In each example the four changed labels keep the modified prime and complementary sums equal to the genuine triangular value at the displayed cutoffs. The conjecture still refers to the original primes. [Independent enumeration and verification](check_single_window_triples.py) · [Exact results](single_window_triples.json)
