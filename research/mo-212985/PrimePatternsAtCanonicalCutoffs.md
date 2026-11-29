# What exact local prime patterns determine at the three cutoffs

Let \(p\in[X,2X)\) be prime, let \(Y=P(p)\) be the sum of the primes through \(p\), and let \(B,A\) be the first cutoffs at which the nonprime sum \(C\) and triangular sum \(T\) reach \(Y\). Their excesses are \(e_C=C(B)-Y\) and \(e_T=T(A)-Y\). A triple intersection occurs exactly when both excesses vanish.

Fix an integer radius \(H=o(\log X\log\log X)\). At each of \(p,B,A\), record whether every integer at every offset from \(-H\) to \(H\) is prime. For each choice of a positive integer \(m\le X^\gamma\), also record both excesses modulo \(m\), where \(0\le\gamma<1/6\) is fixed. The bound below is uniform in this choice. The exceptional centers may depend on \(m\).

For every fixed \(0<\varepsilon<1/3-2\gamma\), all but \(O(X^{1-\varepsilon+o(1)})\) of these prime centers belong to a family of at least \(\lfloor X^{1/3-2\gamma-\varepsilon}\rfloor\) centers with their exact record. All nonprime excesses in this family are distinct, and all triangular excesses are distinct. The windows belonging to different members can be taken disjoint. The same exception bound holds when starting from any subset of the prime centers and requiring all family members to lie in that subset.

For example, for any fixed \(M>0\) there are \(\gg_M X/(\log X)^{2M+1}\) centers with both excesses positive and at most \(2X/(\log X)^{M+1/2}\), by the shrinking rectangle at triangular pivots. Applying the preceding assertion to that set gives the same families among genuine near coincidences. The result allows any isolated zero to belong to an exceptional record. A nonzero excess can also share a record with a zero. [Positive near coincidences](DiscrepancyAtTriangularIndices.md)

## Counting the patterns and the level sets

Put \(W=2H+1\) and initially assume \(W\) grows. At a given cutoff \(x\), fix \(x\) modulo the product of primes through \(z=W^{1/4}\). This costs \(\exp(O(z))\) possible residues. A prime in the window must be coprime to this product, since all three cutoffs are much greater than \(W\). The surviving offsets omit one residue class modulo each prime through \(z\). The upper large sieve bounds their count by
\[
 \frac{W+z^2}{\sum_{d\le z}\mu^2(d)/\varphi(d)}
 \ll W/\log W .
\]
Indeed the denominator dominates \(\sum_{d\le z}\mu^2(d)/d\gg\log z\). Each subset of the surviving positions gives at most one word. The number of triples of words is therefore \(\exp(O(W^{1/4}+W/\log W))=X^{o(1)}\). Bounded \(W\) has only a constant number of words. Recording the two residues gives at most \(X^{2\gamma+o(1)}\) possibilities. [Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem 25.16](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=282)

Each single level set \(e_C=c\) or \(e_T=c\) contains \(O(X^{2/3}(\log X)^{-5/6})\) centers, uniformly in the integer \(c\). This follows by running the two-sequence secant count on that level set. For \(e_C=c\) the canonical lower cutoff is exactly the same throughout the original mesh proof. Between any two centers of the level set the target increment equals the prime-sum increment because \(c\) cancels. For \(e_T=c\) the same increment equality holds. At its endpoints \(A+1/2=\sqrt{2P(p)+2c+1/4}\) differs from the original real center \(\sqrt{2P(p)+1/4}\) by \(O(1)\), since \(0\le c<A\). The induced error in the secant slope is \(O((\log X)/X)\). It fits the tolerance in the small-gap count and is smaller than \(h/(X\sqrt{\log X})\) in the critical range of gap lengths \(h\ge X^{0.321}\). All mesh and irregular-cell estimates depend only on the original sums and cutoffs. [Full secant bounds, equations (4) and (5)](TwoSequenceLogarithmicSaving.md)

All three cutoff coordinates grow strictly with prime rank on a sufficiently large octave. Indeed \(A,B\asymp X/\sqrt{\log X}\), while each new prime summand exceeds either cutoff's step size. Thus any selected center excludes only \(O(W)\) others by intersection of any window with any of its three windows, even when comparing different cutoff types. It also excludes \(O(X^{2/3})\) centers that repeat either excess. Greedily extend a family, starting from any prescribed member of its record. If this stops before the required family size, the record contains \(O(X^{1-2\gamma-\varepsilon})\) members of the chosen subset. Summing over records proves the stated bound.

## A sharp radius for the pattern of 28

At \(Y=28\) the three cutoffs \((p,B,A)\) are \((11,9,7)\). At radius three the prime offsets are respectively \(\{0,2\}\), \(\{-2,2\}\), and \(\{-2,0\}\). The same three complete patterns occur at \((1038251,296751,284233)\). There the actual sums are
\[
 P(p)=40394296246,\qquad C(B)=40394322343,\qquad T(A)=40394341261.
\]
Both excesses, \(26097\) and \(45015\), are positive multiples of three, so their residues modulo three also agree with the exact hit. Subtracting \(B\) or \(A\) from the corresponding larger sum verifies minimality of the cutoffs. A direct sieve checks the complete patterns and finds this as the first later positive-excess match modulo three. Deléglise–Rivat and Lagarias–Miller–Odlyzko independently give \(P(1038251)=40394296246\) and \(P(296751)=3636404033\). [Finite verifier](check_local_words_at_28.py)

At radius four the triangular cutoff's pattern already identifies the known hit uniquely. It requires the three integers \(A-4,A-2,A\) to be prime. One is divisible by three, so \(A>7\) is impossible, while \(A<7\) cannot give three positive primes in these positions. At \(A=7\) the upper prime sum must lie in \((21,28]\), and the only one there is 28. The radius-four conclusion classifies copies of this particular pattern. A second triple could have a different pattern.

Lean verifies the three exact sums and both strict predecessor brackets, all 21 matching primality decisions, the positive excesses and their residues, and the implication from the three radius-four primes to \(p=11\) and \(P(p)=28\). The two large prime sums use the previously certified finite table. [Lean statements](PatternsAtTwentyEight.lean) · [Fresh-import audit](PatternsAtTwentyEightCheck.log) · [Table construction](fourth_upper_reproduction.md)
