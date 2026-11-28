# Four rational squares in the prime-prefix problem

Let \(Y=P(p)\) be the sum of primes through the prime \(p\). Let \(B\) be the first integer with \(C(B)\geq Y\), where \(C(B)=T(B)-P(B)\) and \(T(n)=n(n+1)/2\). Write \(U=P(B)\). At a common value the four numbers

\[
1,\qquad 1+8Y,\qquad 1+8(Y+U),\qquad 1+4p(p+1)
\]

are odd integer squares, with roots of absolute value \(1,2t+1,2B+1,2p+1\). The following test asks whether four given offsets can simultaneously become rational squares after translation. It applies without a size bound. The computational examples below concern specific prime prefixes.

## Six square classes shared by four triples

Write \(o_0<o_1<o_2<o_3\) for distinct offsets divisible by eight. Suppose \(z+o_i=r_i^2\) for four rational roots which are units at 2. Choose their signs so that \(r_i\equiv1\bmod4\). They have a common odd reduced denominator \(D>0\). Indeed, if a prime divides any denominator, all four squares have the same negative valuation because their differences are integers. Set \(n_i=D r_i\) and

\[
w_{ij}=(n_i+n_j)/2,\qquad e_{ij}=\operatorname{sf}(w_{ij}).
\]

Here \(\operatorname{sf}\) is the signed squarefree part. Each \(w_{ij}\) is a nonzero odd integer. Every prime in \(e_{ij}\) divides \((o_j-o_i)/4\). To see this, multiply \(w_{ij}\) by \((n_j-n_i)/2\). The result is \(D^2(o_j-o_i)/4\). If an odd prime divides \(D\), it cannot divide both factors because it does not divide \(n_i\). Outside the indicated difference its valuation in \(w_{ij}\) is therefore even. For a fixed \(j\), the signs of all \(e_{ij}\) with \(i<j\) agree since \(|n_j|>|n_i|\).

For \(i<j<k\), let \(a=(o_j-o_i)/4\) and \(b=(o_k-o_i)/4\). Put \(s_{ij}=w_{ij}/D\) and \(x=s_{ij}s_{ik}\). Then

\[
x+a=s_{ij}s_{jk},\qquad x+b=s_{ik}s_{jk},\qquad
x(x+a)(x+b)=(s_{ij}s_{ik}s_{jk})^2.
\]

The square classes of these three factors are \(d=e_{ij}e_{ik}\), \(e=e_{ij}e_{jk}\), and \(f=e_{ik}e_{jk}\), interpreted modulo squares. The same six edge labels enter all four triples. These identities, their converse by duplication and the prime anchor are checked in [Lean](DescidaDosQuatroQuadrados.lean).

At 2, the three factors are units. Their odd unit residues satisfy \(e=d+a,\ f=d+b,\ def=1\bmod8\). Since every odd square is 1 modulo 8, this fixes

\[
d\equiv (1+ab)/(1-a-b)\pmod 8.
\]

The denominator is odd. The two multiplicative characters on odd residues given by reduction modulo 4 and the quadratic character of 2 express these requirements as four binary linear equations.

At an odd prime \(\ell\mid ab(b-a)\), encode a nonzero rational number by its valuation parity and the quadratic character of its unit part. The certificate enumerates permitted local classes of \(x,x+a,x+b\). Negative valuation gives three equal classes whose product is a square, hence all are trivial. For integral \(x\), partition by successive digits around the three roots \(0,-a,-b\). Once a digit separates \(x\) from a root, the valuation and the character for that difference are fixed. If only one possible root remains, the square-product condition determines its class. In a digit avoiding all remaining roots, equal root digits give equal characters. For primes greater than 100, the code allows every choice of characters for the distinct root digits. This can retain extra candidates and preserves every solution. The recursion terminates because the three roots are distinct.

Each linear functional vanishing on all retained local class pairs gives a necessary binary equation. A column represents the sign of an edge label or the presence of an odd prime in it. Valuation parity and quadratic characters are additive on these columns. A contradiction certificate lists equations whose exclusive-or has zero left side and right side one. Once the six integer differences have been factored, the linear system has \(6+\sum_{i<j}\omega_{\rm odd}((o_j-o_i)/4)\) columns.

## Fixing the prime endpoint

For the original translate \(z=1\), choose the root 1 at offset 0. At offset \(4p(p+1)\) the root congruent to 1 modulo 4 is \(-(2p+1)\) for odd \(p\). Their half-sum equals \(-p\). This fixes an entire edge label, including its large prime factor. The column test called **prime anchor** adds only this requirement.

The optional **integer centers** test also fixes the residues \(e_{ij}\equiv1-(o_i+o_j)/4\bmod8\). Indeed \(\alpha_i=(1+r_i)/2\) is odd and \(\alpha_i(\alpha_i-1)=o_i/4\), so \(\alpha_i\equiv1-o_i/4\bmod8\) and \(w_{ij}=\alpha_i+\alpha_j-1\). If one endpoint of an edge is a known root coprime to an odd prime, that prime cannot divide both half-sum and half-difference. It can enter the edge class only when it occurs to odd exponent in the quarter-difference.

## Exact examples

For \(p=967\), \(P(967)=C(414)=71\,208\), and the four offsets are \(0,569664,687240,3744224\). **Each of the four possible triples admits rational unit square roots after translation. No one translation with this unit condition works for all four.** The data contain explicit fractions for each separate triple. For the joint obstruction, eight binary equations from the real signs and the places 2 and 23 sum to \(0=1\). No terminal anchor is needed. At every odd prime \(\ell\), all four have local rational square translates by taking \(z=\ell^{-2m}\) for large \(m\). At 2 take \(z=1\). A [direct proof using three factorizations](ThreeEdgeCharacters.md) also gives an infinite family with distinct spacing ratios.

For the six triangular prime-prefix examples tested here, the unrestricted translation system rules out \(p=5,1327,8539,1207429\). At \(p=767241479\) the system becomes inconsistent on fixing the edge \(-p\). The solution \(p=11,\ Y=28\) survives, with signed roots \(1,-15,-19,-23\). At \(p=1327\) one of the excluded triples even has an elliptic curve of rank one. The kernel-checked theorem rules out three rational unit square roots for every starting translate. [Complete Lean proof](CasoEliptico1327.lean) · [Proof using 2 and 5 and independent rank calculation](auditoria_eliptica_1327.md).

The contradiction at \(p=967\) rules out every rational 2-unit translate for its quadruple of spacings. Multiplying all its spacings by the square of any rational 2-unit preserves that conclusion by rescaling the roots. This describes spacings, without an assertion about how often actual prime prefixes take those shapes.

At \(p=832747\), the strongest of the three linear systems is consistent and all four target values are squares modulo \(p\). The exact sums give \(C(240309)-P(p)=28064\). This false positive exhibits the remaining gap in the criterion. The unrestricted uniqueness of 28 remains open.

## Reproduction

Run from this directory with Python 3.10 or later.

~~~text
python verify_square_translates.py
python verify_square_translates.py --primesum PATH_TO_PRIMESUM_1_8
~~~

The verifier rebuilds the systems at ten endpoints, checks every displayed parity contradiction and squares the four sets of rational witnesses at \(p=967\). It also substitutes 80 constructed rational solutions into every equation. The optional command independently recomputes each listed prime sum and both sides of the canonical nonprime crossing with the Lagarias–Miller–Odlyzko and Deléglise–Rivat algorithms. The [certificates](square_translate_certificates.json) and [linear system](square_translate_sieve.py) use only standard Python. The arithmetic identities in the Lean module compile with Mathlib 4.33.1. The full Python enumeration is a separate exact computation.

At 967 the single Lean theorem \(\texttt{every_triple_but_not_four}\) proves both assertions. Each of the four triples has its own rational translate with three roots of valuation zero at 2. No rational translate admits all four roots with that valuation. The nonexistence proof allows denominators divisible by 23. [Four witnesses and the joint theorem](QuatroTriplasDoPrimo967.lean) · [Proof for all rational translates](CasoEliptico967.lean).
