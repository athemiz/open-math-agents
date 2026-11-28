# What the last prime contributes to a triangular prefix

Let \(P(p)\) be the sum of primes through a prime \(p\), and \(U=P(B)\) the prime sum through a prospective lower endpoint \(B\). Put \(Y=P(p)\). A coincidence requires \(8Y+1\) and \(8(Y+U)+1\) to be odd squares. Passing back **one actual prime step** gives
\[
 D_1=8P(p-1)+1,\qquad D_2=8(P(p-1)+U)+1 .
\]
Write \(D_i=d_i u_i^2\) with \(d_i\) squarefree. For each \(i\) a coincidence requires an integral solution of
\[
 x^2-d_i y^2=8p,\qquad y=u_i .
\]
Even after dropping the requirement \(y=u_i\), a genuine prime prefix can fail this test while the equation has solutions modulo every integer.

## The jump from 501 to 568

The previous prime before 67 is 61, with \(P(61)=501\) and \(P(67)=568\). Thus \(D_1=4009=19\cdot211\). The equation
\[
 x^2-4009y^2=536
\]
has **no integral solution**. The unit \(3799+60\sqrt{4009}\) has norm one. With \(x,y\ge0\), multiplication by its inverse replaces the two coordinates by \(3799x-4009\cdot60y\) and \(3799y-60x\), preserving the norm. If \(y\ge16\), the equation implies \(3798y<60x<3800y\): square both sides using \(4009y^2>4\cdot67(3799-1)\). Taking absolute values gives a new solution with smaller second coordinate. For each \(0\le y\le15\), \(4009y^2+536\) lies strictly between consecutive squares. This descent and the actual prime sums are verified in Lean. [Lean certificate](NormaDoSalto67.lean)

There are nevertheless solutions over \(\mathbf R\) and over every \(\mathbf Z_\ell\), hence modulo every positive integer. For \(\ell=19,211,67\), the respective pairs \((2,0),(89,0),(18,1)\) solve the equation modulo \(\ell\) and have nonzero derivative in \(x\). At 2 set \(y=1\); \(4545\equiv1\bmod8\) has a square root in \(\mathbf Z_2\). At any other odd prime, the sets of residues \(x^2\) and \(536+4009y^2\) each have \((\ell+1)/2\) members, so they meet. Such a solution has at least one nonzero partial derivative because \(\ell\nmid2\cdot536\cdot4009\), and lifts by Hensel's lemma. Here the variable \(y\) is free in the congruence tests; the original prefix fixes it at 1.

An alternative witness is the rational point \((1965/4,31/4)\), which gives a solution modulo every odd integer by inverting 4. Lifting the odd square root at 2 and applying the Chinese remainder theorem gives a separate Lean proof for **every** positive modulus. The final Lean theorem combines this with nonexistence over the integers. [Local and global theorem](Norma67EmTodoModulo.lean)

At all 19 recorded crossings \(T(t)=C(B)>28\), one of the two preceding discriminants has a prime \(q\ne p\) of valuation one with \((8p/q)=-1\), where \(p\) is the first prime reaching that crossing. This already rules out integral solubility for one of the two fields. In the first example \(T(29)=C(34)=435\), \(p=59\), \(P(p-1)=381\), \(D_1=3049\) is prime and \(8\cdot59\) is a nonsquare modulo 3049. The reproducible witnesses use the previously checked prefix brackets. [All 19 witnesses and independent checks](check_previous_jump_witnesses.py) · [Prefix brackets](cobertura_36t.json)

The obstruction also occurs in the other direction. For all eight published triangular prime sums above 28, let \(B\) be the first nonprime cutoff reaching the sum. Each \(D_2\) has a valuation-one prime divisor \(q\) at which \(8p\) is a nonsquare. In order of increasing triangular index the witnesses are 19, 5, 470864175217, 151, 151, 26701, 13 and 5. The verifier recomputes both prime sums for each of these eight cases when given the `--primesum` argument. The 19 lower crossings and these eight upper crossings give two finite sets of examples. [Verifier for both directions](check_previous_jump_witnesses.py) · [Published triangular prime sums](https://oeis.org/A066527/internal)

## The exact condition on the prime when the squarefree part is fixed

Fix a squarefree \(d>1,\ d\equiv1\bmod8\), and let \(p\nmid2d\) be prime. In \(K=\mathbf Q(\sqrt d)\) the two primes above 2 have inverse narrow ideal classes \(A,A^{-1}\). The equation \(x^2-dy^2=8p\) is integrally soluble **exactly when \(p\) splits in \(K\) and a prime over \(p\) has narrow ideal class \(A\) or \(A^{-1}\)**.

Indeed an integral solution gives a totally positive algebraic integer \(\alpha=(|x|+y\sqrt d)/2\) of norm \(2p\). Parity follows from the equation. The ideal it generates has exactly one prime over 2 and one over \(p\); an inert \(p\) is impossible. Conversely the ideal class criterion gives a totally positive generator of the product with norm \(2p\), hence the equation. Its integer coordinates \(x,y\) must be odd: if even, division by four would represent \(2p\equiv2\) or \(6\bmod8\) as the difference of two squares modulo eight. For every possible new three-way coincidence the two \(d_i\) satisfy the prime-to-\(p\) assumption, since \(0<2t+1,2B+1<p\). The case \(d_i=1\) is impossible in this range: the factors \((x-y)/2,(x+y)/2\) of \(2p\) would both be positive and smaller than \(p\).

For fixed \(d\), the density among rational primes of this integral-solubility condition is \(\#\{A,A^{-1}\}/(2h^+(K))\), by Chebotarev in the narrow Hilbert class field. Conjugation acts by inversion on the narrow class group because an ideal times its conjugate has a positive rational generator. For any finite list of such \(d\)'s, a positive proportion of rational primes simultaneously pass all the integral-solubility tests: take the Frobenius conjugacy class of 2 in the compositum of their narrow Hilbert class fields. The prime 2 is unramified in that compositum. These densities are for prescribed fields and moving \(p\); they make no independence assumption about the squarefree parts produced by the running prime sum. [Milne, *Class Field Theory*, reciprocity and Chebotarev](https://www.math.mcgill.ca/darmon/courses/18-19/cft/refs/milne.pdf)

For \(d=4009\) PARI/GP certifies a cyclic narrow group of order 22. The two primes over 2 have classes \(\pm1\) in a generator and the two over 67 have classes \(\pm5\) after choosing the generator so that one prime over 2 is 1. Thus the integral condition has density \(1/22\). The local conditions, away from \(2\cdot4009\), are just \((p/19)=(p/211)=-1\). They force \((4009/p)=1\) by reciprocity, and the lifting argument above gives all the local solutions. This set has density \(1/4\). Consequently **nine elevenths** of these locally soluble primes have no integral solution in this particular field. [Class-group verifier](verify_previous_prime_classes.gp)

At \(p=37\), the first lower endpoint reaching \(P(37)=197\) is \(B=24\) and \(U=100\). Its second field has \(d_2=2081\); the previous target is \(197-37+100=260\). The certified narrow class group has order five. The classes over 2 are \(\pm1\) and those over 37 are \(\pm2\) in a generator chosen as above. Here too every local test passes while integral solubility fails.

Finally, at the actual prime \(p=832747\), the two preceding discriminants \(211564784441\) and \(230987736673\) are squarefree. Their narrow groups have orders two and one, respectively; in both groups the primes over 2 and \(p\) have trivial class. Both equations have integral solutions. However, for a positive odd \(y\ge3\), \(3\sqrt{d_i}>p\) forces \(x>p\). With \(y=1\), the two required radicands are \(211571446417\) and \(230994398649\), lying strictly between consecutive squares with floor roots \(459968,480618\). Thus neither equation has its required positive root below \(p\). This example distinguishes an ideal-class obstruction from the size and coordinates imposed by the actual prefixes. [Certified prefix data](square_translate_certificates.json)
