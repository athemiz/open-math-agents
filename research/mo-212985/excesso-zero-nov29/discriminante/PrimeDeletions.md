# A prime deletion from an actual prime–nonprime overlap

Let \(Y=P(p)=C(B)\) be an exact positive common sum, where \(p\) is prime, \(B\) is the last nonprime summand, and \(P\) and \(C\) are the genuine prime and nonprime prefix sums. Write \(D=8Y+1\). For any set of distinct actual primes in \((B,p]\), let \(S\) be their sum. Assume \(D-8S>0\). The test
\[
  v_\ell(D-8S)=1,\qquad \left(\frac{8S}{\ell}\right)=-1      \tag{1}
\]
at any odd prime \(\ell\) excludes a triangular value at those cuts. In fact it makes \(x^2-dy^2=8S\) insoluble even modulo \(\ell\), where \(d\) is the squarefree part of \(D-8S\). Indeed \(\ell\mid d\), but the required residue of \(x^2\) is \(8S\). If \(D=x^2\), then taking \(y\) to be the square factor removed from \(D-8S\) gives an integral solution. To apply (1) one needs only the actual deleted primes and the residues of \(Y\) and \(S\) modulo \(\ell^2\). In particular the test assumes neither a factorization of \(D\) nor that it is nonsquare.

## A genuine cut where the terminal local norm passes

Take
\[
Y=3\,325\,997\,869\,054\,417,\quad B=83\,961\,758,\quad
p=357\,198\,967,
\]
one of the recorded A154587 overlaps. Deleting the terminal prime gives
\[
D-8p=26\,607\,980\,094\,843\,601=56\,533\cdot470\,662\,800\,397.
\]
Both factors are prime, \(p\) is coprime to their product, and \(8p\) is a square unit modulo each. The corresponding equation \(x^2-(D-8p)y^2=8p\) is soluble over every \(\mathbb Z_\ell\). At the two listed primes take \(y=0\) and lift a unit root in \(x\). At \(p\), the radicand is a square unit modulo \(p\), so take \(y=1\) and lift a root in \(x\). At 2 the radicand is 1 modulo 8 and \(y=1\) works. At any remaining odd prime the two sets of residues \(x^2\) and \(8p+(D-8p)y^2\) have more than half of the residues each. An intersection gives a solution with a nonzero derivative in at least one coordinate, since the right-hand side \(8p\) is a unit. The *other* terminal norm, obtained from \(D+8P(B)\), has an integer solution because \(D+8P(B)=(2B+1)^2\) already follows from the exact overlap. [Earlier terminal-prime test](../../NormsAtThePreviousPrimeSum.md)

Now keep \(p\) and delete only its immediate predecessor \(q=357\,198\,949>B\). This gives
\[
D-8q=26\,607\,980\,094\,843\,745\equiv20\pmod{25},\qquad
8q\equiv2\pmod5.
\]
Thus (1) at 5 excludes a triangular value. This example distinguishes varying the actual deleted summand from strengthening the local test at the terminal summand. The original full interval norm had a separate obstruction at this value. [Independently checked overlap sums and full interval norms](../../auditoria_normas_a154587.md)

## Twelve nontriangular recorded overlaps

Among the 13 positive overlaps in the archived A154587 table, one is 28. The value 5 has \(p=3<B=4\), and \(8\cdot5+1\equiv2\pmod3\) excludes it directly. In every other row, one genuine prime \(q\in(B,p]\) within 306 of \(p\) gives (1) with a prime \(\ell\le67\).

| Upper cutoff \(p\) | Deleted prime \(q\) | Witness \(\ell\) |
|---:|---:|---:|
| 967 | 967 | 67 |
| 983 | 983 | 7 |
| 482593 | 482539 | 17 |
| 561199 | 561161 | 7 |
| 15592813 | 15592771 | 5 |
| 18991039 | 18991039 | 3 |
| 59735051 | 59735023 | 13 |
| 357198967 | 357198949 | 5 |
| 388702976989 | 388702976989 | 37 |
| 1600816664717 | 1600816664411 | 7 |
| 2597969646739 | 2597969646731 | 5 |

The cases with \(q<p\) keep the actual last prime throughout. For the two larger rows where the earlier full interval norm admits representations outside the true cutoff, \(p=983\) and \(p=388702976989\), this test at the terminal summand gives a direct obstruction at 7 and 37 respectively. The check below uses trial division for all displayed witness primes and all deleted summands. It verifies (1) directly from the archived actual sums and can independently recompute the two endpoints of the detailed example in both prime-sum modes. [Archived exact data](../../auditoria_normas_a154587.json) · [Verifier](check_prime_deletions.py)

## For arbitrarily large cuts, three deletions suffice for every nonsquare

Fix \(1/(2\sqrt e)<\theta<1/3\). For all sufficiently large genuine prime–nonprime overlaps, if \(D\) is nonsquare, there are three distinct genuine primes in \((B,p)\) whose sum \(S\) has a witness (1) with \(\ell\le p^\theta\). If \(D\) is square, every such deleted-prime norm has an integral solution with the required coordinates. This equivalence does not give a new unconditional exclusion at an unspecified overlap.

First use the Jacobi character \(\chi(n)=(n/D)\) modulo the **whole** odd integer \(D\). It is a Dirichlet character, even because \(D\equiv1\pmod4\). A prime factor of \(D\) with odd exponent, together with the Chinese remainder theorem at the distinct prime-power factors of \(D\), gives a unit argument at which \(\chi=-1\). Thus it is nonprincipal. Pollack's Theorem 1.1 applies to every nonprincipal character modulo its given modulus, without a primitivity or parity restriction. In this application it produces a prime \(\ell\ll D^{1/(4\sqrt e)+\epsilon}\) with \(\chi(\ell)=-1\). This prime is odd since \(\chi(2)=1\) for \(D\equiv1\pmod8\), and it is coprime to all factors of \(D\), including factors appearing to even exponent. Quadratic reciprocity gives \((D/\ell)=\chi(\ell)=-1\). The choice of \(\theta\) allows \(\ell\le p^\theta\) since \(D\asymp p^2/\log p\), by the prime number theorem and partial summation. [Pollack, Theorem 1.1](https://arxiv.org/abs/1508.05035)

Now divide \((p/5,4p/5]\) into three disjoint intervals of length \(p/5\). They all lie in \((B,p)\) for large actual overlaps, since \(C(B)\sim B^2/2\), \(P(p)\sim p^2/(2\log p)\), and \(B/p\to0\). For each interval \(I\), let \(A_I\subseteq\mathbb F_\ell^\times\) consist of residues containing primes in at least two distinct classes modulo \(\ell^2\) in that interval. Residues with only one occupied lift donate at most \(\ell\) classes modulo \(\ell^2\). By Brun–Titchmarsh the corresponding number of primes is \(O_\theta(p/(\ell\log p))\), uniformly because \(\ell^2\le p^{2\theta}\) and \(|I|=p/5\). Thus for \(\ell\) sufficiently large, almost all primes of each interval lie over \(A_I\). Applying Brun–Titchmarsh now modulo \(\ell\) bounds the number over a single residue by
\[
 \frac{2|I|}{(\ell-1)\log(|I|/\ell)}.
\]
Comparing with the prime number theorem in each fixed positive relative interval gives \(|A_I|/\ell\ge (1-\theta)/2-o(1)-O_\theta(1/\ell)\). Since \((1-\theta)/2>1/3\), once \(\ell\) exceeds a fixed constant the three cardinalities sum to at least \(\ell+2\). For the finitely many smaller odd primes the prime number theorem in the fixed progressions modulo \(\ell^2\) gives \(A_I=\mathbb F_\ell^\times\) in all three intervals for all sufficiently large \(p\). Again their cardinalities sum to at least \(\ell+2\). No individual progression equidistribution is assumed for growing moduli. [Montgomery–Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

By the Cauchy–Davenport theorem applied twice, the three sets of residues sum to all of \(\mathbb F_\ell\). Choose one residue from each so their sum is \(D/8\). Fix a prime from each of the second and third intervals. For the first interval choose between the two lifts with primes in the selected residue. This gives two distinct sums modulo \(\ell^2\), both congruent to \(D/8\) modulo \(\ell\). At least one therefore has \(v_\ell(D-8S)=1\). Also \((8S/\ell)=(D/\ell)=-1\). The positivity \(D-8S>0\) holds for large \(p\) since \(S\le3p\) and \(D\asymp p^2/\log p\). This constructs (1) using genuine summands and retaining the terminal prime. [Cauchy–Davenport, Tao's original proof via the uncertainty principle](https://arxiv.org/abs/math/0308286)

From this directory run `python -B check_prime_deletions.py`. Pass `--primesum /path/to/primesum` to recompute the detailed example by Deléglise–Rivat and Lagarias–Miller–Odlyzko.
For a single deletion one can also give an asymptotic lower bound on the number of genuine terminal primes that work. The bound applies in every sufficiently long terminal interval at each nonsquare overlap. [Single-deletion density theorem](TerminalWitnessDensity.md)
