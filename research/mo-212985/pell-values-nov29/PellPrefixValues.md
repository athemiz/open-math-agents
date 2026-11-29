# Prime and nonprime prefixes at square triangular values and multiples of 28

If a positive value \(X\) is common to the three sequences and \(X/28\) is a rational square, then either \(X=28\) or
\[
 X\ \ge\ 6\,929\,648\,328\,084\,336\,097\,937\,255\,424\,247\,420\,114\,800 .
\]
If \(X>1\) is a perfect power and is common to all three sequences, then
\[
 X\ \ge\ 5\,921\,320\,321\,852\,308\,338\,617\,067\,495\,056\,251\,121 .
\]
The first new test rejects the 13th positive triangular number with squarefree part 7. The second rejects the 24th positive square triangular number. The right-hand sides are the next candidates in their respective sequences. [Enumeration in Lean](PellFrontiers.lean) · [Lower-prefix calculation at index 13](../perfect-61-nov29/pell13.md) · [Lower-prefix calculation at index 24](square24.json)

For the broader range \(0<X\le10^{30}\), take every triangular integer whose squarefree part is at most 7. There are 67. Of these, **28 alone is a prime prefix**, and **1 and 28 alone are nonprime prefixes**. The nonprime sums start with 1. The two equalities for 28 use the nonprime cutoff 9 and prime cutoff 11. [All 134 brackets](records.json) · [Prime-side audit](audit-prime.json) · [Nonprime-side audit](audit-nonprime.json)

## Enumerating the triangular values

For a squarefree \(d>0\), the condition \(T(t)=d y^2\) is equivalent to \((2t+1)^2-8d y^2=1\). For \(d=2\) the difference of squares is 1, so there is no positive solution. For the other five parts below, the table gives the fundamental positive solution \((u,v)\) of \(u^2-8dv^2=1\). Each later solution is given by another positive integral power of \(u+v\sqrt{8d}\). The Lean kernel checks that the units are fundamental, the bound on the exponent, and every member of the finite table. A second enumerator uses the scalar recurrence \(x_{j+1}=2u x_j-x_{j-1}\), and a small direct scan verifies the initial values. [Power and exhaustion proofs](PellCandidates.lean) · [Complete Lean table](PellCandidateTable.lean) · [Axiom audit](PellCandidateTable.log)

| Squarefree part \(d\) | Fundamental unit coordinates | Number through \(10^{30}\) | First positive triangular value above \(10^{30}\) in this family |
|---:|---:|---:|---:|
| 1 | (3, 1) | 20 | 4446390382511295358038307980025 |
| 3 | (5, 1) | 15 | 2258102216574922475668423699200 |
| 5 | (19, 3) | 9 | 1214788122317197712385661144500 |
| 6 | (7, 1) | 13 | 3341278556775545629479437336856 |
| 7 | (15, 2) | 10 | 9569380002824140692767417844028 |

The interval for all these parts extends to one below the smallest entry in the last column. At each listed target, an estimate proposes a starting cutoff. Deléglise–Rivat gives the exact prime mass at that cutoff, a local sieve identifies all prime steps in a bracket, and integer comparisons select the first cutoff reaching the target. The final prime cutoffs were checked directly by Deléglise–Rivat and trial division. All 67 final nonprime cutoffs were checked by Lagarias–Miller–Odlyzko and an independent primality test. These finite weighted sums are computational inputs. The Lean table proves exhaustion of candidates. [Bracket finder](check_pell_values.py) · [Independent table and cutoff audit](audit_pell_values.py)

## Extending the two families

An integer \(X>0\) with \(X/28\) a rational square has squarefree part 7. Conversely, if \(X=7y^2\), then \(X/28=(y/2)^2\). For a triangular \(X\), the Pell unit \((15,2)\) makes every \(y\) even. Thus these values have the form \(28a^2\) with integer \(a\). The project previously tested indices 2 through 12. Index 13 is \(28\cdot524975073320681101^2\); it falls strictly between two nonprime prefixes.

For a triangular value \(X>1\), the theorem of Darmon and Merel excludes perfect powers of exponent greater than two. Indeed \(T(t)=\binom{t+1}{2}\); the initial cases \(t=1,2\) can also be checked directly. The remaining possibility is a square. The previous search tested indices through 23, and index 24 is \(417501372047787720^2\). It too lies strictly between two nonprime prefixes. [Darmon–Merel, as Theorem B in Győry](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/80/3/109575/on-the-diophantine-equation-n-choose-k-x-l)

Write \(C(b)=b(b+1)/2-P(b)\), including 1 among the nonprimes. In each row \(C(B-1)<X<C(B)\), so monotonicity excludes every nonprime cutoff.

| Value tested | First nonprime cutoff \(B\) reaching \(X\) | \(X-C(B-1)\) | \(C(B)-X\) |
|---|---:|---:|---:|
| \(28\cdot524975073320681101^2\) | 3975806887682051691 | 1039650378515491991 | 2936156509166559700 |
| \(417501372047787720^2\) | 597877151594666138 | 593862091163579174 | 4015060431086964 |

For index 13 the interval from the final cutoff to the independently chosen anchor contained 977,684 primes. For index 24 it contained 282,877. In each interval a primesieve pass and a separate pre-sieve with deterministic Miller–Rabin tests agreed on both the count and the weighted sum. Deléglise–Rivat also recalculated the full prime sum at each final cutoff using a different partition from its run at the anchor. The numerical input for index 13 is \(P(B)=186753031044495252469780899192424258\). At index 24 it is \(4421148537690436023562915025365227\). Lean proves that each stated prime sum implies the exclusion from the three official sets. [Index 13 in Lean](../perfect-61-nov29/Pell13.lean) · [Index 24 in Lean](../perfect-61-nov29/Square24.lean) · [Two independent local sieves](../perfect-61-nov29/pell-bracket.go)

The five intermediate candidates beyond the 67-row table and before the new endpoints use the earlier even anchors. Put \(R=X-C(b)\) at the anchor and \(H=2\lfloor |R|/b\rfloor+4\). Every even integer in this range is nonprime. When \(4(H+1)<b\), the first \(H\) steps in either direction all exceed \(b/2\); they suffice to pass the target. Any exact equality would therefore give \(R=h b+E\) with \(|h|\le H\) and \(0\le E\le H(H+1)\). For forward steps the \(i\)th nonprime is at most \(b+2i\), and the \(i\)th removed step is at least \(b-2(i-1)\) going backwards. All five rows give \(R\bmod b>H(H+1)\). Their prime masses were recalculated at the original integer anchors. The resulting index lists are consecutive through 13 and 24. [Exact anchor inputs](previous_anchors.json) · [Combined audit](audit_frontiers.py) · [Family exhaustion audit](PellFrontiers.log)

## Reproduction

The commands below run in this note's directory with Python 3, Go, primesum and primesieve on the command path. Use the platform's normal executable name for the Go helper. The Lean files use Mathlib 4.33.1. Compile the family modules in the order in the build script. To compile the two conditional jump proofs, first compile the official statement as module OMAStatements.S_mo_212985, then compile Reducao, Pell13 and Square24 in the neighboring directory. [Family build](build.ps1) · [Conditional jump build](../perfect-61-nov29/build.ps1) · [Official statement](https://github.com/lefttosolve2/open-math-agents/blob/a50976d6a29fd163f01b61fcbaf39273de449936/statements/mo-212985.lean)

~~~sh
python check_pell_values.py --primesum primesum --primesieve primesieve --output records.json
python audit_pell_values.py records.json --side nonprime --method lmo --primesum primesum --output audit-nonprime.json
python audit_pell_values.py records.json --side prime --method deleglise_rivat --primesum primesum --output audit-prime.json
go build -o pell-bracket ../perfect-61-nov29/pell-bracket.go
python next_square.py --primesum primesum --primesieve primesieve --bracket ./pell-bracket --output square24.json
python audit_frontiers.py --primesum primesum
~~~

The neighboring index-13 note includes a standalone reproduction command for its two weighted prefix sums and its two local prime lists. The unrestricted question still requires treating triangular values with arbitrary squarefree part and arbitrarily large indices. [Index-13 reproduction](../perfect-61-nov29/reproduzir-pell13.ps1) · [Unrestricted statement](https://mathoverflow.net/questions/212985)

