# A further 607,208,009 prime sums

Two independent programs scanned every prime in \(201658873037097<p\le201678873037097\). Both used the true starting sum \(626992790417932180626012992\). They found **607,208,009** primes and no triangular prime prefix. The last prime was \(201678873037087\), with sum \(627115245372838337261172863\).

Combined with the preceding continuous search, **28 is the only positive value common to the three sequences through 627,115,245,372,838,337,261,172,863 inclusive**. The independent Lean proof of bounded uniqueness still reaches 103,572,246,995,362. [Previous consecutive interval](RationalCrossings.md) · [This interval's two scan records](next_upper_prime_search.json) · [Lean bounded proof](HundredTrillion.md)

The first program used a segmented sieve and computed the nearest lower triangular number with exact integer corrections at each prime. It independently obtained the initial and final prime sums from primesum. The other used libprimesieve, maintained the upper triangular number and subtracted each incoming prime from its slack. Its ceiling advanced by five on 185,376,253 steps and by six on 421,831,756 steps. At the end its index was 35,415,116,698,180 and the slack was 33,302,904,832,427. Lagarias–Miller–Odlyzko confirmed the final prime sum separately. Primecount gave the endpoint counts 6,320,795,096,867 and 6,321,402,304,876.

To reproduce the two scans, use the existing sources and run the following. The second program targets Windows amd64 and needs the matching DLL and its runtime dependencies on the process search path. [Segmented sieve source](extensao.go) · [Triangular ceiling source](auditar_prefixos_superiores_36001t.go)

~~~sh
go run extensao.go -start 201658873037097 -end 201678873037097 -primesum PATH_TO_PRIMESUM
go run auditar_prefixos_superiores_36001t.go -start 201658873037098 -end 201678873037097 -prime-sum 626992790417932180626012992 -prime-count 6320795096867 -timeout 0 -dll PATH_TO_LIBPRIMESIEVE
~~~

## The independently known triangular prime sums

The positive triangular prime-prefix sequence has ten published terms. The largest is \(T(1643184242208)=P(8895645933511)=1350027226921161196478736\). The two algorithms Deléglise–Rivat and Lagarias–Miller–Odlyzko both give
\[
 C(1673744414055)=1350027226919608823229252
 \ <\ P(8895645933511)\ <
 1350027226921282567643308=C(1673744414056).
\]
Thus it misses the third sequence. The search cutoff at \(p=2\cdot10^{13}\) for the positive two-sequence problem is reported by Donovan Johnson in the OEIS. A reproducible proof of our separate finite range uses exhaustive local computations. The new Lean theorem explicitly classifies all five positive pairs \((p,t)\) with \(P(p)=T(t)\le103572246995362\), including the converse for each witness. [OEIS A066527](https://oeis.org/A066527/internal) · [Lean classification of the five pairs](checagem_fontes_prefixo_primo.lean) · [Original three-sequence question](https://mathoverflow.net/questions/212985)
