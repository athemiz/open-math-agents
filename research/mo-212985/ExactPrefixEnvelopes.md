# Excluding individual triangular values from sums at block boundaries

The positive common values of the three *actual* prefix sequences through **627,366,773,146,652,585,339,346,584** form the singleton \(\{28\}\). This extends the previous continuous computation by 1,073,741,824 integer positions and 32,601,017 genuine prime prefixes. Two methods checked the new interval. One tested every prime prefix for triangularity. The other used the counts and sums at block boundaries to exclude every individual candidate by the nonprime sums. The official Lean certificate for the full finite intersection still reaches 128,615,914,639,624. [Previous computational frontier](upper_prime_40b/verified.json) · [New direct scan](direct_extension_231.json) · [New block results](prefix_envelope_results.json) · [Official bounded theorem](lean-ate-2a26/SixtySevenMillion.md)

## Sharp bounds when the entire block sum is known

Take \(K\) distinct increasing integers from the progression \(L,L+w,\dots,U\), with prescribed total \(W\). They have the form \(L+w(i+z_i)\) for \(0\le i<K\), with nondecreasing integer residuals between zero and \(R=(U-L)/w-K+1\). Their total residual is
\[
 Z=(W-KL)/w-K(K-1)/2=Ka+b,\qquad 0\le b<K.
\]
A negative capacity, nonintegral residual total, or total outside \([0,KR]\) makes the block infeasible. Under the feasibility conditions, the sum of the first \(u\) terms is precisely one of the values
\[
 uL+w u(u-1)/2+w z,\qquad
 \max(0,Z-vR)\le z\le ua+\max(0,b-v),\quad v=K-u.                 \tag{1}
\]
Every integer \(z\) in this interval is attained by an ordered subset. Indeed a separating integer \(c\) at the split gives \(0\le z\le uc\) and \(vc\le Z-z\le vR\). If \(c\le a\) this gives \(z\le ua\); otherwise the tail sum gives \(z\le ua+b-v\). Conversely take \(c=a\) if \(z\le ua\), and \(c=a+1\) otherwise. The two partial totals can be filled by balanced integers in \([0,c]\) and \([c,R]\), respectively. For an integer total \(D=nq+s\), the balanced length-\(n\) list is \(n-s\) copies of \(q\) followed by \(s\) copies of \(q+1\). The empty and full prefix sums are fixed. Lean checks the equivalence with the separating-integer criterion and its application to any finite prefix of a monotone integer-valued function. [Lean proof](EnvelopeDosPrefixos.lean)

For an upper prime block above 2, take all possible odd positions, \(w=2\), add the known starting prime sum, and test (1) for triangularity and parity. For a lower nonprime block take all integer positions, \(w=1\), the number of nonprimes and their sum. Both bounds in (1), including the progression base, are increasing in \(u\). Binary search finds the first possible lower rank for an upper candidate value. This works even when more than one adjacent rank can attain it in the relaxed model.

The lower test can also require **every even integer to be a nonprime**. In \((s,e]\) suppose \(q\) odd positions must be labeled prime and their sum must be \(P(e)-P(s)\). For a putative nonprime prefix of incremental rank \(u\) and value \(Y\), choose \(0\le k\le q\). Its cutoff must be \(x=s+u+k\). Exactly \(k\) odd positions in \((s,x)\) must sum to \(T(x)-Y-P(s)\). The remaining \(q-k\) positions in \((x,e]\) must supply the remainder of the block sum. For either interval, the possible totals of \(j\) distinct odds are exactly the step-two progression from the sum of its smallest \(j\) odds to the sum of its largest \(j\) odds, when enough positions exist. The proof is the same balanced-residual construction. The left and right choices are independent and exclude \(x\) from the prime positions. This gives an exact existence test under the parity, count and sum constraints.

## What the boundary records settled

The upper integer cutoffs are 201,718,873,037,097 and 201,719,946,778,921. Their respective prime counts are 6,322,616,746,542 and 6,322,649,347,559. The lower table covers cutoffs 36,013,297,893,376 through 36,013,486,768,128. Its nonprime sums cover the entire upper value interval. Gourdon and Deléglise–Rivat independently supplied the counts at all four outer cutoffs. Deléglise–Rivat and Lagarias–Miller–Odlyzko independently supplied the four prime sums. Libprimesieve supplied the interior table. A separately implemented segmented Eratosthenes sieve checked both the count and the sum in every one of the 256 upper and 2,882 lower intervals. [Boundary table](prefix_anchor_table.json) · [Table builder](build_prefix_anchor_table.py) · [Independent table verifier](audit_prefix_anchor_table.go)

The upper model retained **28,957** pairs of a triangular value and possible prime rank. The 2,882 lower blocks, of 65,536 positions each, excluded them all, even before the extra parity test on the omitted lower primes. Coalescing the lower blocks 32 at a time left 13 joint candidates before enforcing parity and 12 afterward. The verifier reconstructs two full ordered odd lists for one of those 12. They preserve the coarser counts and sums and admit the triangular index 35,422,037,827,917. The lists live in disjoint upper and lower blocks, so one global assignment of odd positions can realize both, with all labels outside the two blocks fixed. The finer genuine boundary records rule this value out. [Checker, including the reconstruction](check_prefix_envelopes.py) · [Results and hashes](prefix_envelope_results.json)

The independent direct sieve found zero triangular prime sums across the entire extension. As controls, exhaustive small lists checked 1,845 rank ranges, and exhaustive complementary labels checked 6,947 rank/value choices. Around each of the 13 recorded actual equalities \(P(p)=C(B)\), we also compared the block models with direct segmented enumeration up to 8,192 cutoff positions on each side in each sequence. At block width 16 the model gave exactly the genuine common triangular values in all 13 windows. Four overlapping windows contained 28. [Known-overlap comparison](check_envelopes_at_overlaps.py) · [Per-window results](envelopes_at_overlaps.json)

To reproduce from the research directory, run the following commands. The first step needs primesum, primecount, and libprimesieve. Rechecking the supplied table and candidate exclusions uses Go and standard Python.

```text
python build_prefix_anchor_table.py --library PATH_TO_LIBPRIMESIEVE --primesum PATH_TO_PRIMESUM --primecount PATH_TO_PRIMECOUNT
go run audit_prefix_anchor_table.go prefix_anchor_table.json
python check_prefix_envelopes.py
python check_envelopes_at_overlaps.py
go run upper_prime_40b/segmented_triangle.go -start 201718873037097 -end 201719946778921 -primesum PATH_TO_PRIMESUM
```
