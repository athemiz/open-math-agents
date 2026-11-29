# Continuous search through common value 1,092,867,394,239,123,834,007,000,235

**28 is the only positive value common to the triangular, prime-prefix and nonprime-prefix sums through 1,092,867,394,239,123,834,007,000,235, inclusive.** The previous continuous verification finished at upper index 265,393,791,432,226. Two exact scans covered the subsequent two trillion integer positions, ending at 267,393,791,432,226. Among the **60,211,948,344** new prime prefixes, neither scan found a triangular value. [Previous range](README.md) · [Forty segment records](continuation-267.json) · [Audited end](summary-267.json)

The scans share libprimesieve for prime generation. One tracks a triangular ceiling at every prime. The other filters ranks in blocks using continued fractions. The latter eliminated 58,226,913,404 ranks before individual triangularity checks, checked 45,143 rank candidates, and checked 1,984,989,797 additional ranks in fallback blocks. The two paths agreed on the count, terminal sum, ceiling, slack and hit list on every segment. Interior anchors match consecutive segments. Deléglise–Rivat and Lagarias–Miller–Odlyzko agreed on the final prime mass, and Gourdon and Deléglise–Rivat agreed on the final prime count. In the last two billion positions a separate segmented Eratosthenes sieve compared the running sum with squares at each of 60,200,671 prime endpoints, found no triangular value, and gave the same final mass. [Algorithms and controls](README.md#exact-replay-paths) · [Independent final segment](segmented-267.json)

The final prime prefix is \(1{,}092{,}867{,}394{,}239{,}080{,}562{,}271{,}627{,}229\). Its triangular ceiling \(T(46{,}751{,}842{,}621{,}208)\) exceeds it by 43,271,735,373,007. Every later common value must be at least this ceiling. The smaller of the two initial endpoint-only certificates also excludes triangularity in its first two million positions without generating their primes. The longer such certificate uses only seven endpoints to exclude triples in the first twenty million positions. [Endpoint-only certificates](../blocos-por-cordas/CertificadosDeCordas.md)

For a second common value with \(i\) prime terms and \(j\) nonprime terms one obtains \(j/i>45{,}964{,}603{,}136{,}303/8{,}307{,}638{,}895{,}116>5.53281187\). The lower prefix through 47,525,000,000,000 is below the terminal upper mass. Apply the increase of the normalized upper sum and decrease of the normalized lower sum as in the preceding rank comparison. [Exact starting masses and ranks](summary-267.json) · [Rank monotonicity](../ranks/RankMonotonicity.md)

The replay accepts the previous complete upper scan as its starting certificate. Paths to the installed libraries and prime tools can be passed as in the preceding computation. Run the following from this directory with the compiled scanner available.

~~~text
python -B verify.py --previous upper-frontier.json --end 267393791432226 --step 50000000000 --workers 6 --output replay-267.json
python -B compare.py --previous upper-frontier.json --certificate replay-267.json --rank-cutoff 47525000000000
~~~
