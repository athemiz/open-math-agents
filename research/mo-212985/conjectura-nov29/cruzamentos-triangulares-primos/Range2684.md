# Continuous verification past \(1.1\times10^{27}\)

28 is the only common positive sum through **1,100,981,361,110,280,878,577,392,279**, inclusive. Starting at the preceding upper cutoff of 267,393,791,432,226, the two scans checked the next 30,287,648,869 prime sums through cutoff 268,400,000,000,000. Neither found a triangular prime sum in this extension. [Previous continuous bound](Range267.md) · [All 21 intervals](continuation-2684.json)

Both scans use libprimesieve to generate primes. One compares every prime prefix to the triangular ceiling. The continued-fraction scan eliminated 29,256,911,497 ranks in blocks, inspected 22,682 candidate ranks and used the direct fallback on 1,030,714,690 ranks. Independent prime-sum and prime-count algorithms agree at the terminal cutoff. A segmented Eratosthenes sieve with a separate square test replayed the entire last interval, 6,208,567,774 integer positions and 186,864,617 prime ranks, including both endpoint masses. [Implementation and controls](README.md) · [Separate sieve result](segmented-2684.json)

The final prime sum is 1,100,981,361,110,261,142,430,690,522, at prime rank 8,337,926,543,985. Its triangular ceiling is \(T(46{,}925{,}075{,}622{,}960)\), exceeding it by 19,736,146,701,758. The inclusive bound is one less than that ceiling, since a common value must be triangular. At the nonprime cutoff 47,700,000,000,000, the mass is still below the terminal prime mass, and the nonprime rank is 46,134,046,545,952. Rank monotonicity therefore gives \(j/i>46{,}134{,}046{,}545{,}952/8{,}337{,}926{,}543{,}985>5.53303585\) at any further common value. [Exact endpoint and lower anchor](summary-2684.json) · [Rank monotonicity](../ranks/RankMonotonicity.md)

~~~text
python -B verify.py --previous continuation-267.json --end 268400000000000 --step 50000000000 --workers 5 --output local-scan.json
python -B compare.py --previous continuation-267.json --certificate local-scan.json --rank-cutoff 47700000000000
~~~
