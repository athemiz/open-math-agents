# An exclusion involving all three ranks

At any triple write \(t\) for the triangular index, \(i\) for the number of primes and \(j\) for the number of nonprimes. There is **no triple** with
\[
                   16\big(2t+1-2j\big)=3i .
\]
At 28 the quotient on the left before multiplication by 16 is \((2t+1-2j)/i=1\). For all later candidate values use the continuously interpolated inverse ranks \(i(y)\) and \(j(y)\). The quantity \(H_2(y)=(\sqrt{8y+1}-2j(y))/i(y)\) is strictly decreasing throughout the remaining range. [Proof of strict monotonicity](../ranks/ThreeRankDirections.md) · [Finite coverage below that range](../contraexemplo/README.md)

Consider consecutive nonprime cutoffs \(B=87{,}399{,}962{,}618{,}425\) and \(B+1\). They are divisible by 5 and 2, respectively. Their genuine nonprime sums \(y=C(B)\) range from 3,698,484,902,422,169,082,516,020,378 to 3,698,484,902,422,256,482,478,638,804. Both lie in the prime-sum jump ending at \(q=496{,}535{,}956{,}770{,}439\). Here \(j=B-\pi(B)\) at the corresponding cutoff, and
\[
   I=q i(y)=q\pi(q)-(P(q)-y),\qquad
   W=(16q)^2(8y+1)-(32jq+3I)^2 .
\]
All factors compared before squaring are positive; hence the sign of \(W\) is exactly the sign of \(H_2(y)-3/16\). At the first cutoff \(W>0\), and at the second \(W<0\). No nonprime prefix lies strictly between them. Therefore the only possible real mass with this direction fails the nonprime condition. The exact integers and both prime counts and sums are in the record. [Signed integer comparisons](record.json)

The locator used short prime intervals and a local slope to choose the two cutoffs. The certificate only needs the two final summatory evaluations and primality checks. Deléglise–Rivat prefix sums using a different tuning parameter and Deléglise–Rivat prime counts reproduced both signs; the locator used Gourdon for counts. Lagarias–Miller–Odlyzko independently confirmed the lower prime sum. The program uses exact integer arithmetic for its verdict. To replay without the locator, run the command below in this directory using the installed executable paths. [Verification program](crossing.py)

```sh
python3 -B crossing.py --primecount "$PC" --primesum "$PS" --record record.json --lmo
```

At the original search frontier a rational comparison gives \(0.189652<H_2<0.189653\) and \(5.718460<H_1<5.718461\). The inequalities require no floating-point square root. They imply that every second triple would have \(0<(2t+1-2j)/i<0.189653\) and \((2t+1-j)/i>5.718460\). In particular, if \((2t+1-2j)/i>1/6\), its reduced denominator must exceed 16. Indeed its positive reduced numerator is odd, and \(3/16\) is the only such reduced fraction in \((1/6,0.189653)\) with denominator at most 16. [Exact frontier test](../ranks/check_three_rank_frontier.py) · [Lean verification of the squared frontier inequalities](../ranks/ThreeRankBounds.lean)
