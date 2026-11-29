# Classifying small ratios of the numbers of summands

Suppose a number is triangular, is the sum of the first \(i\) primes, and is also the sum of the first \(j\) positive nonprimes. If \(j/i\le 44{,}004{,}190{,}826{,}299/7{,}959{,}074{,}255{,}230\), then the common number is **28**. Thus every other possible triple would require more than 5.5288 times as many nonprime summands as prime summands. If the reduced denominator of \(j/i\) is at most three, the exclusion extends through \(j/i=6\). In particular, 28 is the only triple in which the number of nonprime terms is a positive integral multiple of the number of prime terms by a factor of at most six.

Let \(p_i\) be the \(i\)th prime and \(b_j\) the \(j\)th positive nonprime. Write \(P_i\) and \(C_j\) for their prefix sums. The normalized quantities
\[
                U_i=\sqrt{8P_i+1}/i,\qquad V_j=\sqrt{8C_j+1}/j
\]
increase strictly for \(i\ge4\) and decrease strictly for \(j\ge2\), respectively. Thus at any two prime/nonprime overlaps in this range, a larger common value has a larger ratio \(j/i=U_i/V_j\). The two initial overlaps 5 and 28 both have \(j/i=1\); the former has prime rank 2. [Monotonicity proof and small ranks](RankMonotonicity.md) · [Formal algebra for the two steps and ratio](RankOrder.lean)

The finite search covers every nonprime cutoff through \(B_0=45{,}500{,}250{,}000{,}000\), of rank \(j_0=44{,}004{,}190{,}826{,}299\). The first prime prefix above \(C(B_0)\) ends at \(p_0=255{,}822{,}213{,}231{,}881\) and has rank \(i_0=7{,}959{,}074{,}255{,}230\). Both Gourdon and Deléglise–Rivat give this rank by evaluating \(\pi(p_0)\). Every second triple would have \(i\ge i_0\), \(j>j_0\). At that triple,
\[
           \frac{j}{i}=\frac{U_i}{V_j}
             \ge\frac{U_{i_0}}{V_{j_0}}>\frac{j_0}{i_0}>\frac{11}{2}.
\]
The middle strict inequality uses the directly checked \(P_{i_0}>C_{j_0}\). Consequently every second triple would also have \(j-5i>4{,}208{,}819{,}550{,}149\), using \(i\ge i_0\). [Continuous search](../contraexemplo/README.md) · [Upper and lower cutoffs](../contraexemplo/upper_from_previous_result.json)

The only reduced fractions in \((11/2,6]\) with denominator at most three are \(17/3\) and \(6\). For each, evaluating the exact sums at consecutive possible rank pairs gives a strictly negative difference followed by a strictly positive one. The monotonicity excludes equality anywhere on either ray. At 28 the five primes end at 11 and the five nonprimes end at 9, giving \(j/i=1\). This proves the classification. [The two pairs of consecutive signs and their reproduction](../ranks-proporcionais/RaiosDeRanks.md)

The same order argument applies to an affine relation \(j=a i+h\), for fixed real \(a\ge0\), \(h\ge0\), at integer rank pairs satisfying it. Along that relation, \(j/i=a+h/i\) is nonincreasing as \(i\) increases; at overlaps \(j/i\) increases strictly. Hence each such relation contains at most one prime/nonprime overlap with \(i\ge4, j\ge2\). The case \(a=0\) also follows directly from strict growth of the prime sums.

## A complete Lean proof when the nonprime sum has at most as many terms

Using the filtered sets from the official statement, Lean verifies that the prime and nonprime sums with \(j\le i\) meet at exactly **5 and 28**, and adding triangularity leaves exactly **28**. The proof compares the individual summands after the initial ranks. The \(i\)th nonprime is at most \(2i\) since 1 and all the even integers starting at 4 are nonprime. The \(i\)th prime exceeds \(2i\) for \(i\ge5\) because 9 is already missing from the odd candidates. From the equality at rank 5 onward the prime prefix gains more at each step. Small ranks supply the two stated values.

The six declarations printed at the end of the file use only `propext`, `Classical.choice` and `Quot.sound`. Build the official statement and `BaseDaProva.lean` with Mathlib v4.33.1 and make their compiled modules available on `LEAN_PATH`, then run `lean EqualRanks.lean`. [Proof with the official summand sets](EqualRanks.lean) · [Shared definitions](../../BaseDaProva.lean)
