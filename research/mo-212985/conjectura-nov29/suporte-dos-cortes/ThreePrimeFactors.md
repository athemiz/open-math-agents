# Every triple requires at least three distinct prime factors

Let \(T(t)=t(t+1)/2\), let \(P(x)\) sum the primes through \(x\), and put \(C(x)=T(x)-P(x)\). Suppose \(T(t)=P(p)=C(B)>0\), with the last prime \(p\) and last nonprime \(B\). Write \(G=\gcd(2t+1,2B+1,2p+1)\). Then
\[
                  Q=\frac{P(B)C(p)}{G^4}
\]
has **at least three distinct prime factors, including at least two odd primes**. At 28 we have \(Q=646=2\cdot17\cdot19\), so both lower bounds are attained. The exponents, the common divisor and the height of a hypothetical second solution are arbitrary.

Divide \(B-t,B+t+1,p-t,p+t+1\) by \(G\), obtaining \(h,J,D,E\). These integers satisfy \(h+E=J+D,\ hJDE=4Q\). Previous results give two distinct odd prime factors at every hit and at least three distinct prime factors if \(h\ge3\). Thus the only case needed here is **odd \(Q\) with exactly two prime divisors \(a<b\) and \(h=1\) or \(2\)**. Each even member of \(h,J,D,E\) is twice an odd integer. An odd prime cannot divide \(J,D,E\) simultaneously, since it would also divide \(h\). [Two odd prime factors](TwoOddPrimes.md) · [The case \(h\ge3\)](TresPrimosNoProduto.md)

## Exhaustion of the remaining cases

| Condition | Exclusion |
|---|---|
| \(J<2^{24}\) | A sieve through \(2^{28}\) enumerates all necessary upper prime powers. Neither choice of \(h\) yields a direction. A direct enumeration checks the small control range. [Sieve and certificates](faixa-impar/README.md) |
| \(J\ge2^{24},\ a\ge2^{23}\) | Two logarithmic relations restrict each odd prime to a common list of 473 candidate bases. Checking all 111,549 coprime pairs leaves no upper part in its required interval. [Derivation and code](dois-impares/ProdutoPrimitivoImpar.md) |
| \(J\ge2^{24},\ a<2^{23}\), neither upper odd part is a power of \(a\) | The lower odd part is a power of \(a\); both upper factors contain \(b\), so \(b\mid J-h\). Continued fractions bound \(J\) separately for each smaller base. Exact integer root intervals leave 632 possible occurrences of \(b\), and none divides the corresponding \(J-h\). [Root intervals](dois-impares/pure-lower.json) |
| \(J\ge2^{24},\ a<2^{23}\), some upper odd part is a power of \(a\) | The cubic interval and the two prime-sum ratios below exclude every direction, even before checking the remaining factorization. [Primary enumeration](dois-impares/pure-upper.json) · [Independent enumeration](base-menor/upper-reverse.json) |

The last two rows exhaust the smaller-base case. If neither upper odd part is a power of \(a\), both contain \(b\); hence \(b\nmid J\), and the odd part of \(J\) is a positive power of \(a\). Also some upper factor is free of \(a\), because \(a\mid J\). This factor has the form \(c b^w\), \(c=1,2\). Here \(w\ge2\), since \(b\mid J-h\) and \(c b<2J<D\). Both upper factors cannot have odd parts pure in \(b\): their ratio would be \(2b^r\) or its reciprocal, incompatible with \(1<E/D<3/2\). Thus the tests in the lower-factor row cover all possibilities. [Detailed reduction](dois-impares/ProdutoPrimitivoImpar.md)

## Fixing a pure upper factor

Let \(U=c a^j\), \(c=1,2\), be the upper factor with odd part pure in \(a\). Write the other upper factor as \(W=U+\sigma(J-h)\), \(\sigma=\pm1\). The continued-fraction table gives \(J<2^m\). Since \(2J<U<J\sqrt{J/h}\), there are finitely many powers to try. At a second hit,
\[
 J^3<16hUW\le J^3+\tfrac{21}{10}hmJ^2 .
\]
This follows from \(1<F=16hDE/J^3\le1+3\log(J/h)/(J/h)\) and \(\log2<0.7\). For \(2J<U\), both comparisons delimit intervals of \(J\): \(16hUW/J^3\) decreases, as does \(16hUW/[J^2(J+2.1hm)]\). Indeed \(W'/W<1/J\), whereas both denominators have logarithmic derivative at least \(2/J\). The verifier finds the integer endpoints by bisection. [Verifier and positive controls](dois-impares/check_pure_upper.py)

Put \(d=J-h,\ c_0=J+h,\ s=U+W\). At the true prime and nonprime cutoffs the reciprocal shares are \(r_p=s^2/d^2\) and \(r_B=c_0^2/(4hJ)\). With \(w=\log x\), either \(r=1/K\) satisfies \(0.49<w-r<0.521\). In this large-\(J\) branch both logarithms exceed 100, since \(r_B>J/(4h)\) and \(p>B\). Axler's quartics and the centering error \(3/x\) give \(wK=1+1/(2w)+1/(2w^2)+e\), \(|e|\le2/w^3\) for \(w\ge100\). To absorb the centering term, use \(3w^4e^{-w}<0.01\) there. Thus
\[
 |w-r-1/2|
 \le\frac{0.521}{2w}+\frac{1}{2w}+\frac{2}{w^2}<\frac1w<\frac1r.
\]
Also \(0<\log(p/B)-\log(s/c_0)<10^{-13}\). The necessary final test is therefore
\[
  \left|r_p-r_B-\log(s/c_0)\right|
          < 1/r_p+1/r_B+10^{-13}.
\]
Every log comparison uses outward bounds. [Analytic prime-sum inputs](../escala-do-complemento/README.md) · [Axler's estimates](https://www.numdam.org/item/JTNB_2019__31_2_293_0/)

The primary calculation tries 58,740 upper choices and placements. The integer inequalities leave 659,539 shapes, 32,322 of which reach the precise logarithmic comparison. None survives. A second calculation uses a different continued-fraction table and directly inverts \(r_p-r_B\) for each of 5,908 upper choices. As \(J\) increases, \(s/d=2U/(J-h)+\sigma\) decreases and \(r_B\) increases. The two rational inequalities are inverted before checking the log difference. The log of \(s/c_0\) also decreases and is enclosed at the ends of the remaining interval. No integer reaches the final test in that independent calculation. [Second height calculation](base-menor/README.md) · [Reverse upper enumeration](base-menor/audit_upper.py)

The four cases give the stated lower bound on the number of prime factors. Lean checks the algebraic elimination of one logarithm used in the earlier two-odd-prime result. The analytic inputs and integer enumerations are documented separately from the Lean lemma. [Lean elimination lemma](TwoLogElimination.lean)
