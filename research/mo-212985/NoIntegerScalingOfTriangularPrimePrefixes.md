# No integer scaling of triangular prime or nonprime prefixes

The number 28 is triangular at index 7, a nonprime prefix at cutoff 9, and a prime prefix at cutoff 11. Its centered coordinates are therefore \(15,19,23\). Lean proves that \(15:19\) occurs at only \((7,9)\) among triangular nonprime prefixes, and \(15:23\) at only \((7,11)\) among triangular prime prefixes. Both statements hold at every height. Their proofs use the elementary bound \(6P(n)\le n^2+4n+30\) for \(n\ge3\), obtained by grouping integers modulo six. The known small cases are evaluated exactly. [Lean proof](DirectionOfTwentyEight.lean) · [Independent import](DirectionOfTwentyEightCheck.lean) · [Kernel audit](DirectionOfTwentyEightCheck.log)

Let \(P(x)=\sum_{q\le x,\ q\ {\rm prime}}q\) and \(T(t)=t(t+1)/2\). Suppose \(p_0<p_1\) are primes and \(P(p_i)=T(t_i)\), with \(t_i\) nonnegative integers. There is no integer \(m>1\) such that

\[
(2t_1+1,2p_1+1)=m(2t_0+1,2p_0+1).
\]

Define \(D(x)=2P(x)/x^2\) and \(Q(x)=(8P(x)+1)/(2x+1)^2\). At a triangular prefix \(Q(p_i)=((2t_i+1)/(2p_i+1))^2\). A proposed scaling therefore forces \(Q(p_1)=Q(p_0)\). The centered coordinates are odd, so the multiplier is odd and \(p_1\ge3p_0+1\).

## Explicit comparison

For \(x\ge1\), \(0\le D(x)\le1+1/x\) and

\[
Q(x)-D(x)=\frac{1-(4x+1)D(x)}{(2x+1)^2}.
\]

It follows that \(D(x)-2/x<Q(x)<D(x)+1/(4x^2)\). Massias and Robin give \(D(x)\ge1/\log x\) for \(x\ge347\) and \(D(y)\le1/\log y+3/(5\log^2 y)\) for \(y\ge24{,}281\). Both inequalities are unconditional. [Massias and Robin, Théorème D(i), D(v), pp. 219–220](https://jtnb.centre-mersenne.org/item/JTNB_1996__8_1_215_0.pdf)

For \(x\ge347\) and \(y\ge\max(3x+1,24{,}281)\), put \(L=\log x\). Since \(\log3>1\),

\[
D(x)-D(y)>\frac1L-\frac1{L+1}-\frac{3}{5(L+1)^2}
>\frac{2}{5(L+1)^2}.
\]

The combined centering error is at most \(9/(4x)\), since \(y\ge x\ge1\). The function \((\log x+1)^2/x\) decreases for \(x>e\), and \(\log347<6\). Thus \((9/4)(\log x+1)^2/x<9\cdot49/(4\cdot347)<2/5\), proving \(Q(y)<Q(x)\).

## Finite range and the small starting primes

Trial division through \(24{,}280\) finds \(2{,}699\) primes with sum \(30{,}852{,}492\). The exact integer-square test on \(8P(p)+1\) gives the following complete list in that range.

| \(p\) | \(t\) | \(P(p)\) | \((2t+1)/(2p+1)\) |
| ---: | ---: | ---: | ---: |
| 5 | 4 | 10 | \(9/11\) |
| 11 | 7 | 28 | \(15/23\) |
| 1,327 | 516 | 133,386 | \(1033/2655\) |
| 8,539 | 2,904 | 4,218,060 | \(5809/17079\) |

The displayed ratios are strictly decreasing and exceed \(1/3\). If \(y\ge24{,}281\), then \(\log y>10\) and \(Q(y)<1/10+3/500+1/(4\cdot24{,}281^2)<1/9\). Consequently no starter below \(347\) has a partner at or beyond \(24{,}281\). The finite list rules out equal ratios for two endpoints below \(24{,}281\), and the explicit comparison covers the remaining cases.

The inequalities \(\log347<6\) and \(\log24{,}281>10\) follow from \(27/10<e<68/25\) and two exact rational power comparisons. The checker bounds \(e\) by summing its factorial series and bounding the remaining terms by a geometric progression. [Checker](check_scaled_triangular_prime_prefixes.py) · [Executed record](scaled_triangular_prime_prefixes.json)

## The same cutoff for triangular nonprime prefixes

Let \(C(B)=T(B)-P(B)\), with 1 counted among the nonprimes. For a genuine nonprime endpoint satisfying \(C(B)=T(t)\), put \(Q_0(B)=8P(B)/(2B+1)^2=1-((2t+1)/(2B+1))^2\). Integer scaling of two centered vectors again forces equality of this quotient and a separation \(B_1\ge3B_0+1\). Since \(D(x)-2/x<Q_0(x)\le D(x)\), the same comparison proves \(Q_0(B_1)<Q_0(B_0)\) for \(B_0\ge347\) and \(B_1\ge24{,}281\).

The same scan through \(24{,}280\) enumerates each nonprime endpoint and finds the seven pairs
\[
(B,t)=(1,1),(9,7),(34,29),(160,143),(989,911),(1575,1457),(2923,2721).
\]
Their \(Q_0\) values are distinct. The value at 1 is zero and \(P(B)>0\) for every later nonprime endpoint. For the other endpoints below \(347\), the exact fractions satisfy \(Q_0(B)>1/9\). Since \(Q_0(y)\le Q(y)<1/9\) for \(y\ge24{,}281\), the small starting cuts also have no later partner. Thus the same finite cutoff suffices for both sequences.

Run the checker from the directory containing this note.

~~~sh
python3 -B check_scaled_triangular_prime_prefixes.py
~~~
