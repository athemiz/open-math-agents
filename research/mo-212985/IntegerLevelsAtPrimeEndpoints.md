# Integer levels inside a prime-prefix jump

Let \(T(x)=x(x+1)/2\), and let \(P(x)\), \(C(x)=T(x)-P(x)\), and
\(\pi(x)\) denote the prime sum, nonprime sum, and prime count at integer
indices. For a real target \(s\ge2\), put
\[
B(s)=\min\{b\in\mathbb N:C(b)\ge s\},\quad
U(s)=P(B(s)),\quad k(s)=\pi(B(s)),
\]
and take the nonnegative inverse triangular indices
\[
a(s)=T^{-1}(s),\qquad b(s)=T^{-1}(s+U(s)),\qquad
h(s)=b(s)-a(s),\qquad \Phi(s)=k(s)-h(s).
\]
The index \(B(s)\) is nonprime. Hence \(P(B(s)-1)=U(s)\) and
\(T(B(s)-1)<s+U(s)\le T(B(s))\), so \(B(s)-1<b(s)\le B(s)\).
The function \(\Phi\) is continuous and strictly increasing. Between
changes in \(U\) its derivative is
\[
\Phi'(s)=\frac{1}{a(s)+1/2}-\frac{1}{b(s)+1/2}
        =\frac{h(s)}{(a(s)+1/2)(b(s)+1/2)}>0 .
\]
At a transition that skips an intervening prime, the right-hand limits
of \(b(s)\) and \(k(s)\) both increase by one. Their changes cancel
in \(\Phi\). The same formulas hold at each smooth piece of a compact
interval, with finitely many transition points. [Rational crossings](RationalCrossings.md)

## One lower level in one upper jump

Let \(p\) be prime and write \(Y=P(p)\), \(Y_-=P(p-1)=Y-p\), and
\(L=\log p\). The upper jump is the half-open interval
\((Y_-,Y]\). The exclusion of the left endpoint ensures that the
remaining distance to \(Y\) is strictly less than \(p\), and assigns
an exact prime prefix to the jump ending at it.

The prime number theorem and partial summation give
\(P(x)\sim x^2/(2\log x)\). Uniformly for \(Y_-\le s\le Y\), we have
\[
a(s)\sim b(s)\sim B(s)\sim\frac{p}{\sqrt L},\qquad
U(s)\sim\frac{p^2}{2L^2},\qquad
h(s)=\frac{2U(s)}{a(s)+b(s)+1}\sim\frac{p}{2L^{3/2}}.
\]
Indeed, \(s\sim Y\) uniformly, and \(C(B(s)-1)<s\le C(B(s))\)
with \(C(n)\sim n^2/2\). These two inequalities give the stated
equivalent for \(B(s)\). The remaining estimates follow from the
inverse triangular formula, the unit-width bound on \(b(s)\), and the
exact difference of the two triangular values.

Integrating the derivative across the jump gives
\[
\Phi(Y)-\Phi(Y_-)=\frac{1+o(1)}{2\sqrt L}.
\]
In particular, at sufficiently large \(p\) there is at most one
\(s_*\in(Y_-,Y]\) with \(\Phi(s_*)\) integral. If there is such a point,
use its canonical \(B_*=B(s_*)\), \(U_*=P(B_*)\), and \(h_*=h(s_*)\).
The integer \(h_*=k(s_*)-\Phi(s_*)\) is positive and less than \(p\)
for all sufficiently large \(p\).

For every \(p\) with \(L\ge32\), an explicit bound gives
\(\Phi(Y)-\Phi(Y_-)<1/4\). In particular any four consecutive such
jumps together contain at most one integer level, and this applies
throughout the range beyond the finite verification. Here are the
constants. At integer \(x\) with \(\log x\ge29\), the explicit prime-sum
bounds give \(\log x-0.52<T(x)/P(x)<\log x-0.50\).
[Derivation from Axler's bounds](PrimitiveCofactor.md)

For \(Y_-\le s\le Y\) this implies
\(2s\ge 2P(p)-2p>p^2/L-2p\). Since \(p>100L\),
\(a+1/2=\sqrt{2s+1/4}>p/(1.05\sqrt L)\) and
\(B\ge a>p/(2\sqrt L)\). Therefore
\(\log B>L-\log(2\sqrt L)>29\) and \(\log B-0.52>0.85L\);
these inequalities hold at \(L=32\) and persist by differentiation.
Moreover \(B\le p\), since \(C(p)>P(p)\). Thus

\[
 h=\frac{2P(B)}{a+b+1}<\frac{B+1}{\log B-0.52},\qquad
 p\Phi'(s)<\frac{1.05^2}{0.85\sqrt L}<\frac14 .
\]

The first estimate uses \(a+b+1>B\), and the second uses
\((B+1)/(b+1/2)<1.05\) from \(b>B-1\). Integration over the
prime jump proves the claim. The same estimates give \(h<p/2\)
when \(L\ge32\); hence the denominator bound \(2h_*^2<p^2\)
used below already holds on every such jump.

## Which modulus survives in the interpolated prime count

Write \(s_*=N/E\) in lowest terms with \(E>0\). If \(a(s_*)\)
has reduced denominator \(D\), then \(b(s_*)\) has that denominator
as well, since the two indices differ by the integer \(h_*\).
The product relation gives
\[
b(s_*)=\frac{U_*+h_*(h_*-1)/2}{h_*}.
\]
The numerator is an integer, so \(D\mid h_*\). Writing \(a(s_*)=c/D\),
the numerator \(c(c+D)\) of \(T(c/D)\) over \(2D^2\) is coprime to
\(D\). It is even for odd \(D\), and odd for even \(D\). Consequently
\[
E=\begin{cases}D^2& D\ \mathrm{odd},\\2D^2& D\ \mathrm{even}.\end{cases}
\]
In particular \(p\nmid E\) for odd \(p\) with \(0<h_*<p\).

Put \(n=E(Y-s_*)\), so \(n\) is a nonnegative integer with
\(n<pE\) and \(\gcd(n,E)=1\). Let
\[
F(Y,U;h)=h^4-(8Y+4U+1)h^2+4U^2 .
\]
From \(2U_*/h_*=2a(s_*)+h_*+1\) and \(T(a(s_*))=s_*\),
\[
F(Y,U_*;h_*)=8h_*^2(s_*-Y)=-\frac{8h_*^2}{E}\,n .
\]
The integer \(8h_*^2/E\) is a unit modulo \(p\). Thus for every
\(j\ge1\) and every odd \(p\) with \(0<h_*<p\),
\[
p^j\mid F(Y,U_*;h_*)\quad\Longleftrightarrow\quad
p^j\mid E(Y-s_*).
\]
Here \(U_*\) is the prime sum at the lower endpoint of the crossing.
It can differ from \(U(Y)\) if a lower prime is crossed between
\(s_*\) and \(Y\). In fact, putting \(S=U(Y)-U_*\), replacement by
\(U(Y)\) changes the polynomial by \(4S(2U_*+S-h_*^2)\).

For an exact control, the jump at \(p=107\) is \((1264,1371]\).
The level \(9\) occurs at \(s_*=63540/49\), with
\(a(s_*)=353/7\), \(b(s_*)=402/7\), and \(h_*=7\).
Indeed \(C(57)=1272<s_*<C(58)=1330\), and
\(\pi(58)-7=9\). Here \(B_*=58\) and \(U_*=381\), whereas
\(B(1371)=60\) and \(U(1371)=440\) because the lower prime \(59\)
lies between the two cuts.

The linearly interpolated count of prime terms at \(s_*\) is
\[
K(s_*)=\pi(p)-\frac{Y-s_*}{p}=\frac{\pi(p)pE-n}{pE}.
\]
Since \(\gcd(n,E)=1\) and \(p\nmid E\), its reduced denominator is
exactly \(E\) if \(p\mid F(Y,U_*;h_*)\), and \(pE\) otherwise.
In particular an integral crossing height (\(E=1\)) passes the
first-power filter precisely at \(s_*=Y\). At that point both lower
indices are integers and \(T(a(s_*))=C(B_*)=P(p)\).
Equivalently, when \(E\le p^{j-1}\), the \(j\)-th power congruence
is an exact test for a triple coincidence within this jump: a
multiple of \(p^j\) in \(0\le n<pE\le p^j\) is zero.

## Second and third powers

The uniform estimate for \(h_*\) gives \(E\le2h_*^2<p^2\) for
all sufficiently large \(p\). The third power is therefore exact
at the actual rational crossing in the jump, with no hypothesis
that \(h_*\) divides \(2U_*\). A false survivor of the second power
must instead satisfy
\[
E>p,\qquad D>\sqrt{p/2},\qquad
Y-s_*=\frac{n}{E}\ge\frac{p^2}{E}\ge
\frac{p^2}{2h_*^2}=(2+o(1))(\log p)^3 .
\]
If \(D\) is odd, the last constant improves to \(4\) by \(E\le h_*^2\).

These conclusions locate the remaining obstruction at a single
rational level in each sufficiently large prime jump. At a true
coincidence the preceding prime prefix has lower gap
\[
h(Y_-)=h(Y)-\bigl(\pi(B(Y))-\pi(B(Y_-))\bigr)
                  +\bigl(\Phi(Y)-\Phi(Y_-)\bigr),
\]
whose last summand is strictly between zero and one. Thus that
preceding prime prefix misses the lower integer level. The
argument gives no exclusion for \(E=1\) exactly at the right
endpoint of a large jump.
