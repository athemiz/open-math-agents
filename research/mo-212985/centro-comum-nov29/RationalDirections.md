# Rational directions at the first prime sum above a triangular value

Let \(P(u)\) denote the sum of primes at most \(u\), let \(T(t)=t(t+1)/2\), and put \(C(B)=T(B)-P(B)\). Suppose \(C(B)=T(t)>0\) at a nonprime \(B\ge4\). Take the first prime \(p\) with \(P(p)\ge T(t)\). Define the two positive reduced fractions
\[
 r=\frac{2p+1}{2t+1},\qquad
 F=\frac{2t+1}{4(B-t)} .
\]
The inequality \(B>t\) follows from \(P(B)>0\). For every \(A>0\) and \(\epsilon>0\), the number of **distinct rational pairs** \((r,F)\) arising in \(Z\le r\le2Z\) with both reduced denominators at most \(Z^A\) is \(O_{A,\epsilon}(Z^\epsilon)\). The three odd centers may have an arbitrary common factor. A single pair may occur at several different scales. The estimate applies to every exact three-way coincidence as well as to the first crossing of every triangular nonprime prefix. [Original problem](https://mathoverflow.net/questions/212985) · [Smooth approximation from the prime number theorem](FullExpansion.md)

There is also a count of actual indices under a hypothesis on just the upper centers. Let \(2t_n+1=c\beta^n(1+O(e^{-\kappa n}))\) for fixed \(c,\kappa>0,\ \beta>1\) and positive integral \(t_n\). Write \(p_n\) for the first prime with \(P(p_n)\ge T(t_n)\). For all \(A,\epsilon>0\),
\[
 \#\left\{N\le n<2N:\ 
  \frac{2t_n+1}{\gcd(2p_n+1,2t_n+1)}\le N^A\right\}
  \ll_{A,\epsilon,c,\beta,\kappa,\{t_n\}} N^\epsilon .
\]
This counts actual prime cutoffs at prescribed triangular values, including values the prime sum skips. It covers all square triangular values, all triangular values with the same squarefree part as 28, and the indices \(t_n=2^n-1\) that contain every even perfect number. The constants may depend on the fixed family.

## Counting rational pairs near a logarithm

We prove the estimate for a general curve first. Suppose an observed pair \((r,s)\) has rational coordinates with reduced denominators at most \(Z^A\), \(Z\le r\le2Z\). Suppose there are real constants \(a,b\), with \(b\ne0\), real centering constants \(c_Z\), and smooth functions \(h_Z\) on \([1,2]\) with the following properties for all fixed \(M,j\):
\[
 s-a r^2+c_Z=h_Z(r/Z)+O_M(Z^{-M}),\qquad
 h_Z(u)\longrightarrow b\log u\quad\text{in }C^j([1,2]).
\]
The value errors are uniform over the observed pairs in each octave. Only the smooth functions are differentiated. There are \(O_{A,\epsilon}(Z^\epsilon)\) distinct observed pairs. All comparisons below allow constants depending on the approximation and on the fixed degree. This is a real-variable determinant argument. The approximation is included explicitly because the original observations are discrete. [Pila's account of the determinant method](https://people.maths.ox.ac.uk/pila/ODG.pdf)

Choose all pairs of nonnegative integers \((i,j)\) with \(i+2j\le d\). Write \(m\) for their number, \(D=m(m-1)/2\), and \(I=\sum i\). Here \(m\asymp d^2\), \(I\le dm\), and \(D\asymp d^4\). Use one column for each monomial \(r^i s^j\). At any point with denominators \(B,E\), multiplication of the row by \(B^dE^{\lfloor d/2\rfloor}\) clears every denominator. For a nonzero \(m\)-row determinant this gives the lower bound \(Z^{-A(d+\lfloor d/2\rfloor)m}\). In each row put \(u=r/Z,\ w=s-a r^2+c_Z\). The determinant of the columns \(u^i w^j\) equals \(Z^{-I}\) times the original determinant. Indeed the quadratic translation sends each monomial to itself plus terms of smaller \(w\)-degree inside the same index set, before the scaling by \(Z^{-i}\). The constants \(a,c_Z\) may be irrational. The resulting lower bound is \(Z^{-\Gamma}\), where \(\Gamma=I+A(d+\lfloor d/2\rfloor)m\).

There is at most one observed ordinate for a given \(r\) once \(Z\) is large. Two distinct rational ordinates differ by at least \(Z^{-2A}\), whereas both are within \(O_M(Z^{-M})\) of the same real number. For distinct abscissas, their normalized coordinates have separation at least \(Z^{-2A-1}\).

Take an interval of normalized length \(\delta\) in \([1,2]\). The smooth evaluation determinant of the functions \(u^i h_Z(u)^j\) at \(m\) nodes has absolute value \(O_d(\delta^D)\). Subtract successive rows as divided differences. Their entries of order \(k\) are bounded by the \(k\)th derivative divided by \(k!\), and the removed factor is the Vandermonde product of the nodes. The observed determinant differs from the smooth one by \(O_{d,M}(Z^{-M})\), by multilinearity and bounded normalized entries. Take \(\delta=Z^{-\epsilon}\), reducing to \(0<\epsilon<1\). Choose \(d\) so large that \(\epsilon D>\Gamma+1\). Taking \(M>\Gamma+1\) then forces every such observed determinant to vanish.

It remains to exclude that vanishing for \(m\) distinct nodes. The smooth determinant divided by the Vandermonde stays bounded away from zero, uniformly for ordered nodes in \([1,2]\) and large \(Z\). In the limit the column functions are \(u^i(b\log u)^j\). With \(v=\log u\), a nonzero linear combination has form \(\sum_h e^{hv}Q_h(v)\), where \(h\) ranges over nonnegative integer exponents and \(\deg Q_h\le\lfloor(d-h)/2\rfloor\). It has at most \(m-1\) zeros counted with multiplicity. To prove this, divide by the exponential of the least exponent present and differentiate. The polynomial at that exponent loses one degree, or disappears when constant. The other degrees stay unchanged. Rolle's theorem with multiplicities and induction give the bound, with a single constant as the base case. In particular no confluent evaluation matrix at \(m\) nodes, with the derivative rows inserted at repeated nodes, is singular. Smooth divided differences extend continuously to coincident nodes. Their determinants converge uniformly to the limit determinant by the \(C^{m-1}\) convergence. Compactness of the ordered node simplex gives the claimed lower bound.

It follows that the smooth determinant at distinct rational abscissas has modulus \(\gg Z^{-(2A+1)D}\). Choosing \(M>(2A+1)D+1\) also makes its perturbation smaller than this lower bound. The observed determinant must then be nonzero, contradicting its forced vanishing on a short interval. Each interval contains at most \(m-1\) points and \(O(Z^\epsilon)\) intervals suffice.

An exact arithmetic check evaluates the shear and divided-difference identities on nine genuine directions with distinct denominators. It also evaluates the confluent determinant at one repeated point for 4, 9 and 16 columns. In the nine-column case the normalized determinant equals \(1/158760000\). [Independent exact check](../spacing-new-nov29/audit_rational_directions.py)

## Denominators above polynomial size

At the two actual cutoffs the smooth error is \(O(e^{-c Z})\). For any fixed \(\epsilon>0\) there is an \(\eta_\epsilon>0\) such that, whenever \(2Z\le H\le e^{\eta_\epsilon Z}\), the number of distinct pairs in the same octave with both denominators at most \(H\) is \(O_\epsilon(H^\epsilon)\). This permits denominator bounds of the form \(e^{o(Z)}\) with every fixed counting exponent.

To see this, measure both the scaling factor \(Z\) and the two row denominators against \(H\). The lower bound for a nonzero normalized determinant is \(H^{-I-(d+\lfloor d/2\rfloor)m}\). Distinct normalized abscissas are at least \(H^{-3}\) apart. Choose \(d\) so that \(\epsilon D>I+(d+\lfloor d/2\rfloor)m+1\), and choose \(M\) greater than both \(3D+1\) and \(I+(d+\lfloor d/2\rfloor)m+1\). Taking \(\eta_\epsilon<c/(2M)\) makes the entry perturbation \(O(H^{-2M})\). The same argument on normalized intervals of length \(H^{-\epsilon}\) gives the estimate.

## The two applications

At a genuine lower hit the smooth calculation gives \(F=f(r)+O_M(r^{-M})\) for all \(M\), with
\[
 f(Zu)-(Zu)^2+\log Z+3/4\longrightarrow-\log u
 \quad\text{in every fixed } C^j([1,2]).
\]
The first claim follows directly. The reduced denominators are \((2t+1)/\gcd(2p+1,2t+1)\) for \(r\) and \(4(B-t)/\gcd(2B+1,2t+1)\) for \(F\), since the common odd center and 4 are coprime. This gives a restriction for both denominators allowed to grow as **any fixed power** of \(r\). [Smooth calculation](FullExpansion.md) · [Explicit low-order bound with numerical controls](CentroComum.md)

For the second claim \(B\) is unnecessary. Put \(\lambda=\log\beta\) and \(r=(2p_n+1)/(2t_n+1)\). The first crossing and the prime number theorem give \(r^2\sim\log p_n\sim n\lambda\). More precisely, for the smooth inverse \(U\) of \(v\mapsto e^{2v}/(2\operatorname{li}(e^{2v}))\), the upper part of the calculation gives \(\log p_n=U(r^2)+O_M(r^{-M})\). Taking the logarithm of the exact identity \(2p_n+1=r(2t_n+1)\) yields
\[
 n=\lambda^{-1}\bigl(U(r^2)-\log r-\log(c/2)\bigr)+O_M(r^{-M}).
\]
The smooth expansion \(U(v)=v+1/2+O(1/v)\) with differentiable remainder in this formula leaves \(-\lambda^{-1}\log u\) after the quadratic term and a constant depending on \(Z\) have been removed on \(r=Zu\). Apply the counting lemma with \(s=n\), which has denominator 1. Only a bounded number of octaves of \(r\asymp\sqrt N\) are needed and \(N^A\ll r^{2A}\). Changing the fixed denominator exponent and the arbitrary counting exponent absorbs the constants. Each index counted supplies its own ordered pair \((r,n)\).

For a fixed squarefree part \(d>0\) with \(8d\) nonsquare, the positive solutions of \((2t+1)^2-8d y^2=1\) have centers \((\alpha^n+\alpha^{-n})/2\), where \(\alpha>1\) is the fundamental norm-one unit for that equation. For \(8d\) square there is no positive solution. For \(t_n=2^n-1\), the centers are \(2^{n+1}-1\). Both families therefore satisfy the stated growth law. A new triple may have unrestricted denominators or may lie in the exceptional set. The argument supplies no bound on the largest possible triple. [Mathlib's Pell equation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Pell.html)

