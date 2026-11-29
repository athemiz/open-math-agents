# Prime factors outside a fixed finite set

Let \(Y=T(t)=P(p)=C(B)\) at a genuine triple, where \(T(x)=x(x+1)/2\), \(P(x)\) sums the primes through \(x\), and \(C(x)=T(x)-P(x)\). Divide \(B-t,B+t+1,p-t,p+t+1\) by their common gcd \(G\) to obtain positive integers \(h,J,D,E\). Thus \(h+E=J+D\), the four integers are primitive, and \(Q=P(B)C(p)/G^4=hJDE/4\). For finite fixed \(S\) containing 2, write \(n_{S'}\) for the part of \(n\) left after removing the full power of every prime of \(S\). [Endpoint identities and estimates](TresPrimosNoProduto.md)

For each \(0<\delta<1\), every sufficiently large triple satisfies
\[
                              Q_{S'}\ \ge E^{1-\delta}.
\]
In particular, along any sequence of triples with \(B\) tending to infinity, the largest prime factor of \(Q\) tends to infinity, and \(\liminf\log Q_{S'}/\log Q\ge1/4\). If \(h\) stays bounded this last lower bound increases to \(3/8\). The height threshold for the first assertion depends on \(S,\delta\).

## A four-form application of the subspace theorem

Take the primitive vector \(\mathbf x=(h,J,D)\). The four fixed forms \(X_1,X_2,X_3,X_2+X_3-X_1\) are in general position: each three have determinant of absolute value one. At every place use all four forms. With \(|\ell|_\ell=1/\ell\), their product over the ordinary place and all primes of \(S\) equals
\[
                 hJDE\prod_{\ell\in S}|hJDE|_\ell=(4Q)_{S'}=Q_{S'}.
\]
For genuine large triples \(h<J<D<E<3D/2\), so \(D=\|\mathbf x\|_\infty\). The inequality \(Q_{S'}<E^{1-\delta}\) implies that the product is at most \(2\|\mathbf x\|_\infty^{4-3-\delta}\). Schlickewei's theorem with four forms and three coordinates places all such vectors in finitely many proper rational linear subspaces. The theorem provides no numerical height for those subspaces. [Schlickewei's theorem, Evertse's formulation, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1)

No fixed rational plane can contain triples with unbounded \(B\). In fact \(R=J/h>4\log B-7\) and \(D/J\ge\sqrt{R-4}/4-1/2\). If a fixed equation \(c_1h+c_2J+c_3D=0\) holds along such a sequence, division by \(D\) forces \(c_3=0\), and division by \(J\) forces \(c_2=0\). Positivity of \(h\) forces \(c_1=0\). This eliminates each exceptional subspace. For an individual known plane with integer coefficients of maximum absolute value \(L\ge1\), one can already exclude it whenever \(R>4+16(2L+1/2)^2\): if \(c_3\ne0\) the relation gives \(D/J<2L\), and if \(c_3=0,\ c_2\ne0\) it gives \(R\le L\). [Separation of the factors](TresPrimosNoProduto.md) · [Bound on the lower ratio](../escala-do-complemento/README.md)

We have \(Q\le E^4/4\) and \(E\to\infty\), which implies the \(1/4\) bound by letting \(\delta\) decrease to zero. The estimate \(16hDE/J^3=1+O(\log R/R)\), together with \(E/D\to1\), gives \(E\asymp hR^{3/2}\), \(Q\asymp h^4R^4\), and \(E^4\asymp QR^2\). In particular when \(h\) is bounded, \(\log E/\log Q\to3/8\). Taking \(S\) to contain all primes up to any prescribed constant proves the largest-prime assertion.

## Effective bounds when one more factor is included

For **each** of the three positive integers
\[
                 L_1=J-h=E-D,\quad L_2=D-h=E-J,\quad L_3=J+D=E+h
\]
there are effective positive constants \(c,\kappa\) depending on \(S\) and the choice of form for which
\[
                       Q_{S'}(L_i)_{S'}\ \ge c(4Q L_i)^\kappa .
\]
Apply the effective estimate of Bugeaud, Evertse and Győry to the product of the four original forms and \(L_i\). Its five distinct rational linear factors span three dimensions. For each choice of \(L_i\), its two displayed representations give two triples of linearly dependent forms with all coefficients nonzero. These triples share \(L_i\) and together contain all five factors. The graph in the authors' condition (2.13) is therefore connected. Theorem 2.10 applies to the primitive point \((h,J,D)\). The part outside \(S\) of the product \(4QL_i\) is exactly the left side. In particular the theorem bounds simultaneous smoothness of \(Q\) with any one of \((2t+1)/G,(p-B)/G,(p+B+1)/G\) effectively. [Bugeaud, Evertse and Győry, §2.3 and Theorem 2.10](https://irma.math.unistra.fr/~bugeaud/travaux/BuEvGy-AAdef.pdf#page=12)

## The upper complement alone when the common scale is large

There is a separate effective bound that only uses \(N=(DE)_{S'}=(C(p)/G^2)_{S'}\). It follows from the closeness of the two upper factors. For \(R\ge2^{16}\) put \(K=\max(1,\log E/\log2)\) and \(m=|S|+1\). One may take
\[
 C_S=2\cdot30^{m+3}m^5\prod_{\ell\in S}\max(1,\log\ell).
\]
Then any genuine triple requires
\[
           \tfrac12\log R-\log5
             < C_S(1+\log K)(1+\log N).
\]
Indeed, \(D/J>\sqrt R/5\) gives \(0<E/D-1=(J-h)/D<5/\sqrt R\). Write \(E/D\) as a product of powers of the fixed primes in \(S\) and the positive rational \(\eta=E_{S'}/D_{S'}\). The prime exponents have absolute value at most \(K\). The last exponent is one, and the logarithmic height of \(\eta\) is at most \(\log N\). Omit bases with zero exponent and omit \(\eta\) if it is one. Matveev's real-field estimate over the rationals gives \(\log|E/D-1|>-C_S(1+\log K)(1+\log N)\). The displayed \(C_S\) bounds the theorem's constant for every remaining subset of the bases. [Matveev's original theorem](https://www.mathnet.ru/eng/im314) · [Multiplicative formulation, Theorem 2.1](https://doi.org/10.1016/j.jnt.2020.05.005)

For example, fix \(A\ge0\). On the whole family \(h\le R^A\), we have \(E<hR^{3/2}\le R^{A+3/2}\). Substitution shows that, above a computable threshold depending only on \(A,S\),
\[
                 N\ \ge\ \exp\!\left(c_{S,A}\frac{\log R}{\log\log R}\right)
\]
with an effective \(c_{S,A}>0\). Hence for bounded \(h\), the largest prime of the normalized **upper complement alone** exceeds any fixed bound at effectively large \(R\). For a prescribed bound, insert all primes up to it in \(S\) and use \(N=1\) in the explicit inequality. This includes the families \(h=1,2\), and does not require any particular factorization of the lower prime sum.

## A numerical consequence for products with at most two prime factors

Combining two earlier explicit inequalities gives a separate statement in the small-\(h\) case. A second triple with at most two distinct primes in \(Q\) must have **\(\log p>184\)**. With at most one distinct odd prime in \(Q\), it must have **\(\log p>292\)**. Indeed the support bounds give \(h\le2\) and \(h=1\), respectively. For \(d=(2t+1)/G,\ s=(2p+1)/G,\ v=\log p\), the reciprocal share bounds give \(d<4hv\) and \(s^2/d^2<v\). Hence
\[
          50{,}000{,}000 < C(p)/G^2=(s^2-d^2)/8<2h^2v^3.
\]
These numerical thresholds use the previously verified primitive complement bound. The fixed-set theorem above allows any number of primes in \(S\). [Primitive complement bound](../escala-do-complemento/README.md) · [Small-support theorem](TresPrimosNoProduto.md)
