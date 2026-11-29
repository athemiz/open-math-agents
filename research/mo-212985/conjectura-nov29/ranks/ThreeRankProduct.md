# A product of the three ranks that is exactly square at 28

Let a common value have triangular index \(t\), prime rank \(i\) and positive nonprime rank \(j\). Set \(d=2t+1-2j\). At 28 the indices are \((t,i,j)=(7,5,5)\), so \(jd=i^2=25\). Every other possible triple must satisfy
\[
             1+\frac{2}{5\log B}<\frac{jd}{i^2}<\frac{16}{15},
             \qquad B=\text{last nonprime summand}.
\]
Consequently **28 is the only triple for which the reduced denominator of \(jd/i^2\) is at most 15**. It is also the only triple with either \(jd\mid i^2\) or \(i^2\mid jd\). The ratio approaches 1 from above at large height.

## Uniform inequalities at the two true cutoffs

Every prospective second triple has \(b=B>45{,}500{,}250{,}000{,}000\). Write \(q\) for the last prime and \(y\) for the common mass. Put \(x=\sqrt{8y+1}/2\), \(L=\log b\), \(\ell=\log q\), \(s=1/L\), \(h=1/\ell\), \(z=x/b\), and \(J_0=j/b\). The bounds proved for the true interpolated ranks apply in particular at exact endpoints. They give \(31<L<\ell<1.07L\) and \(0.97\sqrt\ell<q/b<\sqrt\ell\). For \(w=\log a\) with \(a\ge b\), the explicit prime-count bounds are
\[
 w^{-1}+w^{-2}+2w^{-3}<\pi(a)/a<w^{-1}+w^{-2}+2.3w^{-3}.
\]
The corresponding bounds for \(2P(a)/a^2\) have coefficients \(1,1/2,1/2,c\) in degrees 1 through 4, with \(c=0.3\) for the lower bound and \(c=1.325\) for the upper. Also \(1/a<1/(200w^2)\). [Explicit input and rank notation](ThreeRankDirections.md) · [Prime-count bounds](https://arxiv.org/pdf/1703.08032) · [Prime-sum bounds](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Put \(u=1-j/x=1-J_0/z\). The desired ratio factors exactly:
\[
          \frac{j(2x-2j)}{i^2}=2u(1-u)\frac{x^2}{i^2}.
\]
At these endpoints \(z^2=1-2P(b)/b^2+1/b+1/(4b^2)\) and \(J_0=1-\pi(b)/b\). Directly,
\[
 1-0.5s-0.5s^2<z<1-0.5s-0.36s^2.
\]
For the lower bound subtract the square of the left endpoint from the lower bound for \(z^2\); the result is at least \(0.25s^2-s^3-1.575s^4>0\). For the upper bound use \(1/b+1/(4b^2)<0.006s^2\), giving \(z^2<1-s-0.494s^2\), below the square of the right endpoint.

Since \(J_0<1-s-s^2\) and \(z<1\), these bounds imply \(u>0.5s+0.5s^2\). For the opposite inequality, \(z-J_0<0.5s+0.64s^2+2.3s^3<0.5s+0.72s^2\). Dividing by the lower bound for \(z\) gives \(u<0.5s+1.02s^2\): the product of the latter expression with \(1-0.5s-0.5s^2\) exceeds \(0.5s+0.72s^2\) for \(s<1/31\). Thus \(0<u<1/2\). The function \(2u(1-u)\) increases there. Substitution at the lower endpoint, and use of \(2u^2>0.5s^2\) at the upper bound, give
\[
       s+0.4s^2<2u(1-u)<s+1.54s^2.
\]

At the upper prime, \(x^2=2P(q)+1/4\) and \(i=\pi(q)\). The same explicit polynomials imply \(h+0.49h^2<x^2/q^2<h+0.52h^2\) and \(h+0.995h^2<i/q<h+h^2+2.3h^3\). Hence
\[
               \ell-1.65 < x^2/i^2 < \ell-1.35 .
\]
Indeed, for \(0<h<1/31\),
\[
 (1-1.65h)(1+h+2.3h^2)^2<1+0.49h,
 \qquad (1-1.35h)(1+0.995h)^2>1+0.52h .
\]
The first polynomial is at most \(1+0.35h+2.3h^2\); the second exceeds \(1+0.64h-1.70h^2-1.34h^3\).

The lower estimate exceeds \(L\), since \(q/b>0.97\sqrt{31}>5.3\) and \(\log(5.3)>1.65\). The latter follows already from the first four positive terms of the logarithm's atanh series with argument \(43/63\). For the upper estimate use \(\ell-L<\tfrac12\log(1.07L)\). Concavity of the logarithm at 38 gives
\[
 \tfrac12\log(1.07L)-1.35
 \le \tfrac12\log(40.66)+(L-38)/76-1.35
 < L/76+0.01<0.014 L.
\]
Here \(\log(40.66)<3.72\), for example by the first eleven terms of the exponential series. Together the two factors give the claimed lower bound and the strict upper bound \((1+1.54/31)\times1.014<16/15\). Every rational strictly greater than one with positive reduced denominator at most 15 is at least \(16/15\). The divisibility assertions follow since the ratio and its reciprocal are both nonintegral.

For the asymptotic size, the expansions for \(\pi(b),P(b)\) give \(2u(1-u)=L^{-1}+5/(4L^2)+O(L^{-3})\), and at the upper prime \(x^2/i^2=\ell-3/2+O(1/\ell)\). Since \(\ell=L+\tfrac12\log L+O((\log L)/L)\), their product is
\[
      1+\frac{\tfrac12\log L-\tfrac14}{L}
          +O\!\left(\frac{\log L}{L^2}\right).
\]
This necessary inequality leaves room for an isolated triple with a large reduced denominator. [Finite coverage and the ranks at 28](../contraexemplo/README.md)
