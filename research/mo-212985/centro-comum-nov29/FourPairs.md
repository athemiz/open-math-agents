# A square-root count for two rational directions

At a genuine triangular nonprime prefix \(C(B)=T(t)>0,\ B\ge4\), let \(p\) be the first prime with \(P(p)\ge T(t)\). Define \(r=(2p+1)/(2t+1)\), \(s=(2t+1)/(4(B-t))\). For any fixed reduced-denominator bound \(H\), the number of distinct pairs \((r,s)\) with \(r\le R\) and both denominators at most \(H\) is
\[
 O_H(\sqrt{\log R}).
\]
If the prime cutoff is at most \(X\), the bound becomes \(O_H(\sqrt{\log\log X})\). This includes every exact triple satisfying the denominator restriction. There can be several cutoffs on one direction. [Restrictions on repeats at different cutoffs](../repeticao-direcoes-nov29/Integral.md)

More precisely fix any \(A_0>0\). On \(L\le\log r\le2L\), for all large \(L\) and \(1\le H\le L^{A_0}\), the count is \(O_{A_0}(H^{7/2}\sqrt L)\). In particular the count is \(o(L)\) if \(H\le L^{1/7-\epsilon}\), for fixed \(0<\epsilon<1/7\).

## Four pairs of indices with one difference

Fix the exact denominators \(q,h\le H\) of \(r,s\), respectively. Write \(D=\operatorname{lcm}(q^2,h)\), \(k=D(r^2-s)\), \(z_k=qr\), and \(x_k=\exp(k/D-3/4)\). At all occupied indices \(k\) the integers \(z_k\) satisfy \(z_k/q=g(x_k)\) in the sense of the uniform value expansion
\[
 g(y)=y+\frac{a}{y}+\frac{b\log y+c}{y^3}
       +O\!\left(\frac{(1+\log y)^2}{y^5}\right),\quad
 a=7/16,\ b=3/16,\ c=-35/512 .
\tag{1}
\]
Indeed the earlier expansion gives \(k/D=\log r+3/4-a/r^2-(b\log r+7/32)/r^4+O((1+\log r)^2/r^6)\). Exponentiating and reversing gives (1), with \(c=7/32-3a^2/2\). All implied constants in (1) are absolute. In the shell \(x_k\asymp r\), and \(q/x_k=o(1)\) uniformly, so each large occupied \(k\) determines the integer \(z_k\) uniquely and hence determines \(r,s\). [Expansion at the actual cutoffs](FullExpansion.md)

Set \(W=\lfloor\gamma DL\rfloor\) with an absolute constant \(\gamma>0\) sufficiently small. Consider any four different starts \(k_1<\cdots<k_4\) and a positive common difference \(i\), with all eight entries \(k_j,k_j+i\) occupied in the shell and within an interval of \(W\) integers. Overlap between pairs is allowed. Set \(x=x_{k_1}\), \(\tau_j=(k_j-k_1)/D\), \(\lambda=e^{i/D}\), \(y_j=xe^{\tau_j}\). Both \(\tau_j\) and \(\log\lambda\) are in \([0,W/D]\). For each row put \(U=z_{k_j}/q\), \(V=z_{k_j+i}/q\) and \(\Delta=V-\lambda U\). We will show that the determinant with **integer** rows
\[
 (1,\ z_{k_j}^2,\ z_{k_j}z_{k_j+i},\ z_{k_j+i}^2)
\]
would be nonzero and smaller than one in absolute value.

Define the constants
\[
 d_1=a(\lambda^{-1}-\lambda),\quad
 d_2=b(\lambda^{-3}-\lambda),\quad
 d_3=c(\lambda^{-3}-\lambda)+b\lambda^{-3}\log\lambda.
\]
The expansion (1) at \(y=y_j,\lambda y\) gives
\[
 \Delta=d_1/y+(d_2\log y+d_3)/y^3+
 O\!\left(e^{C W/D}(1+L)^2/y^5\right).
\]
Use first the normalized columns \((1,U^2,UV,V^2)\); their determinant is \(q^{-6}\) times the integer determinant. Replacing the last two by \(U\Delta-d_1,\Delta^2\) preserves its value by elementary column operations. Multiply columns two, three and four by \(x^{-2},x^2,x^2\). Write \(E\) for the resulting determinant, which is \(x^2q^{-6}\) times the integer determinant. Its rows, entry by entry, equal
\[
 \big(1,\ e^{2\tau},\ e^{-2\tau}(d_2\log x+d_3+a d_1+d_2\tau),\
             d_1^2e^{-2\tau}\big)
 + O\!\left(e^{C W/D}(1+L)^C x^{-2}\right).
\tag{2}
\]
For the third column multiply \(U\Delta\) to order \(y^{-2}\), including the term \(a d_1/y^2\). For the fourth use \(\Delta^2=d_1^2/y^2+O(e^{CW/D}(1+L)^C/y^4)\). Since \(y\ge x\), these estimates remain uniform after the column scaling.

## The leading determinant has a sign

The absolute determinant of the main rows in (2) is
\[
 |d_2d_1^2|\ \left|\det(1,e^{2\tau},\tau e^{-2\tau},e^{-2\tau})\right|.
\]
Here \(|d_1|\gg D^{-1}\) and \(|d_2|\gg D^{-1}\) since \(i\ge1\). To bound the last determinant put \(w_j=e^{2\tau_j}\) and multiply each row by \(w_j\). Up to column permutation and a factor \(1/2\), the matrix has columns \(1,w,w^2,\log w\). Its determinant is the Vandermonde of the \(w_j\) times the third divided difference of \(\log\), equal to \(1/(3\xi^3)\) for some \(\xi\) between the extreme \(w_j\). Each difference of distinct ordered nodes is at least \(2/D\), since the \(\tau_j\) differ by at least \(1/D\). Also \(1\le w_j\le e^{2W/D}\). Dividing back the four row factors gives the lower bound
\[
 c_1 D^{-9}\exp(-14W/D)
\]
for the absolute determinant of the main rows in (2).

Every main entry in (2) is \(O(e^{CW/D}(1+L)^C)\). Expansion of the four-row determinant gives an absolute error \(O(e^{C'W/D}(1+L)^{C'}x^{-2})\), and the same upper bound without \(x^{-2}\) applies to \(|E|\). Since \(D\le H^3\le L^{3A_0}\), \(q\le L^{A_0}\) and \(x\gg e^L\), choosing \(\gamma\) small enough gives both \(E\ne0\) and \(q^6x^{-2}|E|<1\) throughout large shells. This contradicts integrality. The argument uses only value bounds at occupied indices.

## Counting

In each length-\(W\) interval every positive difference occurs at most three times among the occupied indices. If there are \(m\) indices then \(\binom m2\le3(W-1)\). All indices of the shell lie in an interval of length \(O(DL)\), hence a bounded number of such windows suffices. The count for one denominator pair is \(O(\sqrt{DL})\). As \(D\le q^2h\), summing over \(q,h\le H\) costs at most \(O(H^{7/2}\sqrt L)\). For fixed \(H\), add dyadic shells in \(\log r\) to obtain the first estimate. At large first crossings \(r^2\sim\log p\), giving the cutoff estimate. [Four-index restriction with no repeated difference in shorter windows](HermiteWindows.md) · [Exact determinant checks](check_four_pairs.py)
