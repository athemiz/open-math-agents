# A refinement to the exponent 239/400

Under the Riemann zero theorem, the count in the preceding note can be reduced to

\[
                       N(X)\ll X^{239/400}(\log X)^{C}
\]

for some absolute \(C\). This uses a broad-band smooth approximation retaining low zeta zeros, and a quadratic approximation inside regular blocks. The notation, the maximal second moment, the debt procedure and the weighted count by normal sizes are those of the preceding note. [Three-fifths proof and the Riemann input](ThreeFifths.md)

Use the following powers, and write \(L^C\) for unspecified fixed powers as before:

\[
\begin{array}{c|c}
\text{Quantity} & \text{Value}\\ \hline
W & X^{0.4025}\\
H_0 & X^{0.29875}\\
Y & X^{0.2987}\\
\eta & X^{-0.097}\\
\delta & X^{-0.030}\\
T_0 & X^{0.165}\\
\epsilon & X^{-0.527}L^{C_2}
\end{array}
\]

Here \(Y\) is the mesh for rate increments, \(\delta\) is the relative short-interval threshold for the quadratic approximation, \(T_0\) is a height in the explicit formula, and \(C_2\) is fixed sufficiently large.

## Smooth approximation and its derivatives

Work on a fixed multiplicative band of scale \(Z\asymp X\) or \(Z\asymp X/\sqrt L\), with left endpoint \(A\). Each choice covers, with a fixed margin, respectively the upper arguments or the lower arguments for all \(x\in[X/2,4X]\). Let \(\theta(x)=\sum_{p\le x}\log p\), and define

\[
\theta_0(x)=x-\sqrt x-\sum_{|\Im\rho|\le T_0}x^\rho/\rho,\qquad
w(x)=x/\log x.
\]

Write

\[
 P_0(x)=P(A)+w(x)\theta_0(x)-w(A)\theta(A)
                  -\int_A^x w'(u)\theta_0(u)\,du.
\]

This choice of constant retains the exact partial summation identity

\[
 P(x)-P_0(x)=w(x)(\theta(x)-\theta_0(x))-
             \int_A^x w'(u)(\theta(u)-\theta_0(u))\,du.             \tag{1}
\]

The Riemann hypothesis gives \(\psi(x)=x+O(\sqrt x\log^2 x)\). Hence \(\psi(x)-\theta(x)=\sqrt x+O(x^{1/3}\log^C x)\) by isolating the prime squares as \(\theta(\sqrt x)\) and summing over exponents at least three. The truncated explicit formula at height comparable to \(Z^2\) gives

\[
 \theta(x)-\theta_0(x)=-\sum_{T_0<|\Im\rho|\le T}x^\rho/\rho
                        +O(Z^{1/3}L^C).
\]

The tail in this equation has squared integral in the variable \(\log x\) at most \(Z T_0^{-1}L^C\). Indeed the same bump and zero-count argument as in the maximal short-interval lemma bounds the integral on a dyadic band \(G\) by \(Z G^{-1}L^2\), and the triangle inequality for the square-root integral norm sums these estimates. Thus the integral term in (1) is \(O(Z^{3/2}T_0^{-1/2}L^C+Z^{4/3}L^C)\) uniformly. [Maximal second moment and explicit formula](ThreeFifths.md)

Suppose we have intervals \(J_i\) of lengths \(\asymp D\) with disjoint interiors on this band, where \(D=W\) if \(Z\asymp X\), or \(D\asymp W/\sqrt L\) on the lower band. Put \(U=Z/D\asymp X/W\). In the proof of the maximal lemma, for \(T_0/2\le G\le U\) take the maximum of the zero sum \(F_G\) itself on each logarithmic interval and use a Sobolev neighborhood of radius \(1/U\) with \(F_G,F_G'\). The sum of squared maxima is at most \(Z(U/G+G/U)L^2\). For \(G>U\), use a radius \(1/G\), giving \(ZL^2\). Summing over the bands by the norm triangle inequality gives

\[
 \sum_i \sup_{x\in J_i}
 \left|\sum_{T_0<|\Im\rho|\le T}x^\rho/\rho\right|^2
                  \ll (ZU/T_0)L^C.
\]

Thus, with exceptions in \(O((U/T_0)X^{0.054}L^C)\) intervals, (1) gives \(|P-P_0|\ll Z^{3/2}X^{-0.027}L^C\) throughout the interval. The error on the integral and the prime-power error are smaller than this threshold. The bound is valid on any such disjoint intervals, including the actual lower images of the regular upper blocks.

The approximant is smooth on the whole band, regardless of these exceptions. Derivatives of orders \(0\le j\le3\) in \(\log x\) of \(x^{-2}(P_0(x)-I(x))\) are \(O(Z^{-1/2}T_0^j L^C)\). For \(j=0\), use \(|\theta_0(x)-x|\ll \sqrt Z L^C\), the anchoring constant in (1), and the unweighted prime number estimate. For \(j\ge1\), use \(\frac{d}{dx}P_0(x)=w(x)\theta_0'(x)\). In the derivative of order \(j\) of the zero sum, the absolute sum is bounded by \(\sqrt Z\,L^C T_0^j\), using the number of zeros up to \(T_0\). This also bounds the differentiated expression after multiplying by the smooth weights and \(x^{-2}\).

Use an upper and a lower copy \(P_0^U,P_0^D\) on the two bands. Define

\[
 S_0(\log x)=x/\sqrt{2P_0^U(x)},\qquad
 R_0(\log x)=x/b_0(x),\quad T(b_0)-P_0^D(b_0)=P_0^U(x).
\]

There is a unique solution \(b_0\) in the fixed enlarged lower band, with \(b_0\asymp X/\sqrt L\), because the leading equation with \(I\) has this property and the lower derivative is \(\asymp X/\sqrt L\) throughout the band. By substitution and differentiation, the differences from the original smooth rates \(S,R\) have derivatives of order \(j\le3\) bounded by \(X^{-1/2}T_0^j L^C\). For the implicit rate, this follows by normalizing the implicit equation by \(X^2/L\) in logarithmic coordinates, where the derivative in \(\log b_0\) is between fixed constants. Subtracting the original and perturbed equations first bounds the difference without derivatives. Differentiating through order three bounds each difference by the corresponding remainders in the normalized prime sums and products of the lower-order differences with derivatives of the original smooth functions. These derivatives are \(L^{O(1)}\), and the perturbed derivatives have the same bound since \(X^{-1/2}T_0^3=X^{-0.005}\). The resulting lower-order terms are within the claimed estimates. In particular \(S_0'\asymp L^{-1/2}\), and \(R_0=f_0(S_0)\) with \(f_0'=1+O(L^{-1})\), \(-f_0''\asymp L^{-3/2}\) and \(f_0'''=O(L^{-2})\). The changes from the original \(f\) derivative bounds are smaller than every fixed inverse power of \(L\), by the chain rule and the bound for \(S_0'\).

On intervals with the pointwise error in (1) at both cutoffs, the actual rates satisfy

\[
a_1(p)=S_0(\log p)+O(\epsilon),\qquad
a_2(p)=R_0(\log p)+O(\epsilon).
\]

This uses inversion of \(T-P_0^D\) at the genuine lower cutoff and the \(O(B(p))\) cutoff excess. Only actual points with both arguments in the corresponding good intervals are used.

## Good blocks give a smaller determinant

Partition the main band into blocks of width \(W\); discard an incomplete final block, which costs \(O(1+W/H_0)\) of the separated starts. Use upper auxiliary cells of length \(\asymp H_0\) and lower auxiliary cells of length \(\asymp H_0/\sqrt L\). Declare a cell irregular when the maximal Mangoldt discrepancy over subintervals exceeds \(\delta\) times the cell length. The maximal moment bounds the number in each mesh by \(O(X/(H_0^2\delta^2)\cdot L^C)\). Discard whole upper blocks meeting an irregular upper auxiliary cell. The image of each remaining block has width \(\asymp W/\sqrt L\) by the upper prime-count estimate, and these images have disjoint interiors. Discard those meeting an irregular lower auxiliary cell. A cell marks only \(O(1)\) such images. For any gap group with starts \(H\)-separated, \(H_0\le H\le W\), the cost is

\[
 O(X^{1+0.4025-3(0.29875)+0.060}L^C)=O(X^{0.56625}L^C).
\]

Also discard the upper blocks or their lower images where (1) failed to give the enhanced uniform approximation. Since their number is \(O((X/W)X^{-0.165+0.054}L^C)\), the cost for starts is \(O(X^{1-0.29875-0.165+0.054}L^C)=O(X^{0.59025}L^C)\).

In a surviving block, any upper subinterval of length \(u\) has Mangoldt discrepancy \(O(\delta(u+H_0))\) by summing magnitudes on complete and incomplete auxiliary cells. On the lower image, replace \(H_0\) by \(H_0/\sqrt L\). Prime powers contribute only \(L^{O(1)}\) terms, since \(W\) and \(W/\sqrt L\) are below the respective square-root scales. Removing them and freezing the weights converts the estimates to prime counts, or to nonprime counts by subtraction from the number of integers. The freezing error on the full block is \(O(W L^C/X)\) relative, smaller than \(\delta\). In particular, let \(p_0\) be the first hit in the block, with lower cutoff \(B_0\). For any later hit give its differences in the genuine prime and nonprime counts the names \(k,j\), and put \(\rho_P=1/\log p_0\), \(\rho_C=1-1/\log B_0\). Partial summation across the subinterval counts gives

\[
\begin{aligned}
P(p)-P(p_0)&=p_0 k+\frac{k^2}{2\rho_P}+O(\delta W^2 L^C),\\
C(B)-C(B_0)&=B_0 j+\frac{j^2}{2\rho_C}+O(\delta W^2 L^C).
\end{aligned}                                                    \tag{2}
\]

For example, for an upper interval of length \(u\) the sum of the offsets \(p-p_0\) is \(\rho_P u^2/2+O(\delta W^2L^C)\), and \(u=k/\rho_P+O(\delta W L^C)\). This also handles short spans \(u<H_0\), since the error is measured on the full block. Lower nonprime offsets follow from the identical partial-summation formula. Parity at the cutoff has no effect on the stated errors.

Using \(P(p)=T(t)=C(B)\), Taylor expansion of the triangular inverse and the second line of (2) now give

\[
\Delta t=a_1(p_0)k+\alpha k^2+O(\delta W^2 L^C/X),\qquad
j=a_2(p_0)k+\beta k^2+O(\delta W^2 L^C/X),
\]

where \(|\alpha|+|\beta|\ll L^C/X\). Indeed the triangular cubic term is \(O(W^3 L^C/X^2)\). For \(j\), first the elementary bound \(j=a_2(p_0)k+O(W^2L^C/X)\) follows from the exact first-order sum increments. Replace \(j^2\) in (2) by \(a_2(p_0)^2 k^2+O(W^3L^C/X)\), then divide by \(B_0\). In the integral determinant of three difference vectors from the anchor, subtract the linear multiples of the first column. The two quadratic main columns are proportional to the column of squares of the rank differences. The determinant therefore contains at least one error column and is \(O(\delta W^5L^C/X^2)=o(1)\). Thus the tuples are coplanar. As in the preceding note, the area parameter \(K=C W^3L^2/X=X^{0.2075}L^{O(1)}\) bounds the normal and gives \(O(1+K/r)\) hits per block for a normal shell \(r\).

## Three separated starts force a small normal derivative

Consider three starts \(p_0<p_1<p_2\) of the same gap group inside such a block. Each segment has length at least \(H_0\), and its lower image length is comparable to the upper length divided by \(\sqrt L\), from the prime counts and the exact masses. Let \(k_i,j_i,h_i\) be the increments of the prime rank, nonprime rank and triangular index in the two successive segments. If \(\overline p_i,\overline B_i\) denote the mean upper primes and lower nonprimes, the good auxiliary cells imply

\[
\overline p_2-\overline p_1
  =\frac{k_1+k_2}{2\rho_P}+O(\delta(k_1+k_2)L^C),\quad
\overline B_2-\overline B_1
  =\frac{j_1+j_2}{2\rho_C}+O(\delta(j_1+j_2)L^C).
\]

Indeed on each segment, the mean is its physical midpoint up to \(O(\delta L^C)\) times its own length by partial summation and the subinterval estimate. The sum of the two segment lengths is estimated from the sum of their rank increments. This argument is uniform in the ratio of their lengths.

Put \(q_i^t=h_i/k_i\), \(q_i^j=j_i/k_i\), and let \(v_i=(t_{i-1}+t_i+1)/2\). The exact mass identities give

\[
\begin{aligned}
(q_2^t-q_1^t)v_2 &=\overline p_2-\overline p_1-q_1^t(v_2-v_1),\\
(q_2^j-q_1^j)\overline B_2
 &=\overline p_2-\overline p_1-q_1^j(\overline B_2-\overline B_1).
\end{aligned}
\]

Here \(v_2-v_1=(h_1+h_2)/2\). All individual secants are within \(O(W L^C/X)\) of \(a_1(p_0)\) or \(a_2(p_0)\) as appropriate, and the denominators \(v_2,\overline B_2\) differ from \(\sqrt{2P(p_0)+1/4},B_0\) by \(O(W L^C)\). Substitution and division by \(k_1+k_2\) give, respectively, the main terms

\[
 \frac{\rho_P^{-1}-a_1(p_0)^2}{2\sqrt{2P(p_0)+1/4}},
 \qquad
 \frac{\rho_P^{-1}-a_2(p_0)^2/\rho_C}{2B_0}
\]

with errors \(O(\delta L^C/X)\). The main terms equal \(S_0'(\log p_0)/(2p_0\rho_P)\) and \(R_0'(\log p_0)/(2p_0\rho_P)\) up to the same errors, by the rate formulas of the previous note, the global square-root prime number estimate, and the power bound \(O(X^{-1/2}T_0 L^C)\) for the first derivative perturbations. The first main term is positive of order \(\sqrt L/X\), by the earlier calculation for \(S'\). So a collinear block cannot contain three separated starts. If the normal is \(n=(A,D,E)\) in shell \(r\), the secants satisfy \(D(q_2^t-q_1^t)+E(q_2^j-q_1^j)=0\). It follows that

\[
\left|\frac{D+E f_0'(S_0(\log p))}{r}\right|\ll \delta L^C
\]

at the first start, and at every start in this block since the logarithmic span is \(O(W/X)\) and the smooth derivatives are bounded. Blocks with at most two separated starts cost \(O(X/W)\) in total.

## Summation with enhanced precision

For \(H>W\) use spacing. For \(H\le X^{0.097}\) use the pointwise regular mesh \(X^{1/2}L^{30}\) and the earlier rational-slope estimate. Between \(X^{0.097}\) and \(X^{0.25}\) use mesh size \(X^{0.32}\); its logarithmically irregular cells number \(O(X^{0.36}L^C)\), so the bound is \(L^C(X^{0.32}H+H^2+X^{0.36}(1+X^{0.32}/H))\). From \(X^{0.25}\) to \(H_0\), use mesh size \(Y=X^{0.2987}\) with \(O(X^{0.4026}L^C)\) irregular cells. The corresponding bound is \(L^C(YH+H^2+X^{0.4026}(1+Y/H))\). These costs are all \(O(X^{0.5975}L^C)\).

For the remaining gap groups, apply the rate increments and weighted debt from the three-fifths proof with mesh size \(Y\) and derivative threshold \(\eta\). The same proof applies to \(S_0,R_0\), since their first derivative perturbations are absorbed by the baseline \(X^{-1/4}\) in the error parameter. Thus the discarded starts cost \(O(X^{1-2(0.2987)+2(0.097)}L^C)=O(X^{0.5966}L^C)\). The smooth dual count (5) also applies with \(f_0\), since its first three derivative bounds are the same as for \(f\).

The near-tangent length bound remains \(O(L^C(\epsilon\eta r^3+\sqrt\epsilon\,r^{1+\xi}))\) in shell \(r\). The rounding term sees only possible normals with stationary discrepancy \(O(\eta^2 L^C+\epsilon)\), so it costs \(O(L^C(\eta^2K^3+K^{1+\xi}))\) after the area weight and summation, by the uniform dual count. The main length term is \(L^C(X/W)(\epsilon\eta K^3+\sqrt\epsilon K^{1+\xi})\). Its first exponent is \(0.5975-0.527-0.097+0.6225=0.596\) and the second is less than \(0.5975\) for any sufficiently small fixed \(\xi>0\).

The transverse shells range only from \(\eta\) up to \(O(\delta L^C)\) by the three-start calculation. The identical dual-discrepancy and genuine monotonicity calculation now costs \(O(L^C(\delta K^3+K^{1+\xi}/\eta))\), with first exponent \(0.5925\) and the second smaller. After summing the logarithmically many gap groups and including the last hit, the result follows. [Dual-normal count and weighted block summation](ThreeFifths.md)
