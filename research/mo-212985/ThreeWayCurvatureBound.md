# Counting three-way coincidences at the exponent \(2/3\)

Let \(P(x)=\sum_{p\le x}p\), \(T(t)=t(t+1)/2\), and \(C(b)=T(b)-P(b)\) for integral \(b\). Count coincidences \(P(p)=T(t)=C(b)\) with \(p\) prime and \(b\) the last nonprime summand. Write \(L=\log X\) and
\[
 V=V(L)=L^{3/5}(\log L)^{-1/5}.
\]
Unconditionally, the number with \(X\le p<2X\) is
\[
                    O\bigl(X^{2/3}\exp(-0.001V)\bigr). \tag{1}
\]
In particular, if \(s\) ranges over the positive values common to all three sequences, then
\[
                              \sum_s s^{-1/3}<\infty. \tag{2}
\]
This gives convergence at the boundary exponent. It still permits isolated coincidences.

## Short-interval input and choices away from the critical scale

Define the canonical lower cutoff \(B(x)=\min\{b:C(b)\ge P(x)\}\), the real center \(v_1(x)=\sqrt{2P(x)+1/4}\), and the ratios
\[
                     a_1(x)=x/v_1(x),\qquad a_2(x)=x/B(x).
\]
The prime number theorem with error and summation by parts give, uniformly on fixed multiplicative bands,
\[
 \frac{2P(x)}{x^2}=\frac{1}{\log x}+\frac{1}{2(\log x)^2}
                         +O((\log x)^{-3}). \tag{3}
\]
In particular \(v_1(x),B(x)\asymp X/\sqrt L\) when \(x\asymp X\). [Bellotti, estimate for \(\pi-\operatorname{li}\), p. 3](https://arxiv.org/pdf/2306.10680#page=3)

Use a geometric mesh of ratio \(1+X^{\theta-1}\) with cells of widths \(\asymp Y=X^\theta\). Call a cell irregular when its Mangoldt sum differs from its width by more than the width divided by \(L^{12}\). The number of irregular cells is \(O_\varepsilon(X^{\mu-\theta+\varepsilon})\) for the rows of the table below. The pointwise row has no irregular cells for large \(X\). Here and below a fixed enlargement of the multiplicative band costs \(O(1)\) applications.

For this input, apply Gafni–Tao to intervals of length \(x/\tau\), with \(\tau=X^{1-\theta}\). Truncating their explicit formula at height \(\asymp\tau L^{17}\), away from zero ordinates, gives an error \(O((X/\tau)L^{-13})\). Lemma 2.1 bounds the sum over a fixed strip sufficiently near real part 1 by a smaller error. Split the remaining real parts into fixed strips of sufficiently small width. Lemma 2.2 eliminates strips whose base \(\sigma\) has zero-density majorant \(A_0(\sigma)<1/(1-\theta)-10^{-5}\). Lemma 2.3 bounds the exceptional measure for the other strips, by Markov's inequality at threshold \((X/\tau)L^{-12}\), with exponent at most \(\mu+\varepsilon\), where
\[
 \mu=\max\left(
 1-\theta,\ 
 \sup_{\substack{1/2\le\sigma<1\\ A_0(\sigma)\ge 1/(1-\theta)-10^{-5}}}
 \bigl((1-\theta)(1-\sigma)A_0(\sigma)+2\sigma-1\bigr)
 \right). \tag{4}
\]
The first term bounds the contribution from real parts below \(1/2\), using the total count of zeros. The truncation and the shrinking Markov threshold cost fixed logarithmic powers only. To pass to the mesh, move an irregular start by at most a small constant times \(Y/L^{15}\). The Mangoldt discrepancy changes by \(O((1+Y/L^{15})L)\) from the two ends, so the violation persists at half the threshold. These intervals about the mesh starts are disjoint. Dividing the measure bound by their lengths proves the stated count of irregular cells. For \(\theta>17/30\), the Guth–Maynard majorant \(30/13\) and Lemma 2.2 instead eliminate all strips away from the right edge with a fixed power saving. The pointwise row thus holds at this logarithmic precision. [Gafni–Tao, Table 1 and Lemmata 2.1–2.3](https://arxiv.org/html/2505.24017v1), [Guth–Maynard, Corollary 1.3 and zero-density estimate](https://arxiv.org/abs/2405.20552)

For reproducibility, the successive breakpoints in (4) are
\[
 \frac12,\frac7{10},\frac{19}{25},\frac{127}{167},\frac{13}{17},
 \frac{17}{22},\frac{41}{53},\frac79,\frac{1867}{2347},
 \frac78,\frac{91}{100},1.
\]
On the corresponding ranges one may use the respective majorants
\[
 \frac{30}{13},\frac{15}{3+5\sigma},\frac9{8\sigma-2},
 \frac{15}{13\sigma-3},\frac6{5\sigma-1},\frac2{9\sigma-6},
 \frac9{7\sigma-1},\frac9{16\sigma-8},\frac3{2\sigma},
 \frac3{10\sigma-7},\frac{10}7 .
\]
These are Table 1 of Gafni–Tao with the uniform Guth–Maynard bound on the first range and two simplifications at the right. For \(7/8\le\sigma\le9/10\) where \(24/(30\sigma-11)\) occurs it is at most \(3/(10\sigma-7)\). From \(91/100\) on, the listed Table 1 bounds are at most \(10/7\), including the final family \(3/[n(1-2(n-1)(1-\sigma))]\le3/(n-1)\). On a row \(A_0=u/(b+c\sigma)\), with \(c\ge0\) and \(b+c>0\), the expression in (4) is convex. Evaluate the two endpoints of the range truncated by the eligibility inequality. This is the computation in [check_density.py](check_density.py). Its formula also gives \(56499661700867/62499575000000=0.9040007344\ldots\) at \(\theta=8/25\).

Within the dyadic band we count consecutive coincidences whose two endpoints lie in the band. Each band has at most one final coincidence left over. We will count starts of consecutive coincidence gaps \(H\le p'-p<2H\), with \(H\) dyadic and \(\eta=\log H/\log X\). Starts in any one group are \(H\)-separated. The following table uses overlaps between the feasible mesh scales. The last column bounds the largest exponent contributed by \(YH+H^2\) and \(X^\mu/H\) when \(\eta\le\theta\), before a small fixed \(\varepsilon\) for the irregular cells and logarithmic factors. The rational exponent check is in [check_three_sequence_exponents.py](check_three_sequence_exponents.py).

| Range of \(\eta\) | \(\theta\) | Upper bound for \(\mu\) | Largest exponent, rounded up |
| --- | --- | --- | --- |
| \([0,0.099]\) | \(17/30+10^{-5}\) | No irregular cells | \(0.665677\) |
| \([0.099,0.125]\) | \(27/50\) | \(0.76378\) | \(0.665000\) |
| \([0.125,0.165]\) | \(1/2\) | \(0.78489\) | \(0.665000\) |
| \([0.165,0.215]\) | \(9/20\) | \(0.82501\) | \(0.665000\) |
| \([0.215,0.265]\) | \(2/5\) | \(0.88001\) | \(0.665010\) |
| \([0.265,0.320]\) | \(8/25\) | \(0.90401\) | \(0.640000\) |

Here is the counting argument for these contributions. A regular cell of start \(x\) and width \(w\) has \(\Delta P=xw/\log x\,(1+O(L^{-4}))\). Indeed the prime powers contribute \(O((1+w/\sqrt X)L^2)\) to the Mangoldt sum, by separation for each exponent, and the weights \(p/\log p\) vary by \(O(w/X)\) relatively. Thus (3) gives a positive increment in \(a_1\) of
\[
 a_1(x+w)-a_1(x)=a_1(x)\frac wx
                   \left(\frac{1}{2\log x}+O(L^{-2})\right).
\]
On any cell, \(\Delta P=O(X(w+1))\), so the oscillation of \(a_1\) within a cell is at most \(O(YL^{3/2}/X)\). Let \(s_0=cY/(XL^2)\) be a lower bound for the regular increments and \(Ms_0\), with \(M=L^{O(1)}\), an upper bound for the magnitudes of all increments. Remove each irregular cell and add \(2\lceil M\rceil+1\) units of debt. While the debt is positive, remove consecutive regular cells and let each pay one unit. Between kept cell starts every removed run is paid in full and contributes at least \(s_0/2\) per position in that run. Thus \(a_1\) increases between kept starts by at least \(s_0/2\) times their separation in the original mesh. The total number removed is \(O_\varepsilon(X^{\mu-\theta+\varepsilon})\).

For a gap of coincidences put \(k=\pi(p')-\pi(p)\ge1\) and \(h=t'-t\). Exact triangular increments give
\[
 \left|h/k-a_1(p)\right|\ll H L^{3/2}/X,\qquad h\ll k\sqrt L,
\]
by writing \(\Delta P=kp+O(kH)\) and dividing by \((t+t'+1)/2\). For \(k\asymp Q\le O(H)\) there are \(O(Q^2\sqrt L)\) slopes \(h/k\). For a fixed slope, the monotonicity on kept starts and the oscillation inside a cell confine the starts to an interval of width \((Y+H)L^{O(1)}\). Counting \(H\)-separated starts and summing the dyadic \(Q\) groups gives \((YH+H^2)L^{O(1)}\) kept starts. The removed cells cost \(O_\varepsilon(X^{\mu-\theta+\varepsilon}(1+Y/H))\). This proves the six rows of the table with the stated margin. For \(X^{0.32}\le H\) choose the separate mesh \(\theta=0.32\) with \(\mu\le0.90401\), which gives
\[
                  H^2 L^{O(1)}+O_\varepsilon(X^{0.58401+\varepsilon}). \tag{5}
\]
All powers of \(L\) in the table can be absorbed in a fixed power of \(X\) smaller than its explicit margin below \(2/3\). For example fix the irregular-cell loss \(\varepsilon=10^{-4}\), then take \(X\) sufficiently large to leave all six exponents below \(0.6665\).

Set
\[
  a=0.002,\qquad b=0.005,\qquad c=0.020 .
\]
For \(H<X^{1/3}\exp(-aV)\) the table and (5) give the claimed saving in (1), including the logarithmic factors. For \(H>X^{1/3}\exp(aV)\), the spacing bound \(O(X/H+1)\) gives the saving. It remains to count starts in
\[
  X^{1/3}e^{-aV}\le H\le X^{1/3}e^{aV},\qquad
       W=X^{1/3}e^{bV},\qquad N=e^{cV}. \tag{6}
\]

## The critical gaps and the containing planes

Partition the upper-prime band into blocks of width \(W\), with a possible shorter endpoint block. All coincidence points \((k,t,j)\) in a block lie in an affine plane, where \(k=\pi(p)\) and \(j=B(p)-\pi(B(p))\) count the prime and nonprime summands. To see this directly, anchor the block at one hit \(p_0\). Its differences \((\ell,\Delta t,\Delta j)\) satisfy
\[
     (\ell,\Delta t,\Delta j)
       =\ell(1,a_1(p_0),a_2(p_0))
                       +(0,O(W^2L^{3/2}/X),O(W^2L^{3/2}/X)). \tag{7}
\]
Indeed \(0\le\ell\le W+1\) for later hits, and the common increase in the three sums is \(\ell p_0+O(\ell W)\). Dividing by the mean triangular summand or the mean nonprime summand gives the two bounds, since both lower spans are \(O((\ell+1)\sqrt L)\). The nonprime span bound uses the even integers. The determinant of any three difference vectors, after subtracting multiples of the first column, has magnitude \(O(W^5 L^3/X^2)=o(1)\). It is integral and hence zero. For two distinct hits at distance at most \(W\), the same first-order calculation gives the stronger proportional bound
\[
 \left|\frac{\Delta t}{\ell}-a_1(p)\right|
 +\left|\frac{\Delta j}{\ell}-a_2(p)\right|\ll WL^{3/2}/X
 \tag{8}
\]
at either of their prime arguments \(p\). This uses \(\Delta t,\Delta B\ll(\ell+1)\sqrt L\) before division by the nonzero \(\ell\).

If the block has a noncollinear triple, its plane has a primitive integral normal \(\mathbf n=(A,B_*,C_*)\). By (7) the points lie in a tube of radius \(O(W^2L^{3/2}/X)\) about a segment of length \(O(W\sqrt L)\). In the plane take one direction perpendicular to the tube axis. The width in that direction is at most twice the tube radius, and the length in the orthogonal in-plane direction is \(O(W\sqrt L)\). Thus the planar convex hull has area \(O(W^3L^2/X)\). Any nondegenerate triangle in the plane with integer vertices has area at least \(|\mathbf n|/2\), since the integral cross product of its edge vectors is a nonzero integer multiple of the primitive normal. Triangulate the convex hull using all the points, inserting interior points and points on edges if needed. The number of triangles is at least the number of points minus two. The block contains at most
\[
                   O\bigl(1+W^3L^2/(X|\mathbf n|)\bigr)
\]
hits. Summing the blocks with \(|\mathbf n|\ge N\) contributes \(O(X/W+W^2L^2/N)\).

## Collinear blocks

For this case mark a block if it meets an irregular main cell of the mesh with \(\theta=0.32\). Each irregular cell meets \(O(1)\) blocks. The marked blocks together contain at most \(O_\varepsilon(X^{0.58401+\varepsilon}(1+W/H))\) of the \(H\)-separated starts, by (4). This cost does not require any lower-mesh regularity.

In an unmarked block, let \((x,y]\) have effective length \(u=y-x\ge H\). Summing the prime counts on the complete regular cells, and bounding the two incomplete cells trivially, gives for \(0\le z\le u\)
\[
 \pi(x+z)-\pi(x)=z/\log x+O(zL^{-5}+X^{0.32}).
\]
Weights and \(\log x\) can be frozen across the block with relative error \(O(W/X)\). Partial summation now gives the following count and average over \((x,y]\):
\[
 \pi(y)-\pi(x)=\frac{u}{\log x}(1+O(L^{-4})),\qquad
 \overline p_{xy}=\frac{x+y}{2}+O(uL^{-4}).
\]
The error in the average before absorption is \(O(uL^{-4}+X^{0.32}L)\). This is relative to the actual length \(u\), because \(u\ge H=X^{1/3-o(1)}\).

If there are three \(H\)-separated starts \(x<y<z\) in a collinear unmarked block, their common slope in \((k,t)\) is \(q=\Delta t/\Delta k\). Exact triangular differences give
\[
       \overline p_{yz}-\overline p_{xy}
                       =\frac{q^2}{2}\bigl(\pi(z)-\pi(x)\bigr).
\]
The upper estimates applied to the two effective lengths \(y-x,z-y\) show that the right-hand side forces \(q^2=\log x+O(L^{-3})\). But (8) and (3) give
\[
     q^2=\frac{x^2}{2P(x)+1/4}+O(WL^2/X)=\log x-\tfrac12+o(1).
\]
This is impossible. Thus each unmarked collinear block contributes at most two starts, a total \(O(X/W)\).

## Small normals and the smooth curve of the ratios

Suppose now that a block has a noncollinear triple and \(|\mathbf n|<N\). At any hit \(p\) in this block, the orthogonality to the difference with another hit and (8) give
\[
 |A+B_*a_1(p)+C_*a_2(p)|
           \ll (|B_*|+|C_*|)\,WL^{3/2}/X. \tag{9}
\]
The case \(B_*=C_*=0\) is impossible because each prime has a different \(k\). Define \(M_*=\max(|B_*|,|C_*|)>0\).

Let \(I(x)=\int_2^x t/\log t\,dt\), and let \(b_0(x)\) be the large solution of \(T(b_0)-I(b_0)=I(x)\). Write \(w=\log x\) and
\[
 S(w)=x/\sqrt{2I(x)},\qquad R(w)=x/b_0(x).
\]
Uniformly in the band, \(a_1(x)=S(w)+O(e^{-0.20V})\) and \(a_2(x)=R(w)+O(e^{-0.20V})\). In fact partial summation of Bellotti's prime-counting estimate gives \(P(y)=I(y)+O(y^2 e^{-0.21V})\) for \(y\asymp X\) or \(y\asymp X/\sqrt L\). One can split the error integral at \(y^{0.995}\), since \(0.212579\cdot 0.995^{3/5}>0.21\). The change of \(V(\log y)\) from \(V(L)\) is \(o(1)\) on the two ranges. Inverting \(T-I\) to pass from \(B(x)\) to \(b_0(x)\) costs a derivative \(\asymp X/\sqrt L\) and fixed powers of \(L\), which fit the margin from \(0.21\) to \(0.20\). The cutoff excess \(C(B(x))-P(x)<B(x)\) is smaller than this allowed error. [Bellotti, p. 3 following Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3)

The smooth function \(R=f(S)\) has
\[
 f'(S)=1+O(S^{-2}),\qquad
 f''(S)=-S^{-3}+O((\log S)S^{-5}),\qquad
                S'(w)\asymp L^{-1/2}. \tag{10}
\]
For a derivation, write \(D(w)=2e^{-2w}I(e^w)\) and \(u=\log b_0(e^w)\). Integration by parts gives \(D(w)=w^{-1}+\tfrac12w^{-2}+O(w^{-3})\), with differentiated remainders through any fixed order. Equivalently use \(D(w)=2\int_0^{w-\log2}e^{-2z}/(w-z)\,dz\). Expand on \(z\le w/2\), and bound the remaining part and its endpoint terms exponentially when differentiating. The implicit equation is
\[
  2(u-w)=\log D(w)-\log(1+e^{-u}-D(u)).
\]
It gives \(u=w-\tfrac12\log w+O(w^{-1})\), \(u'=1-\tfrac1{2w}+O(w^{-2})\), and \(u''=\tfrac1{2w^2}+O(w^{-3})\) by differentiation. Also \(S^2=1/D(w)\) and \(S^2-R^2=S^2(D(u)-e^{-u})\). The last expression equals \(1+O((\log w)/w)\), with its first two \(w\)-derivatives bounded by \(O((\log w)/w^2)\) and \(O((\log w)/w^3)\), respectively. This follows by substituting the expansion for \(D\) and the displayed formulas for \(u,u',u''\). Changing from \(w\) to \(S\), this shows \(R=S-1/(2S)+O((\log S)/S^3)\) with the same two differentiations, and gives (10).

Divide (9) by \(M_*\). Since \(WL^{3/2}/X\) is smaller than \(e^{-0.20V}\), the smooth function
\[
                 G(S)=\frac{A+B_*S+C_*f(S)}{M_*}
\]
has magnitude \(O(e^{-0.20V})\) at the corresponding \(S\). If \(|B_*|>2|C_*|\), its derivative is bounded away from zero by (10). Otherwise \(|C_*|\ge M_*/2\), so \(|G''|\gg L^{-3/2}\) with one sign. A function with this second derivative bound, after splitting at a possible zero of the first derivative, spends length \(O(L^{3/4}\sqrt{\Delta})\) in \([-\Delta,\Delta]\), in at most two intervals. On each monotone piece the change of the function is at least half the second derivative lower bound times the square of the subinterval length. With \(\Delta\asymp e^{-0.20V}\), and changing from \(S\) back to the prime argument by (10), the possibilities for \(p\) for a single normal lie in at most two intervals of total width
\[
                             O(X L^{O(1)}e^{-0.10V}).
\]
There are \(O(N^3)\) integral normals of length below \(N\). The starts are \(H\)-separated even across blocks with the same normal. Small normals therefore contribute at most
\[
        O\!\left(N^3\left(1+\frac{XL^{O(1)}e^{-0.10V}}{H}\right)\right)
\]
starts in the gap group.

## Summation and the limiting series

In (6), the contributions from the critical range of \(H\) are bounded per group by
\[
 O_\varepsilon\!\left(
 X/W+ W^2L^2/N + X^{0.58401+\varepsilon}(1+W/H)
             +N^3(1+XL^{O(1)}e^{-0.10V}/H)
 \right).
\]
The exponential coefficients of the first two terms relative to \(X^{2/3}\) are \(-b=-0.005\) and \(2b-c=-0.010\), up to logarithmic losses. For the last term with \(X/H\), the coefficient is at most \(a+3c-0.10=-0.038\). The other two costs have a fixed power margin below \(2/3\). Together with the outer-range estimates, this proves (1) after summing \(O(\log X)\) dyadic groups and adding one final hit. In particular, all fixed logarithmic powers are absorbed by the margin between \(0.001\) and \(a=0.002\).

For each dyadic band the common value is \(s=P(p)\asymp X^2/L\), and \(p\) is unique for a given \(s\). By (1) the contribution to (2) is \(O(L^{1/3}e^{-0.001V})\). These bounds sum over \(X=2^n\), since \(V\asymp n^{3/5}(\log n)^{-1/5}\). If one has a uniform fixed power saving in the cumulative estimate \(P(x)=I(x)+O(x^{2-\alpha})\) for some \(\alpha>0\), the same argument can instead take \(V=\log X\), with sufficiently small \(a,b,c\) depending on \(\alpha\), and yields a fixed power below \(2/3\).
