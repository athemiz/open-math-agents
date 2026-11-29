# Triangular nonprime prefixes on two exponential index families

Write $T(t)=t(t+1)/2$, $P(B)=\sum_{q\le B,\ q\ \mathrm{prime}}q$ and $C(B)=T(B)-P(B)$. Fix $a,b>0$ and real $c_t,c_B$. Consider genuine equalities $C(B)=T(t)>0$ at positive nonprime cutoffs $B$, with integers $m,n>0$ satisfying

$$\log(2t+1)=ma+c_t+O(m^{-5}),\qquad \log(2B+1)=nb+c_B+O(n^{-5}). \tag{1}$$

The error bounds in (1) are uniform for the chosen families. Among cutoffs $B\le X$, **at most $O(1+\log\log\log X)$ distinct upper exponents $n$ occur** as $X\to\infty$. If $b/a$ is rational, only finitely many such exponents occur. If the number of cutoffs represented by any one exponent is bounded, the same statements apply to the number of coincidences. They therefore apply to exact triple coincidences subject to (1).

This covers two families $t=\lambda_t e^{ma}+O(1)$ and $B=\lambda_B e^{nb}+O(1)$ with arbitrary fixed positive prefactors. It also covers a fixed Pell family at one cutoff and shifted powers at the other, including $t=2^m-1$. A positive Pell center with fundamental unit $\alpha$ equals $(\alpha^m+\alpha^{-m})/2$, hence has $a=\log\alpha$ and $c_t=-\log 2$ in (1). On a pair of fixed Pell families the homogeneous determinant of the companion proof suffices. The argument here handles the affine offset when the two prefactors differ.

Even with unbounded multiplicity, each sufficiently large exponent $n$ represents cutoffs in at most two dyadic bands $[2^j,2^{j+1})$ by (1). The same count therefore bounds occupied dyadic bands of $B$.

If both cutoffs are powers of one fixed integer $g\ge2$, there are no positive lower coincidences with $B>1$. The same holds when both cutoffs are one less than a power of $g$. In fact every nonprime $B>1$ has $C(B)\ge T(B)/2$. If $B=2k$, the summands 1 and the even terms from 4 through $B$ give $2C(B)-T(B)\ge k-2\ge0$. If $B=2k+1$, the same even terms through $2k$ and the additional odd nonprime $B$ give $2C(B)-T(B)\ge3k-1>0$. At a positive lower coincidence $B>1$, the positive prime sum gives $B>t$. Within either common-base family that forces $B\ge2t$, hence $T(B)\ge T(2t)>2T(t)$, a contradiction.

## Four terms of the exact drift

At a coincidence, $t\sim B$ follows from $P(B)=o(T(B))$, hence $m\asymp n$. Put $L=\log B$. Axler's expansion gives

$$\frac{8P(B)}{(2B+1)^2}=L^{-1}+\tfrac12L^{-2}+\tfrac12L^{-3}+\tfrac34L^{-4}+O(L^{-5}).$$

The exact identity $(2t+1)^2=(2B+1)^2-8P(B)$ then gives

$$\log\frac{2B+1}{2t+1}=\frac{1}{2L}+\frac{1}{2L^2}+\frac{2}{3L^3}+\frac{17}{16L^4}+O(L^{-5}). \tag{2}$$

Here (2) follows by expanding $-\tfrac12\log(1-z)$ at $z=8P(B)/(2B+1)^2$. The prime-sum expansion applies to the genuine prefix at every sufficiently large $B$. [Axler, equation (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

Use $L=nb+c_B-\log 2+O(n^{-5})$ and put $u=1-c_B+\log 2$. For $\theta=b/a$ and $\eta=(c_B-c_t)/a$, define $\delta=n\theta-m+\eta$. Equations (1)–(2) yield

$$\delta=\frac{c}{n}+\frac{d}{n^2}+\frac{e}{n^3}+\frac{f}{n^4}+O(n^{-5}),\qquad
c=\frac{1}{2ab},\quad d=\frac{cu}{b},\quad e=\frac{c(u^2+1/3)}{b^2},\quad f=\frac{c(u^3+u+1/8)}{b^3}. \tag{3}$$

In particular $\delta>0$ and $\delta\to0$. If $\theta$ is rational, the possible $\delta$ lie in a fixed discrete translate of a rational lattice, so there are no sufficiently large coincidences. Independently of $\theta$, all cutoffs for one sufficiently large $n$ have the same $m$, since (3) puts the integer $m$ in an interval of length $O(n^{-5})$.

## At most two occupied exponents in a short multiplicative interval

Choose three occupied exponents $N=n_0<n_1<n_2\le\rho N$ with $1<\rho<2$. The determinant of rows $(n_i,\delta_i,1)$ is, up to sign, that of the integer rows $(n_i,m_i,1)$. Indeed replacing the second column by $\theta$ times the first minus itself plus $\eta$ times the third changes only the sign.

Let $F(x)=c/x+d/x^2+e/x^3+f/x^4$. On $[N,2N]$ and for large $N$, $F''(x)\gg N^{-3}$ and $|F'(x)|\ll N^{-2}$. In particular, the difference of the right and left secant slopes of $F$ at the three nodes is $\gg (n_2-n_0)/N^3$. Subtracting a quadratic with second derivative equal to a lower bound for $F''$ gives this inequality directly from convexity. The errors $O(N^{-5})$ change either slope by $O(N^{-5})$ because integer nodes are spaced by at least 1. Thus the integer determinant is nonzero. Its magnitude is also at most $O((\rho-1)^2)+O((\rho-1)N^{-4})$. Subtract the first row from each later row and use $n_i-N\le(\rho-1)N$ and $\delta_i-\delta_0=O((\rho-1)/N)+O(N^{-5})$. The implied constants are uniform for $1<\rho<2$, so fix $\rho$ close enough to 1 that this magnitude is less than 1 at large $N$. This is impossible. Consecutive occupied exponents therefore satisfy $n_{i+2}>\rho n_i$ above a fixed threshold.

## An integer determinant on six separated exponents

Consider six occupied exponents $N=n_0<n_1<\cdots<n_5$ with each $n_{i+1}\ge\rho n_i$. Form the integer determinant with columns $n^2,nm,m^2,n,m,1$. Replacing $m$ by the affine linear expression $\delta=\theta n-m+\eta$ gives, up to sign, columns $n^2,n\delta,\delta^2,n,\delta,1$. To check that the change has determinant of absolute value 1, order the basis as $1,n,m,n^2,nm,m^2$. Each replacement is triangular in that order with diagonal entries $1,1,-1,1,-1,1$.

Subtract $c+(d/c)\delta+((e-d^2/c)/c^2)\delta^2$ from the column $n\delta$, where the constant is a multiple of the column 1. By (3) the new column is

$$Q=n\delta-c-\frac{d}{c}\delta-\frac{e-d^2/c}{c^2}\delta^2
=\left(f-\frac{3de}{c}+\frac{2d^3}{c^2}\right)n^{-3}+O(n^{-4})
=\frac{c}{8b^3}n^{-3}+O(n^{-4}). \tag{4}$$

The coefficient in (4) is positive for every choice of the prefactor. Write $r_i=n_i/N$ and reorder the columns as $n^2,n,1,\delta,\delta^2,Q$. Normalize their leading factors at $N$ to get respective columns $r^2,r,1,r^{-1},r^{-2},r^{-3}$, with an entrywise relative error $O(1/N)$ for the last three columns. If $D_0$ is the normalized model determinant, and $D$ is the original integer determinant in absolute value, the absolute scaling factor from normalized determinant to original is $c^4/(8b^3N^3)$.

Multiply each model row by $r_i^3$ and reverse the columns to obtain the ordinary Vandermonde. Multiplicative separation gives $(1-1/\rho)r_j\le r_j-r_i\le r_j$ for $i<j$, so

$$|D_0|=\frac{\prod_{i<j}(r_j-r_i)}{\prod_i r_i^3}\asymp_\rho \frac{r_4r_5^2}{r_1^2r_2}.$$

Each permutation product in the determinant expansion is at most $r_4r_5^2/(r_1^2r_2)$. The maximum pairs the sorted exponents $-3,-2,-1,0,1,2$ with the sorted radii, as can be seen by swapping any inverted pair. Because the perturbations are entrywise relative $O(1/N)$, the total determinant error is $O(1/N)$ times the same maximum. Thus the normalized determinant is nonzero and bounded by $O(r_4r_5^2/(r_1^2r_2))$, uniformly over arbitrarily large radii. Since the original determinant is a nonzero integer,

$$n_4 n_5^2\gg n_0^3 n_1^2 n_2. \tag{5}$$

From any eleven consecutive large occupied exponents choose the first, third, fifth, seventh, ninth and eleventh. They have the required multiplicative separation. In (5), the two factors $n_1,n_2$ are at least $n_0$ and $n_4\le n_5$, so the eleventh exponent is at least a fixed positive constant times the square of the first. Above a further fixed threshold it exceeds the first to the power $3/2$. Iterating across blocks of ten gaps proves $O(1+\log\log N_{\max})$ exponents through $N_{\max}$. Since $B\le X$ gives $n\ll\log X$, this proves the stated bound. At each cutoff $B$, the equality can hold for at most one $t$ by strict monotonicity of $T$. The argument leaves open the possibility of further exact coincidences on the unrestricted sequences or even in a sparse exponential family with irrational $b/a$.

The integer-arithmetic verifier checks the drift coefficients, the surviving coefficient in (4), the affine determinant transformation on an example and the model Vandermonde determinant. [Exact arithmetic checks](check_coefficients.mjs)
