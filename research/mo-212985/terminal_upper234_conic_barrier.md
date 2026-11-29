# The block-sum congruence in boxes about genuine prime prefixes

This note concerns the separate condition $p\mid S$ with $S=P(p)-P(B)$. At a triple overlap, the norm identity would give
\[
2(2t+1)^2-(2B+1)^2=8S+1\equiv1\pmod p. \tag{1}
\]
For every sufficiently large genuine prime $p$, this congruence has integral points near the genuine cuts, even after requiring the lower cutoff to be composite. The equality of the constructed values with the genuine prime sums remains a distinct requirement.

## Statement with genuine comparison sums

Let $Y_0=P(p)$, let $t_0>0$ be the real solution of $T(t_0)=Y_0$, and let $B_0$ be the genuine first integer with $C(B_0)\ge Y_0$. Fix $7/8<a<1$. There exist positive integers $t<B<p$, with $B$ even and composite, such that
\[
|t-t_0|,\ |B-B_0|\le p^a,
\qquad p\mid 2T(t)-T(B).
\]
Define the constructed sums by $\widehat Y=T(t)$, $\widehat U=T(B)-T(t)$, $\widehat S=\widehat Y-\widehat U$. Then $\widehat S>0$, $p\mid\widehat S$, and $p\nmid\widehat Y\widehat U$. Moreover
\[
|\widehat Y-P(p)|+|\widehat U-P(B)|
\ll \frac{p^{1+a}}{\sqrt{\log p}}.
\]
The upper error is exactly the same at the preceding prime if its constructed sum is taken to be $\widehat Y-p$, since the genuine upper jump is precisely $p$. In particular the constructed sums match the true ones to every fixed relative logarithmic order. The statement gives no exact equality with the genuine prime sums.

One can require $\widehat Y\equiv P(p)\pmod2$ and forbid any fixed finite list of primes from dividing $\gcd(\widehat Y,\widehat U)$. Indeed, use $B\equiv2\pmod4$, use $t\equiv0$ or $1\pmod4$ according to the desired parity, and require $t\equiv1\pmod\ell$ for each listed odd prime $\ell$. These restrictions give fixed progression steps for the two boxes. They do not imply $\gcd(\widehat Y,\widehat U)=1$.

## An elementary conic count

For an odd prime $p$, use $e_p(v)=e^{2\pi i v/p}$. For frequencies $r,s$, orthogonality in the quadratic equation gives
\[
\sum_{2x^2-y^2=1}e_p(rx+sy)
=p\,\mathbf1_{(r,s)=(0,0)}
+\chi_p(2)\sum_{d\ne0}e_p\left(-d+\frac{-r^2/8+s^2/4}{d}\right). \tag{2}
\]
Here the equality on the left is in $\mathbb F_p$, and $\chi_p$ is its quadratic character. Complete the square in each variable after introducing the additive character of $d(2x^2-y^2-1)$. The quadratic Gauss factors satisfy $G(2d)G(-d)=\chi_p(2)p$. This follows from $G(c)=\chi_p(c)G(1)$, $|G(1)|^2=p$ and $\overline{G(1)}=\chi_p(-1)G(1)$. For the magnitude, put $u=x-y,v=x+y$ in $\sum_{x,y}e_p(x^2-y^2)$.

The last sum in (2) is $O(p^{3/4})$. If the reciprocal coefficient is zero it equals $-1$. Otherwise, for $K=\sum_{x\ne0}e_p(Ax+D/x)$, square the modulus and put $h=x-y$. The $h=0$ part is $p-1$. For $h\ne0$, put $y=hu$, making the inner sum $\sum_{u\ne0,-1}e_p(-D/[hu(u+1)])$. The sum of the squares of its absolute values over $h\ne0$ is at most its sum over all values of $1/h$, including zero. By orthogonality the latter is at most $2p(p-2)$, because each $u(u+1)$ has at most two preimages. Cauchy–Schwarz in $h$ yields $|K|^2\le p+\sqrt{2p^3}$.

At zero frequency the conic therefore has exactly $p-\chi_p(2)$ points. The unnormalized Fourier transform of an interval of residues has sum of absolute values $O(p\log p)$ by the geometric-series bound. The same is true for a segment of an arithmetic progression of nonzero step modulo $p$, since the step permutes frequencies. Apply (2) to the two progressions for $x=2t+1,y=2B+1$. The number of points in the two boxes is
\[
\frac{|I_t||I_B|}{p}(1+O(p^{-1}))+O(p^{3/4}\log^2p).
\]
Both progression lengths are of order $p^a$ under the fixed congruences. The main term dominates because $2a-1>3/4$. This establishes (1) for the two boxes for every large odd $p$, including when 2 is a nonsquare modulo $p$.

## Why the comparison is with the real cutoffs

The prime number theorem and partial summation give $t_0\sim B_0\sim p/\sqrt{\log p}$. The canonical inequalities give $0\le C(B_0)-Y_0<B_0$, so
\[
T(B_0)-T(t_0)=P(B_0)+O(B_0),\qquad
B_0-t_0\sim \frac{B_0}{2\log B_0}.
\]
$p^a=o(B_0-t_0)$, which ensures $0<t<B\ll p$ and $\widehat S>0$. Both factors of $2\widehat Y=t(t+1)$ and both factors of $2\widehat U=(B-t)(B+t+1)$ are positive and less than $p$. The comparison for $\widehat Y$ follows by the size of the change in $T$. For $\widehat U$, use the same estimate at each end and $|P(B)-P(B_0)|\le |B-B_0|\max(B,B_0)$. Thus the comparison is pointwise with the genuine $P(B)$, without an extra approximation to the prime sum in the moving short window.

The last genuine prime below $B$ is also coprime to both constructed values. Its distance to $B$ is $O(B^{21/40})=o(B-t)$, so it is greater than both $t+1$ and $B-t$, and lies strictly between $(B+t+1)/2$ and $B+t+1$. Apply the two factorizations just given. [Baker–Harman–Pintz, Theorem 1](https://doi.org/10.1112/plms/83.3.532)
