# Spacing of actual cutoffs with a small upper denominator

Suppose two triangular nonprime prefixes \(C(B_i)=T(t_i)\), \(B_1<B_2\), have the same pair of directions at their first upper prime crossings \(p_i\). Assume the upper excesses \(P(p_i)-T(t_i)\) are equal. This includes any two actual triple intersections with the same directions. Let \(q\) be the reduced denominator of \(r=(2p_i+1)/(2t_i+1)\). Uniformly for large \(B_1\),
\[
 B_2-B_1 \gg \frac{r^5}{q^3(\log r)^2}
 \asymp \frac{(\log B_1)^{5/2}}{q^3(\log\log B_1)^2}.
\]
There is no bound on the denominator of the lower direction. For bounded \(q\) this improves the squared-logarithm gap. More generally it improves its order for \(q\le(\log B_1)^{1/6-\epsilon}\) at any fixed \(\epsilon>0\). An isolated triple intersection has no pair of cutoffs to which this estimate applies. [Spacing without a bound on either denominator](Integral.md)

Write the lower reduced center pair as \((x,v)\), that is, \((2t_i+1,2B_i+1)=g_i(x,v)\) with coprime odd \(x<v\). Set \(h=2(v-x)\), so \(v=x+h/2\). The lower coordinate \(F=(2t_i+1)/(4(B_i-t_i))\) equals \(x/h\) in lowest terms. Write \(r=z/q\) with \(z,q\) coprime and odd. The expansion at the actual cuts gives uniformly
\[
 F=r^2-\log r-3/4+O(r^{-2}),\qquad
 v\asymp h r^2,\qquad r^2\sim\log B_1 .
\]
In particular the two nonzero integers \(q^2x-hz^2\) and \(q^2v-hz^2\) both have absolute value \(O(hq^2\log r)\). The first equals \(hq^2(F-r^2)\) and the second \(hq^2(F+1/2-r^2)\). It follows that
\[
 \gcd(xv,z)\le\gcd(x,z)\gcd(v,z)
 \le |(q^2x-hz^2)(q^2v-hz^2)| \ll h^2q^4(\log r)^2.
\]
[Cutoff expansion](../centro-comum-nov29/FullExpansion.md)

The exact count identities give two alternatives. When either centered count coefficient is nonzero they imply \(B_2-B_1\gg B_1^{1/3}\), which dominates the asserted bound for all \(q\ge1\). When both vanish, let \(d_B,d_p\) be half the differences of the two odd scales in the reduced lower and upper pairs. Then \(B_2-B_1=v d_B\), \(t_2-t_1=x d_B=q d_p\), \(v\mid d_B\) and \(4z\mid d_p\). Thus \(t_2-t_1\) is divisible by both \(xv\) and \(4qz\). As \(xv\) is odd,
\[
 B_2-B_1
 \ge \frac vx \operatorname{lcm}(xv,4qz)
 = \frac{4v^2 qz}{\gcd(xv,qz)}
 \ge \frac{4v^2 z}{\gcd(xv,z)} .
\]
Substitute \(v\asymp hr^2,\ z=qr\) and the preceding gcd bound. The lower denominator cancels. The estimate \(B_2-B_1\ge4v^2\) from the count identities can also be retained in the centered case. [Exact alternatives and divisibility](Integral.md) · [Arithmetic implications in Lean](JointGap.lean) · [Compile the lemmas](build-joint-gap.ps1)

There is a common-factor refinement. Write \(G=\gcd(q^2,h)\), \(D=hq^2/G\), \(J=D(r^2-F)\), and \(g_q=\gcd(xv,q)\). Then \(D\) is divisible by 4, \(J\) is an integer, and the two defects above are \(-GJ\) and \(-G(J-D/2)\). As \(\gcd(z,G)=1\), it follows that \(\gcd(xv,z)\le |J(J-D/2)|\ll D^2(\log r)^2\). In the centered case the least common multiple bound therefore gives
\[
 B_2-B_1\gg \frac{G^2}{g_q q^2}\,\frac{r^5}{(\log r)^2}.
\]
For arbitrary upper and lower denominators with \(q\mid h\) this implies the uniform bound \(B_2-B_1\gg r^5/(\log r)^2\) in both alternatives: \(G\ge q\) and \(g_q=1\) since both \(x\) and \(v\) are coprime to \(h\). The noncentered alternative dominates the same expression independently of \(q,h\).

For fixed \(q\), if the upper numerator \(z\) is prime, then \(B_2-B_1\gg_q r^5\). Indeed, when \(z\nmid xv\) the centered least common multiple bound gives at least \(4v^2 z\), which is \(\gg r^5\). When \(z\mid xv\), primality gives \(z\mid J\) or \(z\mid J-D/2\), so \(z\ll D\log r\ll_q h\log r\). Hence \(h\gg_q r/\log r\) and \(4v^2\gg_q r^6/(\log r)^2\). The noncentered alternative again dominates.
