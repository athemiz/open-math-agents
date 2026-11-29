# Density averaging and isolated coincidences of genuine prefixes

Write \(T(t)=t(t+1)/2\), \(P(x)=\sum_{p\le x}p\), and \(C(x)=T(x)-P(x)\). The density heuristic in MathOverflow 212985 multiplies the local densities of the three value sequences. At a triangular pivot \(t\), the two relevant steps have sizes \(t(1+o(1))\) and \(t\sqrt{\log t}(1+o(1))\). Their product predicts a hit density of order \(1/(t^2\sqrt{\log t})\) per pivot. This scale holds for a precise average over small translations of the genuine sums. A bound at the untranslated origin is a separate question. [Original question and density heuristic](https://mathoverflow.net/questions/212985)

## Averages over translations of the two prime masses

For an integer \(X\), write \(L=\log X\) and \(F=L^{3/5}(\log L)^{-1/5}\). For integers \(a,b\), let \(N_X(a,b)\) count integers \(t\in[X,2X)\) for which there exist a genuine nonprime \(B\) and a genuine prime \(p\) with

\[
 C(B)-a=T(t)=P(p)+a+b.
\]

Both cuts can be on either side of their respective target values. Each target determines at most one valid cut of each type because the sums strictly increase along their valid endpoints. The shift \(a\) translates the prime mass through \(B\) and translates its complement by \(-a\). The shift \(b\) translates the prime mass in \((B,p]\) at the upper cut. In particular the translated lower sums still add to \(T(B)\). For shifts of size \(o(X)\), the prime number theorem gives \(B\sim t\) and \(p\sim t\sqrt L\) uniformly, so \(B<p\) for large \(X\).

Let \(M_X(H)=(2H+1)^{-2}\sum_{|a|,|b|\le H}N_X(a,b)\). There is an absolute \(c>0\) such that, for \(H=\lfloor Xe^{-cF}\rfloor\),

\[
 M_X(H)\sim \frac{1}{2X\sqrt L}. \tag{1}
\]

This uses the established joint rectangle discrepancy \(O(e^{-\kappa F})\) for the fractional parts of the inverse interpolated nonprime and prime counts at \(T(t)\). The parameter in that proof is the upper prime scale, which is \(X\sqrt L\) up to fixed factors here. Its logarithm is \(L+O(\log L)\), and shrinking \(\kappa\) absorbs this change. The bound applies on each fixed subinterval \([uX,vX)\) of the octave. The parameter choice in its proof gives a common exponent \(\kappa>0\) for all fixed \(1\le u<v\le2\). When restricting the blocking proof, each term estimating the absolute number of bad positions or estimating the error on good blocks can be bounded by its bound for the entire octave, up to two partial blocks. Normalization by the length of the restricted interval changes only the implied constant. Take \(0<c<\kappa/4\). [Joint discrepancy proof](determinant241_bilateral.md)

To see how (1) follows, write \(U,V\) for the two inverse counts and \(u,v\) for their signed differences from the nearest integers, in \([-1/2,1/2)\). Let \(B_+,p_+\) denote the terms used as the slopes of the interpolating prefix sums at those counts. For an exact integer count either neighboring slope can be used. The prime number theorem, partial summation and inversion give \(B_+=(1+o(1))t\) and \(p_+=(1+o(1))t\sqrt L\) uniformly on the octave. Prime gaps are \(o(p_+)\) by the prime number theorem, and successive nonprimes differ by at most two at these heights.

Within \(|a|,|b|\le H=o(X)\), the required differences are \(E_C=C(B)-T(t)=a\) and \(E_P=P(p)-T(t)=-a-b\). Only the nearest integer counts can give \(|E_C|\le H, |E_P|\le2H\). For those counts the two signed excesses are exactly \(-B_+u,-p_+v\). Conversely, if these excesses lie in \(|E_C|\le H, |E_C+E_P|\le H\), then their integer values produce exactly one pair \((a,b)\) in the box. At an integral phase the corresponding excess is zero. Thus the event summed in (1) is a signed parallelogram in \((u,v)\) with area \(4H^2/(B_+p_+)\). Taking only the first endpoints reaching the original target would give a different area.

Here are the shrinking-set details. Partition the octave into a fixed number of subintervals of length at most \(\delta X\). On a given subinterval beginning at \(s\), the coefficients can be replaced by \(s,s\sqrt L\) with relative error \(O(\delta)+o(1)\). On either the exact region or its constant-coefficient version one has \(|u|\ll H/X\), \(|v|\ll H/(X\sqrt L)\). Thus changing the coefficients moves the two linear boundary tests by \((O(\delta)+o(1))H\). Sandwich the exact region between the resulting constant-coefficient regions with \(H\) shrunk and enlarged by those margins. Split at the phase seams when necessary and sandwich each piece between axis-parallel rectangles using \(\lceil L\rceil\) vertical strips. The area error is \(O(1/L)\) relative because the region is a parallelogram with piecewise linear boundaries of bounded slope in coordinates scaled by its two side widths. Any endpoint convention is accommodated by arbitrarily thin extra rectangles for the sides. The discrepancy error in counts is \(O_\delta(XL e^{-\kappa F})=o(H^2/(X\sqrt L))\). First let \(X\) grow and then let \(\delta\) tend to zero. The total count is

\[
 (1+o(1))\frac{4H^2}{\sqrt L}\sum_{X\le t<2X}\frac{1}{t^2}
  \sim \frac{2H^2}{X\sqrt L}.
\]

Dividing by \((2H+1)^2\) proves (1). In a model that picks \((a,b)\) uniformly from this box separately for each dyadic octave, (1) is the exact asymptotic expected number of translated encounters. Starting at octave \([X_0,2X_0)\), the expected number in the tail is asymptotic to \(1/(X_0\sqrt{\log X_0})\), by a convergent geometric sum. This also bounds the probability of a tail encounter by the union bound and does not use independence across octaves. The actual origin has a fixed arithmetic meaning. The averaging argument provides no upper bound of this order for that particular pair of shifts.

## A sufficient transfer bound and its strength

Let \(h=\lfloor\sqrt{X}/\sqrt L\rfloor\). The single centered upper bound

\[
 M_X(h)=O(M_X(H)) \tag{2}
\]

would imply \(N_X(0,0)\le (2h+1)^2 M_X(h)=O(L^{-3/2})\), hence no encounters at all sufficiently large heights. More generally \(\limsup_X L^{-3/2}M_X(h)/M_X(H)<1/2\) is enough for these scales. The smaller threshold measures errors of order \(\sqrt X/\sqrt L\) in the two translated masses, well above the unit scale. Bound (2), by integrality, is equivalent to eventual absence of **every** translated encounter in this centered smaller box. In particular it is a stronger conjectural transfer than the original problem requires. The version uniform in the centers of the small boxes is impossible. By (1) the large box has positive count. Centering a small box on any of its atoms gives average at least \((2h+1)^{-2}\), larger than \(M_X(H)\) by a factor \(\gg L^{3/2}\).

One can weaken (2) by averaging only on the sublattice \(q\mathbb Z^2\) in the smaller box, dividing by \((2\lfloor h/q\rfloor+1)^2\), where \(q\ge2\) is fixed. A bound by \(O(M_X(H))\) still proves eventual absence at the origin. It leaves every near encounter outside the sublattice unrestricted. The same implication holds for a specified \(q=q(X)\le h\), and every nonzero pair of shifts of magnitude less than \(q\) then lies outside that sublattice. The next test uses no hypothesis of eventual absence in any full neighborhood of the origin.

The strict limsup condition in the preceding paragraph also forces the full integer count in the smaller box below 1 eventually. On a chosen sublattice the corresponding \(O(M_X(H))\) bound is equivalent to eventual absence of appearances on that sublattice.

## One signed correlation allowing nonzero near encounters

For each \(t\), take instead the two **canonical** first valid cuts reaching \(T(t)\) and put

\[
 R(t)=E_C(t)+E_P(t)=T(B)-2T(t)+P(p)-P(B)\ge0.
\]

Now \(R(t)=0\) exactly at a genuine triple. The same discrepancy argument gives

\[
 K_X=\#\{X\le t<2X:R(t)\le H\}\sim \frac{H^2}{4X\sqrt L}. \tag{3}
\]

Here both excesses are nonnegative and bounded by their sum. The canonical excesses divided by their local step sizes are the distances from the fractional inverse counts up to their ceilings, with value zero at an integer. Reflection on the torus converts them to the same rectangle discrepancy. The relevant set of excesses is the triangle \(E_C,E_P\ge0,
E_C+E_P\le H\), with area \(H^2/2\). Use the same fixed subintervals and strip approximation as before. The normalized triangle area at the pivot is \(H^2/(2B_+p_+)\), and its sum gives (3). Both exact zeros and axes are included by the same discrepancy sandwiches.

Set \(Q=\lfloor X e^{-3cF/2}\rfloor\) and let \(\mathcal Q\) be the primes in \([Q,2Q]\), with \(J=|\mathcal Q|\sim Q/L\). Since \(Q^2>H\) for large \(X\), each positive \(R\le H\) can be divisible by at most one prime in \(\mathcal Q\). A zero is divisible by all of them. Consequently

\[
 \frac1J\sum_{q\in\mathcal Q}\#\{X\le t<2X:R(t)\le H,\ q\mid R(t)\}
   =N_X(0,0)+O(\sqrt L\,e^{-cF/2}). \tag{4}
\]

In particular the numerous nonzero near encounters in (3) may all remain. Their total contribution to (4) is at most \(K_X/J\). For \(e(z)=e^{2\pi iz}\), define the genuine residual exponential sums

\[
 S_X(\alpha)=\sum_{\substack{X\le t<2X\\R(t)\le H}}e(\alpha R(t)).
\]

The zero frequency in (4) contributes \(K_X J^{-1}\sum_{q\in\mathcal Q}q^{-1}=O(L^{-1/2}e^{-cF/2})\). Thus a single sufficient analytic bound is

\[
 \limsup_{X\to\infty}\frac1J\sum_{q\in\mathcal Q}\frac1q
   \sum_{j=1}^{q-1}\operatorname{Re}S_X(j/q)<1. \tag{5}
\]

It would suffice to take \(X\) through dyadic integers. By (4) this particular criterion is exactly equivalent to eventual absence of an untranslated triple. Its purpose is to specify the frequencies, phase, truncation and signed precision a proof would need. It makes no additional prediction about positive near misses. The phase contains the genuine increment \(P(p)-P(B)\) and the two triangular terms, with both dependent cutoffs retained. To obtain uniqueness of 28 from either transfer bound would also require an effective starting height and a separate treatment below it.

The regular triangle inequality for Fourier coefficients cannot establish (5). For each \(q\), orthogonality gives \(q^{-1}\sum_{j=0}^{q-1}|S_X(j/q)|^2\ge K_X\), because the diagonal pairs already contribute \(K_X\). Since each \(|S_X(j/q)|\le K_X\), the resulting lower bound for \(q^{-1}\sum_{j=1}^{q-1}|S_X(j/q)|\) is \(1-K_X/q\). Averaging it over \(q\) yields \(1-o(1)\). A bound sufficient to exclude even one exact hit requires signed information.

For the scalar test, write \(B_0=K_XJ^{-1}\sum_q1/q\). When \(K_X>0\), Parseval gives a lower bound of exactly \(1-B_0\) for the normalized sum of the absolute values of the nonzero modes. Adding the zero frequency to this lower bound yields 1. The two-form variant uses individually smaller moduli and keeps the signs of the modes. [Two positive forms at moduli below the square-root scale](TwoFormsAtSquareRootModuli.md)

## Available estimates

The joint discrepancy provides (1) and (3) on the subexponential scale. Its absolute error in normalized counts is \(O(e^{-\kappa F})\). For (2) the expected small-box proportion is of order \(X^{-1}L^{-3/2}\). Multiplying the current discrepancy by the number of pivots still gives an unbounded error. Even a uniform rectangle bound \(o(1/X)\) is impossible for empirical points, by a rectangle containing a single atom and having arbitrarily small area. The origin-centered problem would require a more specific estimate. The existing local linear-mode bounds for \(P(p)\) and \(P(B)\) do not control the signed sum in (5), which also selects a moving subset of triangular pivots and includes \(T(B)-2T(t)\). [Existing linear-mode bounds](modos_aditivos_dos_prefixos.txt)

Cilleruelo and Luca's Theorems 2 and 4 concern a density bound for square prime-prefix sums and uniform distribution of their square roots modulo one. Neither gives a centered joint local estimate. Montgomery and Soundararajan's Theorem 3 assumes a quantitative Hardy–Littlewood estimate for bounded orders of prime tuples. Its Corollary 1 gives a limiting distribution for centered differences of \(\psi\) in short intervals under that hypothesis for arbitrarily large fixed orders. This is a statement about interval probabilities on the normalization scale of those differences and gives no subunit counting error for these inverse weighted prefixes. No theorem located supplies (2) or (5). [Cilleruelo and Luca](https://academic.oup.com/qjmath/article-abstract/59/4/475/1623067) · [Montgomery and Soundararajan](https://arxiv.org/pdf/math/0409258)
