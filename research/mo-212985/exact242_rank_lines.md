# Lines through exact coincidences in prime rank

Write \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\text{ prime}}q\), and \(C(B)=T(B)-P(B)\). A hit is \(P(p_i)=T(t)=C(B)\), where \(p_i\) is the \(i\)-th prime and \(B\) is the last nonprime term. Its lattice coordinates are \((i,t,j)\) with \(j=B-\pi(B)\). Put \(L=\log p_i\). Every statement about sufficiently large indices below refers to the actual prime and nonprime sequences.

For sufficiently large $p_i$, every exact triple in the next $(\sqrt8-\epsilon)p_i^{19/80}(\log p_i)^{1/4}$ prime positions lies on one straight line in these three integer coordinates, for each fixed $0<\epsilon<\sqrt8$. The proof also gives a larger radius outside an explicitly bounded set of prime positions. These are restrictions on multiple hits in one neighborhood. A single isolated hit meets them. The finite determinant, moment and parity statements have separate Lean proofs. [Arithmetic in Lean](ColinearidadeNosTresIndices.lean) · [Equally spaced increments at unit prime rank](TwoPrimeJumpsInThreeProgressions.md)

## Determinants in two projections

For an exact hit \(r>0\) prime ranks after a central hit, let \(u=t_r-t\), \(v=j_r-j\), \(S_r=P(p_{i+r})-P(p_i)\), and \(W\ge p_{i+r}-p_i\). Then \(|S_r-rp_i|\le rW\), \(S_r=ut+T(u)\), and \(S_r=vB+T(v)+M_r\), where \(M_r\) counts pairs consisting of a lower omitted prime followed by a nonprime term in \((B,B_r]\). Since each successive lower nonprime is at most two larger, \(0\le M_r\le T(v)\). Also \(u,v\ll r\sqrt L\). The signed versions with \(r<0\) follow by reversing the interval, with the same magnitude bound. The naive minors in \((r,u)\) and \((r,v)\) are therefore \(O(R^2W\sqrt L/p_i+R^3L^{3/2}/p_i)\) in a rank window of radius \(R\). Their vanishing follows for \(R=o(p_i^{19/80}L^{-1/4})\) using Baker–Harman–Pintz.

The stronger treatment uses \(w=u-v\). To bound its variation over genuine prime ranks, let \(a(Y)=T^{-1}(Y)\), \(B(Y)\) be the first nonprime cutoff to reach \(Y\), \(b(Y)=T^{-1}(Y+P(B(Y)))\), and \(j(Y)=b(Y)-\pi(B(Y))\). In particular at a hit \(a=t,b=B\) and \(j=B-\pi(B)\). Define

\[
 g(Y)=\frac{1}{a(Y)+1/2}-\frac{1}{b(Y)+1/2}
     =\frac{b(Y)-a(Y)}{(a(Y)+1/2)(b(Y)+1/2)}.                         \tag{1}
\]

The continuous function \(\Phi=a-j\) has derivative \(g\) away from cutoff transitions. At transitions \(b\) and \(\pi(B)\) jump by the same amount. This makes integration of (1) valid across the window. At any hit \(r\) ranks from the center, \(w_r=\Phi(Y_{i+r})-\Phi(Y_i)\). The prime number theorem and partial summation give \(a,b,B\sim p_i/\sqrt L\), \(b-a\sim p_i/(2L^{3/2})\), and \(g_0=g(Y_i)\sim1/(2p_i\sqrt L)\) at the center. These estimates hold uniformly throughout the small window even if some targets are neither prime sums nor triangular. [Real phase identities and asymptotics](phase240_overshoot.md)

Fix \(\eta>0\), and consider an integer radius \(p_i^\eta\le R\le p_i^{19/40}\), with the statements below using only smaller radii. Every nearby upper prime is within \((1+o(1))p_i^{21/40}\) on its respective side. Indeed the closing estimate of Baker, Harman and Pintz gives more than \(0.09x^{21/40}/\log x\) primes in \((x,x+x^{21/40}]\) for all sufficiently large \(x\). Apply it at \(x=p_i\) and at \(x=p_i-p_i^{21/40}-1\) to cover each direction. The width of the entire window in the triangular index and in the raw lower cutoff is \(O(R\sqrt L)\), by the size of the individual terms and the spacing at most two between successive nonprimes. For any targets in this window their values of \(\pi(B(Y))\) therefore differ by \(O_\eta(R/\sqrt L)\), by Brun–Titchmarsh on a single enlarged interval of length \(O(R\sqrt L)\), whose logarithm is \(\gg_\eta L\). By (1) their \(\Phi\) values differ by \(O(R/\sqrt L)\), since their target difference is \(O(Rp_i)\). Using \(b-a=\pi(B)-\Phi\) gives

\[
 (b-a)-(B-t)=O_\eta(R/\sqrt L),\qquad
 g(Y)-g_0=O_\eta(R\sqrt L/p_i^2).                                  \tag{2}
\]

For the second estimate, variation of the numerator of the last quotient in (1), divided by its denominator, is \(O_\eta((R/\sqrt L)L/p_i^2)\). The relative variation of that denominator is \(O(RL/p_i)\), to be multiplied by \(O(1/(p_i\sqrt L))\). The bound therefore includes the effects of the actual omitted primes. [Baker, Harman and Pintz, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31), [Montgomery and Vaughan, Brun–Titchmarsh](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

For a triple of hits in such a window, let \(r_1,r_2>0\) be the two adjacent rank gaps, and let \(z_1,z_2\) be the changes in \(t-j\). Let \(W_{\rm span}\) be the difference between the largest and smallest upper prime of the window. Applying (2) on each of the two actual prime blocks shows that \(z_i/r_i=g_0\overline p_i+O_\eta(R\sqrt L/p_i)\), where \(\overline p_i\) is the mean of the actual block. Thus the integer minor has bound

\[
 |r_2 z_1-r_1 z_2|\le r_1r_2\left(g_0 W_{\rm span}+O_\eta(R\sqrt L/p_i)\right). \tag{3}
\]

The product of the adjacent gaps rather than the square of the radius is useful for unbalanced triples. Also the minor is divisible by \(\gcd(r_1,r_2)\gcd(z_1,z_2)\), since each product has both integer factors even if the factors share a prime. A finite version can compare the bound directly to this divisor, instead of to 1.

Independently, the previous lower determinant theorem forces collinearity in \((j,t)\) whenever the raw lower span \(H\) has \(H^3\le(8/5-\epsilon)\gcd(\Delta j,\Delta t) B_{\rm left}\log B_{\rm left}\). In particular the condition holds in our window if \(R\le c p_i^{1/3}L^{-1/3}\) with a sufficiently small fixed absolute \(c>0\). Indeed \(H\ll R\sqrt L\) and \(B_{\rm left}\log B_{\rm left}\asymp p_i\sqrt L\). This use of the lower theorem is independent of the distribution of the upper primes. [Previous lower projection theorem](ShortSpansForTriangularNonprimePrefixes.md)

The two projections give a line in \((i,t,j)\) once (3) forces the minor to vanish. For positive index advances between hits, \(u>v\): otherwise \(T(t+u)-T(t)\le vt+T(v)<vB+T(v)\le C(B_r)-C(B)\), using \(t<B\). Consequently the projection \(w=t-j\) separates the hits and neither projected line degenerates in a way that loses the conclusion. This argument simultaneously applies to all triples in the window, including ones whose middle point is the center.

For a one-sided forward window, \(W_{\rm span}\le p_i^{21/40}\) and \(r_1r_2\le R^2/4\). It follows from (3) that for any fixed \(\epsilon>0\), all hits in the window are on one line if

\[
 R\le(\sqrt8-\epsilon)p_i^{19/80}L^{1/4}.                            \tag{4}
\]

For a bilateral radius use \(W_{\rm span}\le(2+o(1))p_i^{21/40}\) and \(r_1r_2\le R^2\). The conclusion holds if \(R\le(1-\epsilon)p_i^{19/80}L^{1/4}\). In both statements the last term in (3) tends to zero, and immediately smaller windows are covered by embedding them in the stated window. Alternatively a weaker form of (2) with error \(O(RL^{3/2}/p_i^2)\), obtained without Brun–Titchmarsh, suffices for (4). The slower-detuning projection improves the naive logarithmic factor. In general a pointwise cap \(W_{\rm span}=O(p_i^\theta)\) on these windows gives the power \((1-\theta)/2\), subject to the separate lower projection and the cubic error. The estimates here do not improve the pointwise prime interval exponent \(\theta\).

## A larger typical radius with an exceptional count

Write \(X\le p_i\le2X\) and \(L_X=\log X\). Fix \(\eta>0\) and \(X^\eta\le R\le c X^{1/3}L_X^{-1/3}\) for sufficiently small fixed \(c\). Define \(W_R(i)=p_{i+R}-p_{i-R}\) for every center rank in the octave, whether or not it is a hit. The lower projection is automatic. The cubic error in (3) is \(O_\eta(R^3\sqrt{L_X}/X)=o(1)\). Thus a center whose window could contain a noncollinear triple must have \(W_R(i)\gg X\sqrt{L_X}/R^2\). This criterion holds for windows centered at any upper prime, using the corresponding central real \(a,b\) in (1)–(2), even when that center is not itself a hit.

Each adjacent prime gap contributes to \(\sum_i W_R(i)\) at most \(2R\) times. All primes in the enlarged band lie between \(X-o(X)\) and \(2X+o(X)\), by the short-interval bound already used. Hence \(\sum_i W_R(i)\ll XR\). The number of possible exceptional centers is

\[
 O_\eta(R^3/\sqrt{L_X}).                                             \tag{5}
\]

In particular it is a power saving for \(R=X^\alpha\), \(\eta\le\alpha<1/3\); at \(R=c X^{1/3}L_X^{-1/3}\) it is \(O(X/L_X^{3/2})\). This is a statement about all prime centers and does not imply a comparable proportion within the unknown set of exact hits. With the deeper almost-all theorem of Guth and Maynard one may also apply its Corollary 1.4 twice, to intervals of fixed integer length \(y=\lceil10R L_X\rceil\) starting at the integers \(p_i\) and \(p_i-y\), whenever \(R\ge X^{2/15+\delta}\). Outside \(O_\delta(Xe^{-c_0 L_X^{1/4}})\) centers, these intervals both have more than \(R\) primes. This gives \(W_R(i)\ll R L_X\), so all projections are collinear there in the same range. Translated starts are handled on a fixed number of enlarged dyadic bands. One can take the smaller of that exceptional bound and (5). [Guth and Maynard, Corollary 1.4](https://arxiv.org/html/2405.20552v2#S1)

These are local lines, distinct from the earlier plane containment for wider physical-prime blocks. The upper collinear-block proof there already compares the means of two genuine prime blocks on regular spans. The present argument supplies an unconditional smaller rank scale, a typical larger scale, and arithmetic tests that do not require such block regularity. [Earlier plane and regular collinear-block arguments](ThreeWayCurvatureBound.md)

## Primitive steps and exact arithmetic tests

Let \((k,m,n)\) be the positive primitive lattice direction of a line containing hits, with \(m>n\), and take a hit \((i,t,j)\) as origin. Write \((i+ck,t+cm,j+cn)\) for other lattice points, and \(B_c\) for the actual nonprime of count \(j+cn\). If an outer hit has displacement \((s,u,v)\), put \(d=\gcd(s,u,v)\); its multiplier is \(d\). An interior collinear hit is possible only at one of the integer multipliers \(1,\ldots,d-1\). This follows from Bézout applied to the components of the primitive direction. In particular \(d=1\) excludes every interior hit when (3) and the lower determinant make the outer line mandatory. Inside the small windows of this note, close positive secants also have \((m-n)/k\sim1/(2\sqrt L)\) by (1), so \(k\ge(2-o(1))\sqrt L\) and \(n\ge(2-o(1))L\).

At any positive hit multiplier \(c\), the true upper increment is

\[
 S_c=P(p_{i+ck})-P(p_i)=cm(t+1/2)+c^2m^2/2.
\]

For two positive multipliers \(a<b\) this implies

\[
 aS_b-bS_a=ab(b-a)m^2/2.                                             \tag{6}
\]

The difference of the actual block means is \((S_b-S_a)/((b-a)k)-S_a/(ak)=bm^2/(2k)\), so their upper physical span is at least this large. For an independent square test using two rank offsets \(r<s\), take \(a=r/\gcd(r,s)\), \(b=s/\gcd(r,s)\), and let \(S_a,S_b\) be the actual prime sum increments at offsets \(r,s\). If the upper projection is collinear then \(F=2(aS_b-bS_a)/(ab(b-a))\) is a positive integer square \(m_*^2\), where \(m_*\) is the triangular increment per unit of this two-dimensional rank direction. Also \((2S_a/a-a m_*^2)/m_*\) is the positive odd integer \(2t+1\). Checking that its square is \(8P(p_i)+1\) gives the converse for the three upper triangular prefixes with collinear \((i,t)\); this converse makes no claim about \(C\).

### Parity of the true prime sums

All newly counted primes are odd. Thus \(S_c\equiv ck\pmod2\), or

\[
 cm(2t+1+cm)\equiv2ck\pmod4.                                       \tag{7}
\]

If \(m\) is odd, the exact solutions modulo 4 of (7) are \(c=0\) and \(c=m(2k-2t-1)\), the latter an odd residue. The residue 2 makes the left side 2 and the right side 0, and for odd \(c\) divide by \(c\) and use \(m^{-1}\equiv m\pmod4\). If \(m\) is even the condition is \(c(m/2-k)\equiv0\pmod2\). When \(m\) is odd an outer multiplier \(d=3\) forces the permitted odd class to be 3, excluding both potential interior multipliers 1 and 2. For even \(m\) with \(m/2-k\) odd, an outer \(d=2\) also excludes any interior hit.

There is a further count residue from the true lower block. Let \(Q_c=\pi(B_c)-\pi(B)\) and \(\epsilon_B=B\bmod2\). Because \(B\ge4\), every newly counted even integer is a nonprime. The lower sum has parity \(cn-(\lfloor B_c/2\rfloor-\lfloor B/2\rfloor)\). Equating this to \(ck\bmod2\) gives

\[
 Q_c\equiv c(n-2k)-\epsilon_B\quad\text{or}\quad c(n-2k)-\epsilon_B+1\pmod4, \tag{8}
\]

since \(B_c=B+cn+Q_c\). Conditions (7) and (8) are necessary only, on the actual potential hit positions.

### The lower omitted-prime moment

Define \(M_c\) to count prime-before-nonprime ordered pairs in \((B,B_c]\), and put \(\Xi=m(2t+1)-n(2B+1)\), \(D=m^2-n^2>0\). The same lower expansion gives the identity

\[
 2M_c=c\Xi+c^2 D.                                                    \tag{9}
\]

In particular \(c\mid M_c\) for odd \(c\), also for even \(c\) if \(m,n\) have the same parity. For even \(c\) with opposite parities, \(M_c\equiv c/2\pmod c\). For any hit multipliers \(a<b\) such that \((B_a,B_b]\) contains no prime, every additional pair counted by \(M_b-M_a\) has one of the previous \(Q_a\) primes and a new nonprime. Therefore

\[
 2n Q_a=\Xi+(a+b)D,\qquad
 \frac{n}{\gcd(m,n)}\ \bigm|\ 2t+1+(a+b)m.                           \tag{10}
\]

The divisibility follows by reduction modulo \(n\); exchanging the two triangular increments similarly gives \(m/\gcd(m,n)\mid 2B_a+1+(b-a)n\). A fixed prime-free lower interval can contain at most two hits on a line with \(D>0\), since at fixed \(Q_a\) equation (10) determines the sum of any pair of multipliers. These tests use the actual lower prime omissions, independently of the analytic determinant estimate.

### Small exact controls

The genuine upper prefixes at primes \(5,11,1327\) have ranks \(3,5,217\), sums \(10,28,133386\), and triangular indices \(4,7,516\). The first pair has \(k=2,m=3,c=1\), satisfying the odd permitted residue in (7). For the three upper prefixes together \((a,b)=(1,107)\) in the two-dimensional test, and its purported square is \(262900/11342\), which is nonintegral. This correctly detects noncollinearity. For the genuine lower triangular prefixes at \(B=9,34\), the matched indices are \(7,29\). Here \((m,n)=(11,9),c=2\) in the lower projection, \(Q_2=7\), and the actual pair count in (9) is 74. These small controls were checked using direct integer sums and trial-division primality. Only the value 28 of these controls is known to be in all three sequences.
