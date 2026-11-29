# A continuous effective exclusion for primitive directions from 28

At a second coincidence let \(p,t,B\) be the terminal prime, triangular index and terminal nonprime. Measure the three rank increments from the known coincidence at 28:
\[
 K=\pi(p)-5,\qquad W=t-7,\qquad J=B-\pi(B)-5,\qquad D=W-J .
\]
Put \(g=\gcd(K,W,J)=\gcd(K,W,D)\) and \(n=D/g\). **At any second coincidence with \(B\le e^{10{,}000}\), one must have \(n\ge4\).** The same calculation also yields
\[
 \frac{t-(B-\pi(B))}{\gcd(\pi(p),t,B-\pi(B))}\ge4 ,
\]
when measuring the three ranks directly from the empty prefixes. Both inequalities are necessary conditions for the original problem in this range. For example, they exclude a second coincidence whose three ranks share a gcd equal to their positive triangular-minus-nonprime rank difference. [Asymptotics and definition of the primitive directions](ExponentLabels.md)

## Bounds on one closed cell

Use \(L=\log B\), \(V(x)=2P(x)/x^2\). For \(\pi(x)/x\) the verifier uses Axler's two reciprocal bounds with their full seven positive coefficients. Both denominators stay positive and the bounds are increasing as functions of \(u=1/\log x\) here. The larger threshold in the two counting estimates is \(1{,}751{,}189{,}194{,}177<e^{31}\). [Axler, Theorems 1.3 and 1.4](https://arxiv.org/pdf/2203.05917#page=2)

For the prime mass use \(G(u)=\sum_{h=1}^6 (h-1)!\,u^h/2^{h-1}\). At every \(x\ge e^{31}\),
\[
             |V(x)-G(1/\log x)|<0.09/(\log x)^4 .
\]
Here are details with the initial endpoint included. Write \(A=2\cdot10^{12}\), \(f(t)=t/\log t\), \(R(t)=\vartheta(t)-t\), \(H(t)=t^2G(1/\log t)/2\), \(c=0.024334\). For \(t\ge A\), Axler's bound gives \(|R(t)|<ct/\log^3t\). We have \(H'=f-(720/64)t/\log^7t\), \(0<f'<1/\log t\), and partial integration of \(P=\int f\,d\vartheta\) on \((A,x]\) gives
\[
 P(x)-H(x)=P(A)-H(A)-f(A)R(A)+f(x)R(x)
 -\int_A^x f'(t)R(t)\,dt +\frac{720}{64}\int_A^x\frac{t\,dt}{\log^7t}.
\]
For \(u=1/\log A<1/28\), the older sum bounds enclose \(V(A)\) between \(F_{3/10}(u)\) and \(F_{53/40}(u)\), where \(F_a(u)=u+u^2/2+u^3/2+au^4\). Hence \(2|P(A)-H(A)-f(A)R(A)|/A^2<(0.6+2c)u^4<u^4\). After normalizing at \(x\), this term contributes less than \(0.01/\log^4x\), since \(A/e^{31}<2/28\) and \(t^{-2}\log^4t\) decreases. For \(a=4,7\), \(\int_A^x t/\log^a t\,dt\le x^2/[(2-a/28)\log^a x]\) by differentiation. The total coefficient in front of \(1/\log^4x\) is therefore less than \(0.01+2c+2c/(2-4/28)+22.5/[(2-7/28)31^3]<0.09\). [Axler, initial prime-mass bounds](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3) · [Axler, Proposition 1.1 for the Chebyshev function](https://arxiv.org/pdf/2203.05917#page=1)

On \(l\le L\le r\), \(31\le l<r\le10{,}000\), set \(q=p/B\). Since \(P(B)<C(B)\) in this range, \(q>1\). The exact mass equation gives
\[
 q^2 V(p)=1+1/B-V(B),\qquad \log p=L+\log q .
\]
For an initial upper bound take \(q_0=1+\lfloor\sqrt{3\lceil r\rceil+30}\rfloor\). Its square exceeds \(3r+30\), and \(\log q_0<6\). Hence \(2P(q_0B)/B^2>q_0^2/(r+6)>1+1/B\), so the upper endpoint \(p\) is below \(q_0B\). Repeated interval substitution in the mass equation contracts the enclosure for \(q\). In the arithmetic \(1/B\) is bounded by \(10^{-\max(13,\min(80,\lfloor l/3\rfloor))}\), using \(e^{31}>10^{13}\) and \(e^3>10\).

Let \(v=t/B\), \(f=(B-t)/B\). The equalities
\[
 \frac{(t+1/2)^2}{B^2}=1+1/B-V(B)+1/(4B^2),\qquad
 f=\frac{V(B)}{1+1/B+v}
\]
give bounds for both quantities without subtracting nearly equal computed numbers. The three normalized ranks have exact expressions
\[
 \frac K B=q\,\frac{\pi(p)}p-\frac5B,\qquad
 \frac W B=v-\frac7B,\qquad
 \frac D B=\frac{\pi(B)}B-f-\frac2B .
\]
The verifier checks that their lower bounds are all positive. For positive integer \(n\) enumerate integers \(k,w\) with
\[
 \frac{k}{n}\in[K/D],\qquad
 \frac{w}{n}\in[W/D],\qquad
 \frac{w}{k}\in[W/K],\qquad \gcd(n,k,w)=1 ,
\]
where brackets denote rational enclosures obtained on that cell. All three conditions are necessary. If a coarse cell yields none, its entire closed interval is excluded. Otherwise bisect it until either excluded or at the stated resolution.

The logarithm routine uses the positive series for \(2\operatorname{atanh}((x-1)/(x+1))\) after reduction to \([1,2]\), with a geometric tail bound. Between hundredth-grid anchors, upper and lower Taylor polynomials of degrees three and four enclose \(\log(1+u)\). All subsequent calculations use rational arithmetic, outward rounding, or integer square roots. Starting with the 9,969 closed unit intervals from 31 to 10,000, the verifier found no surviving direction for \(n=1,2,3\), even before requiring parity or testing any new prime prefix. An independent replay with direct rational logarithm enclosures excluded all five preliminary windows that survived a coarser computation. The same inequalities cover the empty anchor because each offset term was bounded between its negative extreme and zero. [Verifier](check_log_windows.py) · [Complete output](log-windows.json)

Over the shorter interval \(31\le\log B\le120\), the same verifier considered every \(n\le10\). Only two primitive triples \((n,k,w)\) survived the inequalities. These were \((7,85,544)\) on \([40.6420995,40.6422015]\) and \((10,179,1650)\) on \([84.2661762,84.2661912]\). Every endpoint here bounds \(\log B\). Actual coincident sums would require the original three prefix equalities at integer cutoffs. [Full record for the first ten directions](first-ten.json)

For the lower end of the interval, every \(B\le e^{31}\) has \(C(B)<T(\lceil e^{31}\rceil)\), itself below the established continuous bound. Thus exclusions starting at \(L=31\) join the range already checked for arbitrary rank increments. This calculation can rule out small values of \(n\) at enormous cutoffs. A second coincidence with larger primitive excess is a separate possibility. [Continuous computation](../cruzamentos-triangulares-primos/Range2684.md)
