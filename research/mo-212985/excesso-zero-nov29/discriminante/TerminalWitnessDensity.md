# A positive proportion of terminal primes detect each nonsquare overlap

Suppose \(Y=P(p)=C(B)>0\) is an actual overlap between a prime prefix and a nonprime prefix, with the last prime \(p\) and last nonprime \(B\). Set \(D=8Y+1\). Fix
\[
 \frac12+\frac1{2\sqrt e}<\theta<1,\qquad
 \frac1{2\sqrt e}<\eta<\theta-\frac12 .
\]
For all sufficiently large \(p\), consider **any** interval \(I\subset[p/2,p)\) of length \(H=p^\theta\), allowing rounding of the endpoints by a bounded amount. If \(Y\) is not triangular, at least \(c_{\theta,\eta}H/\log p\) distinct actual primes \(q\in I\) admit a witness consisting of one odd prime \(\ell\le p^\eta\) such that
\[
  v_\ell(D-8q)=1,\qquad \left(\frac{8q}{\ell}\right)=-1. \tag{1}
\]
If \(Y\) is triangular, there are no such witnesses, at any height. The statement applies to a single overlap and requires no hypothesis on a second overlap or on any reduced denominator.

Indeed a triangular \(Y\) makes \(D\) an odd square, and (1) forces \(D\equiv8q\bmod\ell\) to be a quadratic nonresidue. For positive integral \(Y\), an odd square \(D\) conversely gives \(Y=T((\sqrt D-1)/2)\). At large heights \(D\asymp p^2/\log p\) and \(B\sim p/\sqrt{\log p}\) by the prime number theorem and partial summation. Thus every selected \(q\) lies strictly between the genuine cuts. Removing only that prime leaves \(p\) as the last summand. With \(d\) the squarefree part of \(D-8q>0\), (1) also makes \(x^2-dy^2=8q\) insoluble modulo \(\ell\). There are \(O(H/\log p)\) primes in the interval by Brun–Titchmarsh, giving the proportion in the title. [Genuine examples and the norm equation](PrimeDeletions.md)

The equivalence allows the obstruction-free case. To settle the original conjecture one would still need to produce a witness at every genuine overlap other than 28, or deal with the obstruction-free overlaps by another argument.

## Harmonic mass of prime nonresidues

We record the uniform estimate that supplies enough moduli for averaging. Choose constants \(a,b\) with
\[
 \tfrac14<b,\qquad b/\sqrt e<a<b,\qquad 2a<\eta.
\]
For large nonsquare \(D\equiv1\bmod8\), let \(\chi(n)=(n/D)\) be the Jacobi character on its full modulus. It is nonprincipal: choose a nonresidue at one prime with odd valuation in \(D\) and quadratic residues at the other primes, and apply the Chinese remainder theorem. We claim
\[
 \sum_{\substack{\ell\le D^a,\ \ell\ {\rm prime}\\\chi(\ell)=-1}}\frac1\ell
 \gg_{a,b}1. \tag{2}
\]
Every such \(\ell\) is odd and coprime to \(D\); reciprocity gives \((D/\ell)=-1\).

Write \(X=D^b\), \(y=D^a\), and \(u_D=\varphi(D)/D\). The count \(U(T)\) of integers \(n\le T\) coprime to \(D\) is \(u_DT+O(2^{\omega(D)})\) by inclusion and exclusion. Here \(2^{\omega(D)}=D^{o(1)}\) and \(u_D^{-1}=D^{o(1)}\). Norton's Burgess bound for characters of bounded order gives \(\sum_{n\le X}\chi(n)\ll X D^{-\delta}\) for some \(\delta>0\) depending on \(b\). In the bound with parameter \(r\), the power of \(D\) after division by \(X\) is \((1/4-b)/r+1/(4r^2)+\varepsilon\). Choose \(r\) large and then \(\varepsilon\) small. For order two the bounded-order factor is one, including for this possibly imprimitive character. Hence \((1/2+o(1))Xu_D\) integers through \(X\) have \(\chi(n)=-1\). [Pollack, Proposition 2.1](https://arxiv.org/pdf/1508.05035#page=3)

Bound the units with a prime factor greater than \(y\). For \(y<\ell\le X/D^\tau\), where \(0<\tau<b-a\) is small and fixed, sum \(U(X/\ell)\) over those primes. Mertens' theorem gives an upper bound \((\log(b/a)+o(1))Xu_D\), since the total inclusion-and-exclusion error is \(O(XD^{-\tau}2^{\omega(D)})\). For larger prime factors write \(n=k\ell\) with \(k\le D^\tau\) coprime to \(D\). The prime counting upper bound then gives
\[
 \sum_{\substack{k\le D^\tau\\(k,D)=1}}\pi(X/k)
 \ll_b \frac X{\log D}
       \sum_{\substack{k\le D^\tau\\(k,D)=1}}\frac1k
 \ll_b \tau Xu_D ,
\]
uniformly for \(0<\tau<b/2\) once \(D\) is sufficiently large in terms of \(\tau\). For the harmonic sum extend to the Euler product over primes up to \(D^\tau\) not dividing \(D\). Mertens' product bound costs \(O(\tau\log D)\) before removing the factors of \(D\). The omitted prime divisors of \(D\) larger than \(D^\tau\) number at most \(1/\tau\) and their inverse Euler factors have product \(1+o_\tau(1)\).

Since \(\log(b/a)<1/2\), choose \(\tau\) so small that at least \(c Xu_D\) of the negative-character integers have all prime factors at most \(y\). Each has a prime factor \(\ell\le y\) with \(\chi(\ell)=-1\). Such a prime accounts for at most \(U(X/\ell)\) integers. The total error in summing these bounds is \(O(y2^{\omega(D)})=o(Xu_D)\), proving (2). Greedily choose a subset \(\mathcal L\) of these primes with the sum of reciprocals between a fixed positive constant and that constant plus one. Since \(D\ll p^2\) and \(2a<\eta\), all moduli in \(\mathcal L\) are at most \(p^\eta\) for large \(p\).

## First and second moments on the terminal interval

For \(\ell\in\mathcal L\) count primes \(q\in I\) in the reduced class \(D/8\bmod\ell\), with weight \(\log q\). The short-interval Bombieri–Vinogradov theorem of Perelli, Pintz and Salerno gives their summed weight as
\[
 H\sum_{\ell\in\mathcal L}\frac1{\ell-1}+o(H).
\]
Their theorem gives maximal errors for all reduced residue classes, starting points between \(p/2\) and \(p\), and lengths up to \(H\). It applies with any modulus exponent strictly between \(\eta\) and \(\theta-1/2\), since \(\theta>3/5\). Removing the proper prime powers from their von Mangoldt sum costs \(O(p^{\eta+1/2}\log^2p)=o(H)\), even using the crude bound for all prime powers up to \(p\). Rounding the interval has no effect on the error. [Perelli–Pintz–Salerno, equation (2) and theorem, pp. 529–530](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf#page=2)

For \(\ell\le(\log p)^2\), subtract the weight in the unique lift \(D/8\bmod\ell^2\). The same theorem applies simultaneously to these distinct squared moduli. The total subtraction is \(H\sum1/\varphi(\ell^2)+o(H)\), at most a third of the corresponding first main terms, up to \(o(H)\). For \(\ell>(\log p)^2\) use at most \(1+H/\ell^2\) integers in that lift. Their summed weight is
\[
 O\!\left(\log p\left[p^\eta+
       H(\log p)^{-2}\sum_{\ell\in\mathcal L}\ell^{-1}\right]\right)=o(H).
\]
After these subtractions every counted incidence satisfies (1). If \(w(q)\) counts the remaining witnesses from \(\mathcal L\), then \(\sum_{q\in I,\ q\ {\rm prime}}w(q)\gg H/\log p\).

For two distinct selected moduli the Chinese remainder theorem gives one reduced class modulo \(\ell_1\ell_2\) before subtraction. Since \(2\eta<\theta\), Brun–Titchmarsh bounds its prime count by \(O_{\theta,\eta}(H/(\ell_1\ell_2\log p))\). The one-modulus bound for the diagonal is \(O_{\theta,\eta}(H/(\ell\log p))\). The upper bound on the selected harmonic mass now gives \(\sum w(q)^2\ll_{\theta,\eta}H/\log p\). Cauchy's inequality proves the claimed number of distinct primes with \(w(q)>0\). All distribution estimates are uniform in the selected classes, which may depend on the particular overlap. [Montgomery–Vaughan, large sieve and Brun–Titchmarsh](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)
## Measured terminal windows

The archived prime and nonprime prefix intersections contain eleven nontriangular examples with a nonempty interval between the two cuts. For each example we inspected every prime in the open interval \((\max(B,p-100000),p)\). Among 49,058 primes, 27,413 have at least one witness satisfying (1) with \(\ell\le997\), giving 38,674 witness pairs in total. A segmented sieve and a second primality test independently enumerate the same primes. These fixed finite windows give exact measurements. The theorem above uses growing intervals with an unspecified starting height. Run `python -B check_witness_windows.py --check` to reproduce the counts. [Verifier](check_witness_windows.py) · [Counts by overlap](witness_windows.json) · [Input intersections](../../auditoria_normas_a154587.json)
