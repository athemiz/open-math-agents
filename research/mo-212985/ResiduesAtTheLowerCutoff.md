# Prescribing the lower prime sum on consecutive upper prime prefixes

Let \(B(Y)\) be the first integer with \(C(B(Y))\ge Y\). Fix a modulus \(M\ge2\) and a residue \(a\). A positive lower proportion of primes \(p\) lie in blocks of \(\gg_M\sqrt{\log p}\) consecutive primes throughout which

\[
 U=P(B(P(p)))\equiv a\pmod M.
\]

In fact \(U\) is constant on each block. The blocks occur in strings of \(M\) adjacent sub-blocks, each of length \(\asymp_M\sqrt{\log p}\), on which \(U\) visits all residues in cyclic order.

For fixed \(M\), Maynard's theorem gives at least \(c_M X/\log X\) starts of strings of \(M+1\) consecutive primes \(q_0,\ldots,q_M\), all congruent to 1 modulo \(M\), with \(q_0\le X/2\) and \(q_M-q_0=O(\log X)\). Remove the starts below \(\eta_M X\), choosing \(\eta_M>0\) sufficiently small by the prime number theorem. Also remove every string containing a prime gap shorter than \(\delta_M\log X\). The number of such gaps through \(X\) is \(O(\delta_M X/\log X)\), and a gap occurs in at most \(M\) strings. A sufficiently small fixed \(\delta_M>0\) leaves \(\gg_M X/\log X\) starts. [Maynard, Theorem 3.3](https://arxiv.org/pdf/1405.2593) · [Goldston, Pintz and Yıldırım, Theorem 3](https://real.mtak.hu/10064/1/pintz.pdf)

For some \(0\le j<M\), \(P(q_j)\equiv a\bmod M\), since these \(M\) successive prime sums advance by one modulo \(M\). Write \(q=q_j,\ q'=q_{j+1}\). A chosen gap has at most \(M\) preimages, so there are \(\gg_M X/\log X\) distinct gaps. For \(C(q)<Y\le C(q'-1)\) the cutoff belongs to \((q,q')\), with constant \(P(B(Y))=P(q)\). This interval of values has length

\[
 C(q'-1)-C(q)=\sum_{q<n<q'} n\gg_M X\log X .
\]

In this range the prime-prefix steps have size \(O(X\sqrt{\log X})\). Indeed \(C(q'-1)\le T(X)\), while \(P(2X\sqrt{\log X})>T(X)\) for large \(X\), by the prime-sum asymptotic. Thus the interval contains \(\gg_M\sqrt{\log X}\) consecutive genuine prime prefixes. The intervals from distinct prime gaps are disjoint. Altogether we counted \(\gg_M X/\sqrt{\log X}\) primes below \(2X\sqrt{\log X}\). For an arbitrary large upper bound \(Z\), take \(X=\lfloor Z/(3\sqrt{\log Z})\rfloor\) to obtain a positive lower proportion among all primes up to \(Z\).

The lower bound \(q\ge\eta_M X\) also gives \(C(q)\gg_M X^2\). The prime-sum asymptotic gives \(p\gg_M X\sqrt{\log X}\) throughout the block. Its steps have at least that size, and its width is \(O(X\log X)\) by Maynard's diameter bound. This proves the matching upper bound on the block length. Since \(C(q')=C(q'-1)\), successive gaps of the same string give adjacent intervals of prime prefixes, without omissions. All \(M\) sub-blocks are therefore consecutive.

## Two large prime factors forced by the true lower sum

Fix \(K\ge3\). A positive lower proportion of upper primes lie in blocks such that **every prime factor of either outside squarefree part \(d_1,d_2\) would have to exceed \(K\)** at any coincidence in the block. Moreover, both parts would have to contain distinct prime factors above \(K\) that are \(2\bmod3\).

Prescribe \(U\equiv1\bmod3\), and \(U\equiv q\bmod q^2\) for every prime \(5\le q\le K\). The Chinese remainder theorem gives one residue modulo \(3\prod_{5\le q\le K}q^2\). For each such \(q\), the valuation of \(U\) is one, so the two outside squareclasses must both be nonzero squares modulo \(q\). Thus \(q\) divides neither. The primes 2 and 3 are already absent from either squareclass. Since \(3\nmid U\), both classes are \(17\bmod24\). Each therefore has a prime factor \(2\bmod3\), and the two prime factors are distinct because the classes are coprime. In particular \(d=d_1d_2>K^2\). This simultaneously excludes arbitrarily large kernels containing even one prime factor at most \(K\). The density constant depends on the fixed \(K\). [Arithmetic of the two outside terms](OuterTermsOfThePrimeSums.md)

The same construction can exclude any fixed finite list of additional positive squarefree kernels \(d>1\). For each choose a distinct odd prime \(q_d>K\), prime to \(3d\), where \(d\) is a quadratic nonresidue. Such primes exist by quadratic reciprocity and Dirichlet's theorem. Add \(U\equiv q_d\bmod q_d^2\) to the prescription. Both squareclasses would have to be nonzero squares there, which contradicts the character of their product \(d\). These restrictions concern the indicated blocks. They leave open the existence of an isolated coincidence elsewhere.
