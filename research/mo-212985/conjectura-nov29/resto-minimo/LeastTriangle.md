# The least triangular representative modulo a semiprime lower prime sum

Let \(T(t)=t(t+1)/2\), let \(P(b)\) be the sum of all primes through \(b\), and let \(C(b)=T(b)-P(b)\). Consider a nonprime cutoff \(b\) for which \(C(b)=T(t)>0\), and write \(U=P(b)>0\). If **\(U\) is semiprime**, then \(T(t)\) is the **least nonnegative triangular number in its residue class modulo \(U\)**. In particular \(T(t)\bmod U\) cannot be triangular. This conclusion already holds for the intersection of two sequences. It applies to an individual coincidence even if \(T(t)\) also happens to be a prime prefix.

The reduction and its arithmetic obstruction can be checked in Lean. The application to the genuine sums at every height additionally uses the published continuous computation and explicit estimates for \(P(b)\). [Lean proof](MinTriangular.lean) · [Original question](https://mathoverflow.net/questions/212985)

## A prime factor larger than the triangular index

Write \(h=b-t\) and \(J=b+t+1=2t+h+1\). Then \(2U=hJ\) and \(h,J\) have opposite parity. At the large cutoffs considered below, \(h>4\) and \(J>3h\). If \(U\) has two prime factors counted with multiplicity, \(2U\) has three. The odd factor among \(h,J\) is prime and the even one is twice a prime: both exceed 2, so dividing the even factor by 2 gives a factorization of \(U\) into two integers greater than 1. In particular \(J=q\) or \(J=2q\) for a prime \(q\).

Suppose \(r<t\) and \(U\mid T(t)-T(r)\). Since

\[
               2(T(t)-T(r))=(t-r)(t+r+1),
\]

\(q\) must divide one of the two positive factors. In both cases \(t<q\). If \(J=q\), both factors are strictly smaller than \(q\). If \(J=2q\), then \(t+r+1=q\), which gives \(2r+1=h\). Writing \(T(t)-T(r)=kU\) now gives

\[
             J(J-2h)= (J-h)^2-h^2=8kU=4khJ .
\]

It follows that \(q=(2k+1)h\), contradicting \(1<h<q\). Lean proves the implication for \(J=q\) or \(2q\) assuming \(h\ge2\), and derives that shape from semiprimality assuming \(h>2\). These two cutoffs for \(h\) serve different purposes. For example \(b=8,t=6\) gives the algebraic data \(h=2,J=15,U=15\), with \(T(6)-T(3)=15\). This example uses \(U=T(8)-T(6)\); the genuine prime sum at 8 is 17.

For \(b>46\,000\,250\,000\,000\), the explicit prime-sum estimates used in the preceding work give \(b/(2\log b)<h<(b+1)/30\) at every lower coincidence and \(T(b)/U> \log b-0.52\). Thus \(h>4\), \(J>3h\), \(Y=T(t)>U\), and \(U=hJ/2>2b+1\). For smaller \(b\), the continuous search lists 20 nontrivial lower coincidences (the additional pair at \(b=1\) has \(U=0\)). The factorization check below finds no earlier congruent triangular number in **any** of the 20 cases and checks \(T(t)>U\) in every case. This establishes the assertion at every height. [Prime-sum estimates](../../excesso-zero-nov29/restos-finitos/RestosAteMil.md) · [Continuous range](../novo-fronte/README.md) · [Catalog](../../cobertura_36t.json) · [Residues for all 20 cutoffs](roots.json)

## All the triangular indices in the semiprime case

At a large cutoff as above, write \(U=pq\), where \(p\) divides \(h\) and \(q\) divides \(J\). These are distinct odd primes because \(h>4\) and \(J>3h\). If \(h=p\) and \(J=2q\) then \(q>p\). If \(h=2p\) and \(J=q\) then again \(q>p\). We have \(b\equiv t\pmod p\) and \(b\equiv-t-1\pmod q\). Modulo either prime, \(T(r)\equiv T(t)\) precisely when \(r\equiv t\) or \(r\equiv-t-1\). The two residues are distinct modulo both primes, since \(2t+1=J-h\) is coprime to \(pq\). The Chinese remainder theorem therefore gives exactly four possibilities

\[
       T(r)\equiv T(t)\pmod U
       \quad\Longleftrightarrow\quad
       r\equiv t,\ b,\ -b-1,\ \text{or }-t-1\pmod U .
\]

Because \(2b+1<U\), the first four nonnegative indices are \(t,b,U-1-b,U-1-t\), in that order. This determines the next triangular number in the progression even above the known two: it is \(T(U-1-b)=T(t)+((U+1)/2-b)U\). In particular, among all nonnegative \(T(t)+kU\) with \(k<(U+1)/2-b\), the only triangular ones occur at \(k=0,1\). [Lean verification of the four residue classes](FourResidues.lean)

## A factorization test with no semiprimality assumption

Put \(g=\gcd(h,J)\), \(u=h/g\), \(v=J/g\), \(X=v-u\) and \(M=uv\). Then \(\gcd(X,M)=1\) and \(X\) is positive and odd. Suppose \(A=T(r)<T(t)\) is congruent to \(T(t)\) modulo \(U\). Since \(g\) is odd and \(g^2\mid U\), it follows from \(8T(t)+1=(J-h)^2\) that \(g\mid 2r+1\). Put \(z=(2r+1)/g\) and

\[
         D=(X-z)/2,\qquad E=(X+z)/2.
\]

These integers satisfy \(0<D<E<X\), \(D+E=X\), and \(DE=kM\) with \(k=(T(t)-T(r))/U\). Conversely, each such \(D,E\) with \(M\mid DE\) gives an earlier congruent triangular number of index \(r=(g(E-D)-1)/2\).

Every full prime power dividing \(M\) goes wholly into one of \(D,E\), since their sum is coprime to \(M\). For each split \(ac=M\) with \(\gcd(a,c)=1\), require \(a\mid D\) and \(c\mid E\). The smallest positive \(D\) satisfying both is obtained from \(D=ad\), \(d\equiv X a^{-1}\pmod c\). Increasing it adds \(M>X\), so it suffices to test this candidate. This enumerates **every** earlier triangular representative even if the least nonnegative integer representative is not triangular.

* If \(v\) is a prime power, one of \(D,E\) would have to be at least \(v\). There is no earlier representative.
* If \(v=2q^e\) for an odd prime \(q\), \(q^e=v/2\) cannot divide \(D<X/2\), and \(E<X<v\). Thus \(E=v/2\), \(D=v/2-u\), and \(u\mid v/2\) from \(uv\mid DE\). This forces \(u=1\), \(z=1\), and \(r=(g-1)/2\). This one candidate does occur when \(u=1\) and \(X>1\): \(DE/M=(q^e-1)/2\). It is the unique earlier representative in that case.
* If \(u>1\), let \(s\) be any full prime power in \(u\). The side containing \(s\) must also contain a full prime power \(Q\) of \(v\), since the other side cannot absorb all of \(v\). Thus \(sQ\le E\). In the special case where \(A\) is the canonical remainder, \(z^2<4uv\) and \(v/u=4k+2+(z^2-u^2)/(uv)<4k+6\). Consequently
  \[
       Q<\left(2k+\tfrac52+\sqrt{4k+6}\right)\frac u s .
  \]
  For \(u\) a prime power one can take \(s=u\). This supplies an additional exclusion when all full prime powers in \(v\) are too large.

For a small genuine example take \(b=34\). Here \(P(34)=160\), \(C(34)=435=T(29)\), and \((u,v)=(5,64)\). The prime-power case proves that 435 is the least triangular number in its residue class modulo 160, although the least integer in the class is 115. The earlier bounds for triangular remainders use a recurrence and also address larger numbers of factors. The unrestricted conjecture permits a nontriangular remainder and more than two prime factors in the lower prime sum. [Recurrence for triangular remainders](../fator-entre-cortes/RestosTriangularesMaiores.md)

## Reproduction

Compile the two Lean files with Lean 4.33.1, Mathlib, the official statement module and the compiled `BaseDaProva.olean` on `LEAN_PATH`. Both files print their axiom reports. [Shared Lean definitions](../../BaseDaProva.lean)

Run `python3 -B check_roots.py --out replay.json` in this directory. The default input is the catalog at its published relative path. Alternatively use `--catalog /path/to/cobertura_36t.json`. The script factors \(u,v\) by trial division with a sieve, enumerates all 2,280 splits across the actual 20 lower coincidences, and checks uniqueness of the list of earlier triangular numbers. It also compares the algorithm against direct enumeration for 11,175 integer endpoint pairs and checks all indices over a complete period in 641 semiprime examples satisfying the stated size and parity conditions. The endpoint pairs in the direct controls are algebraic test inputs. [Verifier](check_roots.py) · [Saved results](roots.json)
