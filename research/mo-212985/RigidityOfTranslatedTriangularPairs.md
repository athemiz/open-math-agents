# A unique translation of a triangular pair

Suppose \(T(t)=Y,\ T(B)=Y+U,\ 0\le t<B\), and \(p>2B\) is prime. If nonnegative integers \(a,c\) and an integer \(k\) satisfy \(T(a)=Y+kp,\ T(c)=Y+U+kp\), then \(a=t,\ c=B,\ k=0\). The indices \(a,c\) and the signed translation \(k\) have no size restriction. [Lean theorem](SeparacaoDosPrefixosTraduzidos.lean)

To see this, put \(h=B-t,\ J=B+t+1,\ h'=c-a>0\). Both pairs give the same positive difference, so \(h'(c+a+1)=2U=hJ\). Since \(h'(h'+1)\le 2U\le B(B+1)\), we have \(h'\le B\). The quadratic congruence for each triangular sum has just the two possibilities \(a\equiv t,-t-1\bmod p\) and \(c\equiv B,-B-1\bmod p\). This leaves \(h'\equiv\pm h,\pm J\bmod p\). In the indicated range this yields \(h'=h\) or \(h'=p-J\). In the latter case \(h'\) is coprime to \(J\), hence divides \(h\). Since \(p\ge2B+1=h+J\), it is also at least \(h\). Thus \(h'=h\), the two sums of indices agree, and both indices agree. The theorem includes the prime \(p=2B+1\).

There are counterexamples with \(p=2B-1\) for every prime \(p\ge5\). Set \(B=(p+1)/2,\ t=B-3,\ a=t+p,\ c=a+1\). The new pair is the common translate by \((p-2)p\), as verified parametrically in the same Lean source.

## A real prime where the unique translation is nonzero

At \(p=34\,059\,983\) the true prime sum is \(Y=34\,466\,890\,104\,765\). The first nonprime-sum endpoint reaching that target is \(8\,585\,108\), and the sum of the primes through it is \(U=2\,385\,146\,568\,714\). There is **exactly one** signed multiple \(kp\) by which \(Y\) and \(Y+U\) can both be moved to triangular numbers. It has \(k=-655\,998\), and the two triangular indices are \(4\,924\,146\) and \(5\,386\,790\). The smaller target is \(12\,123\,609\,376\,731\). A direct evaluation gives the pair, then the theorem above applies because twice the larger index is less than \(p\). The Lean statement uses the actual prime prefix and its canonical cutoff and proves both directions. [Certified application](UnicaTranslacaoNoFalsoPrimo.lean) · [Original prime sums and brackets](FalsoSobreviventeLacuna.lean)

At an actual coincidence beyond the verified range, the true endpoint has \(p>2B\), so the unique translation for its triangular pair is zero. Distinguishing that case for every future prime is still required.
