# Valuações compartilhadas pelos dois complementos

Escreva \(T(n)=n(n+1)/2\), \(P(n)=\sum_{q\le n,\ q\ {\rm primo}}q\) e \(C(n)=T(n)-P(n)\). Num encontro genuíno \(Y=T(t)=C(B)=P(p)\), use \(p\) primo e

\[
 U=P(B),\qquad V=C(p),\qquad
 h=B-t,\quad J=B+t+1,\quad d=p-t,\quad e=p+t+1.
\]

Então \(hJ=2U\), \(de=2V\) e \(e-d=J-h\). Este texto trata da partilha de fatores de \(U\) com \(V\), além da [partilha anterior de \(U\) com \(Y\)](../../excesso-zero-nov29/divisores-entre-somas/SharedPrimeFactors.md). Nenhuma condição de quadratura em um prefixo vizinho é necessária.

## Transporte de potências completas

Sejam \(A\mid h\) e \(K\mid J\) potências primas maiores que 1, de bases \(a,k\). Suponha \(a\nmid J\), \(k\nmid h\) e \(AK\mid 2V\). Então

\[
                             AK\le p+B+1.                         \tag{1}
\]

De \(e-d=J-h\) segue que \(a\) e \(k\) não dividem simultaneamente \(d,e\). As potências inteiras \(A\) e \(K\) ficam assim em um único fator cada. Se estão no mesmo, \(AK\) divide \(d\) ou \(e\). Se \(A\mid d\) e \(K\mid e\), ambas dividem \(d-h=e-J=p-B\). Se \(A\mid e\) e \(K\mid d\), ambas dividem \(e+h=d+J=p+B+1\). As duas bases são distintas e todos os quatro possíveis múltiplos positivos são no máximo \(p+B+1\).

O enunciado se estende a divisores compostos inteiros \(A,K\) quando cada divisor fica inteiro num dos dois fatores superiores e \(\gcd(A,K)=1\). Nesse caso, a mesma prova vale por divisibilidade direta, sem precisar inferir a posição dos fatores primários.

## Quando \(P(B)\) divide \(C(p)\)

Suponha agora \(U\mid V\), e ponha \(g=\gcd(h,J)\). Necessariamente \(g\mid d,e\). De fato, para uma potência prima \(q^v\mid g\), temos \(q^v\mid e-d\) e \(q^{2v}\mid de\). Se uma das duas valorações de \(d,e\) fosse menor que \(v\), a outra seria igual e o produto teria valoração menor que \(2v\).

Ponha \(H=h/g\), \(F=J/g\), \(D=d/g\), \(E=e/g\). Temos \(H,F\) coprimos e \(HF\mid DE\). Como \(E-D=F-H\), cada potência prima completa de \(HF\) é atribuída inteira a \(D\) ou \(E\). Em particular, se \(K\mid F\) está todo em um daqueles fatores, toda potência prima \(A\mid H\) satisfaz \(AK\le(p+B+1)/g\), pela prova de (1) com os índices normalizados. Consequentemente

\[
 H\mid \operatorname{lcm}\left(1,\dots,
          \left\lfloor\frac{p+B+1}{gK}\right\rfloor\right).         \tag{2}
\]

Vale também a condição simétrica, trocando \(H\) e \(F\). Por exemplo, se \(H>1\) é potência prima, todo fator primário de \(F\) é no máximo \((p+B+1)/h\), de modo que \(F>1\) exige

\[
 \omega(F)\ge \frac{\log F}{\log((p+B+1)/h)}.
\]

Para um eventual segundo encontro, as cotas de soma prima já estabelecidas dão \(L=\log B>31.4\), \(h>B/(2L)\), \(J>1.98B\), \(5B<p<1.05B\sqrt L\). Em particular \(p+B+1<1.24B\sqrt L\). [Limites nos cortes verdadeiros](../divisores-nos-centros/DoisDivisoresNaTravessia.md) · [Limites para o primo terminal](../../conjectura-nov29/reflexao-dos-primos/CaudaRefletida.md)

Se \(F\) ou \(F/2\) é potência prima inteira, então \(F\) tem um fator primário \(K\ge F/2\). Para uma potência prima ímpar que vale \(F/2\), use diretamente \(K=F/2\). Se \(F/2\) é uma potência de 2, o fator primário completo é \(K=F\). O argumento também vale com \(K=F\) quando todo \(F\) está num único fator superior, independentemente de seu suporte. Em todos esses casos

\[
 \frac{p+B+1}{gK}\le \frac{2(p+B+1)}{J}<1.26\sqrt L .
\]

Para inteiros \(n\ge1\), \(\operatorname{lcm}(1,\dots,n)\le4^n\). Para \(n=2m\), o mínimo múltiplo comum divide \(\operatorname{lcm}(1,\dots,m)\binom{2m}{m}\), pois cada potência prima em \((m,2m]\) aumenta em uma unidade a valoração vinda do binomial. Para \(n=2m+1\), use \(\operatorname{lcm}(1,\dots,m+1)\binom{2m+1}{m}\) pelo mesmo argumento. Como os dois coeficientes centrais são iguais no caso ímpar, \(\binom{2m+1}{m}\le2^{2m}\), e a indução dá a cota. Consequentemente (2) implica \(H<e^{1.75\sqrt L}\) e

\[
                         g>\frac{B}{2L}\,e^{-1.75\sqrt L}.          \tag{3}
\]

Portanto, quando \(g=1\), o fator \(J\) precisa dividir-se entre os dois fatores superiores se \(U\mid V\). A desigualdade \(B/(2L)>e^{1.75\sqrt L}\) vale para \(L\ge31.4\), porque \(L-\log(2L)-1.75\sqrt L\) é positivo na fronteira e crescente. Também ficam excluídos, com \(g=1\), \(J\) primo, potência prima ou duas vezes uma potência prima. Em particular, nenhum segundo encontro pode ter \(U\) semiprimo e \(U\mid V\). Se \(U\) é semiprimo, os fatores \(h,J>4\), de paridades opostas, teriam de ser um primo ímpar e duas vezes outro, distintos pela razão \(J/h>2\).

### Partilha parcial quando um fator de \(J\) é grande

Se \(g^2\mid V\), o mesmo argumento de valuações dá \(g\mid d,e\). Na ausência dessa premissa, o caso \(g=1\) sempre vale. Com os índices normalizados, ponha \(H_*=\gcd(H,2V/g^2)\). Se \(K\mid F\) e todo \(K\) divide \(D\) ou todo \(K\) divide \(E\), cada potência prima completa de \(H_*\) está em um dos fatores superiores. Aplicar (1) a essa potência e a \(K\) dá

\[
 H_*\mid \operatorname{lcm}\left(1,\ldots,
               \left\lfloor\frac{p+B+1}{gK}\right\rfloor\right).
\]

Para \(K\ge F/L^\alpha\) com \(0\le\alpha<1/2\), a cota do mínimo múltiplo comum acima implica

\[
 \log H_*<0.87 L^{1/2+\alpha},\qquad
 \frac{h}{gH_*}>\frac{B}{2Lg}\exp(-0.87 L^{1/2+\alpha}).
\]

De fato, \((p+B+1)/(gK)\le ((p+B+1)/J)L^\alpha <(1.24/1.98)L^{1/2+\alpha}\). Isso restringe a parte comum de \(h/g\) e \(2V/g^2\) mesmo quando \(U\) não divide \(V\). Em particular, com \(g=1\), se uma potência prima de \(J\) de tamanho pelo menos \(J/L^\alpha\) aparece inteira em \(2V\), a parte de \(h\) ausente de \(2V\) é pelo menos \(B^{1-o(1)}\).

## Uma restrição conjunta com \(Y\)

Independentemente de \(U\mid V\), ponha \(G_0=\gcd(U,Y)\) e \(G_1=\gcd(U,V)\). Temos

\[
 2\gcd(G_0,G_1)\mid p+1,\qquad
 G_0G_1\le U(p+1)/2,\qquad
 \frac{U}{G_0}\frac{U}{G_1}\ge\frac{2U}{p+1}.                    \tag{4}
\]

De fato, \(\gcd(G_0,G_1)\mid Y+V=T(p)\) e \(p\nmid 2U\), pois \(h,J<p\) na faixa aberta e \(2U=hJ\). Logo \(2\gcd(G_0,G_1)\) divide \(p+1\). Como \(\operatorname{lcm}(G_0,G_1)\mid U\), obtemos a outra desigualdade. A partir das cotas acima, \(2U/(p+1)>B/(1.24L^{3/2})\). Assim \(U\) não pode dividir \(Y\) e \(V\) simultaneamente, e na mesma altura estão excluídos dois divisores compartilhados cujos cofatores tenham produto menor que essa cota. As divisibilidades de (4) também valem diretamente no encontro \(28\), em que \(G_0=G_1=1\).

Mais precisamente, toda a potência de uma base prima \(\ell\mid B\) em \(2G_1\) pertence a \(p+B+1\). Toda a potência de uma base \(\ell\mid B+1\) pertence a \(p-B\). Temos \(2G_1\mid 2(V-U)=(p-B)(p+B+1)\). Se \(\ell\mid B\), não pode dividir \(p-B\), pois \(\ell<p\) e \(p\) é primo. Se \(\ell\mid B+1\), o mesmo argumento exclui \(p+B+1\). Isso inclui a potência de 2, com a unidade adicional de \(2G_1\).

A restrição (4) é incondicional no suporte de \(U\). A partilha parcial exige que um divisor de \(J/g\) passe inteiro para um único fator superior. Os casos em que os divisores compartilhados são pequenos ou estão dispersos pelas posições permitidas continuam em aberto.
