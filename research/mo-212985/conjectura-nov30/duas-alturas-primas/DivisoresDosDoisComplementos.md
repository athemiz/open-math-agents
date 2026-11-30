# Divisores dos dois complementos perto do corte inferior

Escreva \(T(t)=t(t+1)/2\), \(P(a)=\sum_{q\le a,\ q\text{ primo}}q\) e \(C(a)=T(a)-P(a)\). Num encontro \(Y=T(t)=C(B)=P(p)\), defina
\[
U=P(B),\quad V=C(p),\quad h=B-t,\quad J=B+t+1,\quad d=p-t,\quad e=p+t+1.
\]
Temos \(2U=hJ\), \(2V=de\) e \(e+h=d+J\). Numa eventual segunda solução, as cotas já estabelecidas dão \(L=\log B>31.4\), \(t>0.98B\), \(B/(2L)<h<0.52B/L\), \(5B<p\), \(0.95B\sqrt L<p<1.05B\sqrt L\) e \(p+B+1<1.24B\sqrt L\). [Cotas nos cortes verdadeiros](../divisores-nos-centros/DoisDivisoresNaTravessia.md).

Num segundo encontro, **no máximo um primo \(r\) com \(4p|r-B|\le B^2\) pode dividir \(C(p)\)**, e sua valoração é 1. Essa janela tem largura da ordem de \(B/\sqrt L\) e contém todos os primos de \((t+1,B]\). O mesmo intervalo contém no máximo um divisor primo de \(P(B)\), que, se existir, é \(J/2\). Quando esse divisor de \(P(B)\) existe, vale ainda
\[
                   \frac{P(B)}{\gcd(P(B),C(p))}>\frac{B}{3.2 L^2}.
\]
O teste de dois primos de \(C(p)\) usa apenas \(B,p\) e o próprio complemento superior.

## A paridade dos cofatores no complemento superior

Ponha \(c=t+1/2\), \(A=p+1/2\), \(R=A/c>1\) e \(\sigma=1/(2R+1)\). Considere a janela \([c(1-\sigma),c(1+\sigma)]\). Se dois inteiros ímpares positivos \(r,s\) dessa janela dividem respectivamente \(d=A-c\) e \(e=A+c\), seus cofatores \(a=d/r\) e \(b=e/s\) têm paridades opostas, pois \(e-d=2t+1\). No entanto, as quatro bordas da janela dão
\[
 \frac{2(1-R\sigma)}{1-\sigma^2}\le b-a\le
 \frac{2(1+R\sigma)}{1-\sigma^2}.
\]
Como \(\sigma<1/3\), temos \(2R\sigma+3\sigma^2=1-\sigma+3\sigma^2<1\). Por isso \(1<b-a<3\), impossível para um inteiro ímpar. A parte inteira da prova também está formalizada. [Lean](ComplementFactors.lean).

A janela tem raio \(c^2/(2A+c)>0.4B/\sqrt L\), usando \(c>0.98B\), \(c<B\) e \(p<1.05B\sqrt L\). Para \(4p|r-B|\le B^2\), a distância até \(c\) é no máximo \(B^2/(4p)+h<0.36B/\sqrt L\). Para \(t+1<r\le B\), temos \(|r-B|<h<B^2/(4p)\), pois \(0.52/L < 1/(4.2\sqrt L)\). Logo a janela definida por \(B,p\) e a faixa terminal estão contidas nas janelas afirmadas.

Cada inteiro da janela maior é pelo menos \(2c/3\). O produto de quaisquer dois deles, inclusive uma repetição, supera \(0.42B^2>p+B+1\). Portanto nenhum de \(d,e\) admite dois primos da janela ou a potência quadrada de um deles. Um primo nela que divide \(C(p)\) é ímpar e divide \(d\) ou \(e\), mas não ambos pela paridade dos cofatores demonstrada acima, mesmo se \(r=s\).

Na janela definida por \(B,p\), temos \(0.95B\le r\le1.05B\), pois \(p>5B\). Assim \(r>h\) e \(1<J/r<3\). Se \(r\mid U\), a única possibilidade é \(J=2r\), que dá \(U=hr\) e \(r^2\nmid U\). [Faixa mais estreita para o prefixo inferior](../../LastPrimeOfATriangularNonprimeSum.md).

### Várias dilatações ímpares no mesmo teste

Escolha um inteiro \(M\ge1\) com \(M^2\le(2/5)\sqrt L\). **A união das janelas abaixo contém, no total, no máximo um divisor primo de \(C(p)\)**, com valoração 1.
\[
 \bigcup_{\substack{1\le k\le M\\ k\ \mathrm{ímpar}}}
           \{r\text{ primo}:8pM^2|kr-B|\le B^2\} .
\]
Para escolher \(M\) por aritmética inteira, basta \(21BM^2\le8p\), pois \(p<1.05B\sqrt L\).

Ponha \(N=M^2\) e \(\tau=(2NR+2N+1)^{-1}\). Para todos os primos da união, com o multiplicador \(k\) correspondente,
\[
 \frac{|kr-c|}{c}<\frac{1/(8\cdot0.95\cdot0.98)+(0.52/0.98)N/\sqrt L}{N\sqrt L}
             <\frac{0.35}{N\sqrt L}<\tau .
\]
A última desigualdade usa \(R<1.08\sqrt L\) e \(2.16+3/\sqrt L<1/0.37\). Se \(d=ar\) e \(e=bs\) para primos da união, associados a multiplicadores ímpares \(k,\ell\), então \(k b-\ell a\) é ímpar. As desigualdades \(c(1-\tau)<kr,\ell s<c(1+\tau)\) dão
\[
 \big|kb-\ell a-2k\ell\big|\le \frac{2k\ell(R\tau+\tau^2)}{1-\tau^2}<1 .
\]
De fato, \(k\ell\le N\) e \(2NR\tau+(2N+1)\tau^2<2NR\tau+(2N+1)\tau=1\). Isso exigiria que o inteiro ímpar fosse o inteiro par \(2k\ell\). Finalmente, cada primo da união é maior que \(2c/(3M)>2\). O produto de dois desses primos é maior que \(0.42B^2/N\ge1.05B^2/\sqrt L>p+B+1\), ainda que se repita o primo. Assim também não cabem dois no mesmo fator superior. [Paridade das dilatações em Lean](ComplementFactors.lean).

## O produto pequeno que governa a partilha

Escolha \(H\mid h\) e \(K\mid J\) coprimos e ponha \(k=J/K\). Se \(d=Kj\), então \(e+h=K(j+k)\), donde \(de\equiv K^2j(j+k)\pmod H\). Se \(e=Kj\), então \(d=K(j-k)+h\), donde \(de\equiv K^2j(j-k)\pmod H\). Em ambos os casos a coprimalidade permite cancelar \(K^2\) no máximo divisor comum. Obtemos as identidades exatas
\[
\begin{aligned}
 d=Kj &\implies \gcd(H,2V)=\gcd(H,j(j+k)),\\
 e=Kj &\implies \gcd(H,2V)=\gcd(H,j(j-k)).
\end{aligned}
\]
O segundo produto é positivo na faixa aberta, pois \(e>J\). Cada fator do produto escolhido é no máximo \((p+B+1)/K\). Em particular, se \(K\ge J/L^\alpha\), para qualquer \(\alpha\ge0\),
\[
                  \gcd(H,2V)<0.393 L^{1+2\alpha}.
\]
O produto dos dois cofatores limita toda a parte compartilhada de uma vez, inclusive quando ela se divide entre \(d\) e \(e\). A cota anterior tratava cada potência prima separadamente. [Cota por mínimo múltiplo comum](../partilha-dos-complementos/ValuacoesNosDoisComplementos.md) · [Identidades em Lean](ComplementFactors.lean).

Para o divisor de \(U\) na janela, escreva \(J=2r\). Se \(r\mid V\), use \(H=h\), \(K=r\). Como \(h\) é ímpar e menor que \(r\), a coprimalidade vale e \(\gcd(h,V)<(2\cdot1.24/1.98)^2 L<1.57L\). Então \(U/\gcd(U,V)=h/\gcd(h,V)>B/(3.2L^2)\). Se \(r\nmid V\), o quociente é pelo menos \(r>0.95B\).

### Escala comum e partilha integral

Ponha \(g=\gcd(h,J)\), que é ímpar, e suponha \(g^2\mid V\). Então \(g\mid d,e\): para cada \(q^a\mid g\), temos \(q^a\mid e-d\) e \(q^{2a}\mid de\). Se um dos dois fatores tivesse valoração menor que \(a\), a outra seria igual. Escreva \(H=h/g,\ F=J/g,\ D=d/g,\ E=e/g\). Temos \(E+H=D+F\) e \(\gcd(H,F)=1\). Se \(K\mid F\) com \(K\ge F/L^\alpha\) divide inteiramente \(D\) ou \(E\), as identidades aplicadas nessa escala dão a mesma cota
\[
                     \gcd(H,2V/g^2)<0.393 L^{1+2\alpha}.
\]
Quando \(U\mid V\), a premissa \(g^2\mid V\) é automática e \(H\mid 2V/g^2\). Portanto \(g>B/(0.786L^{2+2\alpha})\), usando \(h>B/(2L)\). Para \(K=F\), temos ainda \(H\mid j(j+1)\) se \(D=jF\), ou \(H\mid j(j-1)\) se \(E=jF\). Os dois fatores do produto são coprimos. Na primeira escolha a razão exata dos centros vale \((2p+1)/(2t+1)=2j+1+2jH/(F-H)\), e na segunda vale \(2j-1+2jH/(F-H)\). Com \(U\mid V\) e \(K=F\), tanto \(H\) como o denominador reduzido da razão superior ficam limitados por potências de \(L\), pois \(g\) divide ambos os centros. [Relação anterior entre as duas razões](../../centro-comum-nov29/CentroComum.md).

Essas restrições eliminam configurações individuais de fatores. Continua em aberto o caso em que nenhum divisor grande de \(J/g\) fica inteiro em um fator superior e \(C(p)\) já tem no máximo um primo na janela.
