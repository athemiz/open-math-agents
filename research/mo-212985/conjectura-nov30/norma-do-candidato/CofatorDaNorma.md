# Quando o prefixo anterior fornece um divisor do candidato

Escreva \(T(n)=n(n+1)/2\), \(P(n)=\sum_{p\le n,\ p\ {\rm primo}}p\) e \(C(n)=T(n)-P(n)\). Fixe \(Y=T(t)=C(B)>28\), \(U=P(B)\) e um candidato inteiro \(m\) com \(Y=P(m-1)+m\). A conjectura exige que esse \(m\), quando existe, seja composto. A condição adicional estudada aqui é que

\[
 H=(8W+1)(8(W+U)+1),\qquad W=P(m-1),
\]

seja quadrado. O argumento parte da fatoração já conhecida quando as classes são iguais. Aqui a faixa explícita da razão classifica as potências primas do cofator após a remoção de \(Dg^2\). O único valor possível é 31, e esse valor ainda exige que \(31U+16\) seja quadrado. [Fatoração anterior e cota assintótica](../../EqualClassesBeforeTheJump.md) · [Redução ao candidato](../../conjectura-nov29/candidato-terminal/CandidatoTerminal.md) · [Conjectura de origem](https://mathoverflow.net/questions/212985)

A análise posterior do determinante exclui o valor 31 em ambos os vizinhos. Assim o cofator de todo vizinho cujo produto é quadrado possui pelo menos dois divisores primos distintos. [Demonstração da exclusão integral](../exclusao-31/ExclusaoIntegral.md)

## O produto cruzado

Ponha \(x=2t+1,\ y=2B+1,\ g=\gcd(x,y)\) e \(D=\gcd(8W+1,U)\). Os dois fatores de \(H\) têm máximo divisor comum \(D\), pois são ímpares e diferem por \(8U\). Sendo quadrado o produto, existem ímpares positivos coprimos \(u<v\) tais que

\[
 8W+1=Du^2,\quad 8(W+U)+1=Dv^2,\quad
 V=U/D,\quad v^2-u^2=8V .
\]

Em particular \(D\equiv1\bmod 8\), mesmo quando \(D\) contém fatores quadrados. Temos \(x^2-Du^2=y^2-Dv^2=8m\). Com \(h=B-t,\ J=B+t+1\), os fatores \(h,J\) têm paridades opostas e \(hJ=2U\). Assim \(g=\gcd(J-h,J+h)=\gcd(h,J)\) é ímpar e \(g^2\mid U\). Se um primo divide simultaneamente \(g,D\), ele divide \(8m\) e é menor que \(m\) na faixa considerada. Isso já dá um divisor próprio. Suponha daqui em diante que \(m\) é primo. Então \(\gcd(D,g)=1\) e

\[
 V_0=\frac{U}{Dg^2}
\]

é inteiro. A subtração das equações quadráticas dá

\[
 (xv-yu)(xv+yu)=8m(v^2-u^2)=64mV .
\]

Na faixa ainda aberta, \(L=\log B>31.4\), \(t>.98B\), \(5B<m<1.05B\sqrt L\), \(U<.53B^2/L\). Logo \(x^2-8m>(1.95B)^2\) e \(u>1.95B/\sqrt D\). Racionalizando a diferença,

\[
 0<xv-yu=\frac{64mU}{D(xv+yu)}
 <\frac{5m}{L\sqrt D}<m.
\]

Portanto \(m\mid xv+yu\). Se o teste no fator maior falhar para um candidato que satisfaz as mesmas cotas, \(\gcd(m,xv-yu)\) fornece diretamente um divisor entre 1 e \(m\), estritamente. A estimativa de tamanho usada nessa extração pode também ser verificada diretamente nos inteiros \(x,y,u,v,m\). [Cotas para os índices e as somas](../../conjectura-nov29/classes-nos-vizinhos/README.md) · [Identidade e extração formal em Lean](CofatorDaNorma.lean)

Sejam \(a=(xv-yu)/2,\ k=(xv+yu)/(2m)\). São inteiros positivos e \(ak=16V\). Têm paridades opostas, pois \(a+mk=xv\) é ímpar. Seu máximo divisor comum é \(g\). De fato, \(\gcd(x,u)=\gcd(y,v)=1\), pois o quadrado de um primo ímpar comum dividiria \(8m\). Como \(\gcd(u,v)=1\), cada primo que divide \(xv\) e \(yu\) precisa dividir \(x,y\), e suas valuações no máximo divisor comum são as mesmas que em \(g\). Por soma e diferença, a parte ímpar de \(\gcd(a,mk)\) é, portanto, \(g\). Finalmente \(a<m\) exclui \(m\mid a\). Obtemos fatores coprimos de paridades opostas

\[
 A=a/g,\qquad K=k/g,\qquad AK=16V_0 .
\]

## A razão dos fatores

Seja \(R=K/A\). Ponha \(Z(n)=T(n)/P(n)\) e \(w=\log m\). A racionalização acima dá, exatamente,

\[
 R=\frac{(x\sqrt{y^2-8m}+y\sqrt{x^2-8m})^2}{64m^2U},\qquad
 (1-8m/x^2)R_* \le R<R_* ,
\]
\[
 R_*=\frac{x^2y^2}{16m^2U}
 =2\,\frac{Z(B)}{Z(m)}(1+1/m)(1+1/(8Y))(1+1/(4B(B+1))).
\]

A última igualdade usa \(P(m)=Y\), precisamente no candidato primo. O produto das três correções está entre \(1\) e \(1+3/B\). Neste intervalo \(w>L+\log5\), \(w<L+\frac12\log L+.05\) e \(\log n-.52<Z(n)<\log n-.50\) para \(n=B,m\). Além disso \(8m/x^2<3\sqrt L/B\) e \(3L^{3/2}e^{-L}<.01\) por monotonicidade para \(L>31\). Portanto

\[
 \frac{29}{16}<\frac{2(L-.53)}{L+\frac12\log L}<R<2,\qquad
 0<2-R<\frac{\log L+1.1}{L}.
\]

Para o extremo inferior, a função no meio é crescente para \(L\ge31\), como se vê pela derivada, e em 31 já excede \(29/16\). Em \(L=128\) excede também \(31/16\). Para o extremo superior basta \((L-.50)(1+3/B)<w-.52\). [Derivação das estimativas explícitas de soma prima](../../PrimitiveCofactor.md) · [Axler, teoremas 1.1 e 1.2](https://www.numdam.org/articles/10.5802/jtnb.1081/)

Como \(2A-K\) é um inteiro positivo, segue \(A>L/(\log L+1.1)\), e \(K>(29/16)A\). A potência de 2 que vem do fator 16 de \(AK\) está toda no fator par. Dividindo esse fator por 16, restam dois divisores coprimos cujo produto é \(V_0\). Para qualquer primo \(q\), ao menos um desses divisores é coprimo a \(q\). Em particular

\[
 \frac{V_0}{q^{v_q(V_0)}}>\frac{L}{16(\log L+1.1)},\qquad
 V_0>\frac{29}{256}\left(\frac{L}{\log L+1.1}\right)^2 .
\]

Se \(V_0=q^j\) com \(q\) primo e \(j\ge0\), a coprimalidade de \(A,K\) obriga um deles a dividir 16. Ambos excedem 1 pela faixa da razão e \(16\mid AK\). O fator que divide 16 é então par e carrega o 16 inteiro, portanto vale 16. Se \(K=16\), precisaríamos de \(8<A<256/29<9\). Se \(A=16\), o ímpar \(K\) satisfaz \(29<K<32\), logo \(K=31\). Assim \(V_0=31\), \(L<128\). O caso \(V_0=1\) está incluído pela escolha \(j=0\). [Classificação formal a partir da fatoração e da faixa da razão](CofatorDaNorma.lean)

## A condição quadrática adicional no valor 31

Temos \(m\mid xy+Duv\). De fato, \(u(xy+Duv)\equiv x(yu+xv)\equiv0\bmod m\) e \(m\nmid u\), pois \(x<m\) e \(x^2\equiv Du^2\bmod m\). O numerador é par. Para \(c=(xy+Duv)/(2m)\), a identidade

\[
 (xy+Duv)^2-D(xv+yu)^2=(x^2-Du^2)(y^2-Dv^2)=64m^2
\]

dá \(c^2=16+Dg^2K^2=16+16UR\). Na exceção \(R=31/16\), isso exige \(c^2=31U+16\).

Mesmo a exceção é impossível com \(g=1\). Nesse caso \(V=31\) e os inteiros positivos \((v-u)/2,(v+u)/2\) têm produto 62. Assim \(u\le61\). Por outro lado,

\[
 \frac{u^2}{V}=\frac{8W+1}{U}
 =8\left(Z(B)-1-\frac{m-1/8}{U}\right)>8(L-1.54).
\]

A desigualdade usa \(U>B^2/(2L)\), \(m<1.05B\sqrt L\) e \((m-1/8)/U<.01\). Para \(L>31.4\), essa cota é maior que \(61^2/31\).

O argumento restringe um encontro isolado sob a condição quadrática no prefixo anterior. A própria solução \(28\) tem \(W=U=17\) e \(H=137\cdot273\), que fica entre \(193^2\) e \(194^2\). Uma demonstração para todos os \(Y>28\) ainda precisa tratar, em particular, candidatos para os quais esse produto tem parte livre de quadrados maior que 1.
