# O que as descidas por inversão e complemento preservam

Escreva \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\ {\rm primo}}q\) e \(C(B)=T(B)-P(B)\). Em cada sequência de prefixos inclua a massa vazia 0. Denote por \(L_A(y)\) e \(U_A(y)\) a maior massa \(\le y\) e a menor massa \(\ge y\), respectivamente, na sequência \(A\in\{T,C,P\}\).

## A composição dos pisos visita um posto primo por vez

Seja \(y=P(p_i)\) e \(b\) o menor corte com \(C(b)\ge y\). Na faixa \(\log b>31.4\), temos
\[
 p_i>5b,\qquad y\le C(b)<T(b).
\]
De fato \(C(b)-b<y\le C(b)\). Pela cota de Axler \(2P(x)/x^2<1.02/\log x\) nessa faixa, \(2y/b^2>1-1/b-1.02/\log b>0.96\), enquanto \(2P(5b)/b^2<25(1.02)/\log b<0.82\). A fronteira existente põe todo possível segundo encontro nessa faixa. [Axler, Teorema 1.1](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf) · [Fronteira](../cruzamentos-triangulares-primos/Range2684.md)

Cada aplicação de \(L_T\) ou \(L_C\) a uma massa \(z\le y\) perde menos de \(b\). Para \(T\), o primeiro índice triangular que atinge \(z\) é no máximo \(b\). Para \(C\), o primeiro corte que atinge \(z\) também é no máximo \(b\). O salto entre as massas adjacentes é dado pela parcela que encerra o prefixo. Assim, para uma palavra de \(k\) aplicações de \(L_T,L_C\) que contenha ambas, com \(kb\le p_i\), a perda acumulada \(d\) é menor que \(p_i\). É zero exatamente quando \(y\) pertence às duas sequências. A última projeção prima dá
\[
 L_P(y-d)=
 \begin{cases}
 P(p_i),&d=0,\\
 P(p_{i-1}),&0<d<p_i .
 \end{cases}                                                   \tag{1}
\]
Essa é a dinâmica exata das duas ordens \(L_P L_T L_C\) e \(L_P L_C L_T\). Assintoticamente \(p_i/b\sim\sqrt{\log b}\), de modo que também abrange palavras com número de projeções inferiores crescendo nessa escala. O argumento usa somente os saltos genuínos. [Expansão da soma prima, Axler, equação (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

A versão com tetos para duas aplicações, uma de \(U_T\) e outra de \(U_C\), também visita um posto por vez. A primeira aplicação cresce menos de \(b\). Se \(U_C\) vier por último, sua entrada é menor que \(y+b\le C(b)+b\), abaixo do próximo prefixo não primo, cujo corte é no máximo \(b+2\). Se \(U_T\) vier por último, sua entrada é \(C(b)<T(b)\). Então a perda do sentido descendente, ou o ganho no sentido ascendente, nunca alcança o salto primo correspondente. A composição com \(U_P\) devolve \(P(p_i)\) se a massa inicial é uma tripla, e \(P(p_{i+1})\) caso contrário.

Para qualquer altura, a iteração de uma composição que contenha os três pisos estabiliza no maior ponto comum abaixo da massa inicial, inclusive quando se muda a ordem em cada ciclo. As massas são inteiras e decrescem enquanto o estado muda. Quando um ciclo inteiro não altera a massa, cada piso a fixou. Cada ponto comum \(z\) abaixo da massa inicial permanece uma cota inferior de todas as iterações por monotonicidade. Portanto, iniciando abaixo de uma hipotética menor segunda solução \(Y\), com massa inicial \(\ge28\), o limite seria exatamente 28. Na faixa de (1), a iteração examina todos os postos primos antecedentes, um por um. A minimalidade de \(Y\) é compatível com essa dinâmica inteira.

### Um passo primo é impossível mesmo antes do teste inferior

Se \(P(p_i)=T(t)\), um anterior triangular imediato exigiria
\[
 p_i=T(t)-T(t-k)=k(2t-k+1)/2,\qquad 1\le k\le t .
\]
Como \(t<p_i\), a primalidade de \(p_i\) deixa \(k=1,2\), dando \(p_i=t\) ou \(p_i=2t-1\). Ambas as possibilidades estão excluídas em todo eventual segundo encontro, pois \(p_i>5b>5t\). Para o sucessor \(q=p_{i+1}\), um triangular imediato exigiria \(2q=k(2t+k+1)\). O segundo fator excede \(k\), então \(k<q\) e \(k=1,2\) novamente. Isso daria \(q=t+1\) ou \(2t+3\), incompatíveis com \(q>p_i>5b\). Assim o primeiro posto de qualquer descida pela parcela extrema já falha no índice triangular.

## Complementação pelo corte inferior

Ponha \(b_-(y)\) igual ao último não primo com \(C(b_-(y))\le y\), e \(b_+(y)\) igual ao primeiro não primo com \(C(b_+(y))\ge y\), nas massas pertinentes. Defina \(\Phi_\pm(y)=P(b_\pm(y))\). Em um triplo os dois mapas dão o mesmo valor \(U=P(B)\), que já é um prefixo primo. A reflexão no total fixo \(T(B)\) troca \(Y\) e \(U\) e tem período dois. Recalcular o corte produz uma dinâmica diferente, que se determina sem estimativas analíticas.

Se \(b=2m\) é não primo, a soma dos pares até \(b\) menos a soma dos ímpares é \(m\). Para \(b=2m+1\), é \(-m-1\). Chamando \(O_b\) à soma dos ímpares não primos até \(b\), incluindo 1, temos exatamente
\[
 C(b)-P(b)=
 \begin{cases}
 m+2O_b-4,& b=2m,\\
 -m-1+2O_b-4,& b=2m+1 .
 \end{cases}
\]
O termo \(-4\) corrige a pertença de 2. Se \(b\ge6\) é par, \(O_b\ge1\), logo \(C(b)>P(b)\). Se \(b\ge9\) é ímpar e não primo, \(O_b\ge b+1\) dá o mesmo sinal. Para \(5<y<11\), o corte de piso é 4 e \(\Phi_-(y)=5\). Assim \(\Phi_-(y)<y\) para todo inteiro \(y>5\), e \(\Phi_-(y)\ge5\) para todo \(y\ge5\). Toda órbita inteira iniciada em \(y\ge5\) termina em 5, que não é triangular.

Para o teto, \(C(b)-b>P(b)\) se \(b\) é não primo e \(b\ge9\). No caso par \(b\ge10\), existe um múltiplo ímpar de 3, composto, em \([b-5,b]\), logo \(O_b\ge b-4\) e \(C(b)-P(b)\ge5m-12>2m\). No caso ímpar, \(C(b)-P(b)\ge3m-1>2m+1\). Portanto \(y>C(b_+(y))-b_+(y)>P(b_+(y))\) quando \(b_+(y)\ge9\). Para \(y>17\) e corte de teto 8, o mapa dá 17. Como \(\Phi_+(17)=17\) e todos os seus valores para \(y\ge17\) são \(\ge17\), toda órbita inteira iniciada nessa faixa termina em 17, também não triangular. No triplo genuíno 28, os pisos dão a órbita \(28\mapsto17\mapsto10\mapsto5\), e os tetos dão \(28\mapsto17\mapsto17\).

## Subtrair o prefixo primo inferior

Ponha \(h=B-t\) e \(W=Y-U\). Depois de um encontro hipotético, \(W\) é uma soma genuína de primos no intervalo \((B,p]\). Há uma obstrução puramente aritmética à sua triangularidade:
\[
 W=2T(t)-T(B)=T(t-h)-h^2 .
\]
Se \(W=T(v)\), escreva \(r=t-h-v\). Então
\[
                r(2(t-h)+1-r)=2h^2,\qquad 2<r<h.               \tag{2}
\]
A faixa de \(r\) vale em todo possível segundo encontro. Temos \(t>0.9B\) pela cota \(2C(B)/B^2>0.96\), e \(h>B/(2\log B)\) pois \(2U=h(B+t+1)\) e \(U>B^2/(2\log B)\). Assim \(h^2>2B>T(t-h)-T(t-h-2)\), enquanto \(T(t-h)-T(t-2h)>h^2\) por \(2t+1>5h\). Em particular \(W>0\) e a mesma faixa vale para o índice inverso real, sem supor triangularidade. [Axler, Teoremas 1.1–1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Se \(h\) é primo, nenhum divisor de \(2h^2\) pertence a \((2,h)\). Mais geralmente, o gcd dos dois fatores de (2) é ímpar, divide \(h\) porque seu quadrado divide \(2h^2\), e divide \(2t+1\). Se \(\gcd(h,2t+1)=1\), os fatores são coprimos. Um é quadrado e o outro é duas vezes um quadrado, com \(h=ab\) para dois fatores coprimos \(a,b>1\). Portanto, para \(\gcd(h,2t+1)=1\) e \(h\) potência de primo, \(W\) também fica excluído. O argumento usa a igualdade triangular inferior e não pressupõe fatoração do prefixo superior.

Para conferir as potências pequenas sem a margem de altura de (2), escreva \(s=t-h\). Se \(W\) é triangular não negativo, então \(t>h\), pois \(T(B)\ge T(2t)>2T(t)\) quando \(B\ge2t\). Assim \(1\le r\le s\) e o primeiro fator de \(r(2s+1-r)=2h^2\) é o menor. Para \(h=2^k\) com \(k\ge1\), o fator ímpar só pode ser 1, de modo que \(r=1\) e \(s=h^2\). Logo a triangularidade nessa identidade aritmética ocorre exatamente em \(t=h^2+h\). Para uma potência de primo ímpar com \(\gcd(h,2t+1)=1\), a distribuição da potência ímpar inteira num dos fatores dá \(r=1\), \(s=h^2\), ou \(r=2\), \(s=(h^2+1)/2\). Isso explica a importância de excluir \(r=1,2\) para todo possível segundo encontro.

Em 28, \(h=2\) e \(t=7\), fora da condição \(t=h^2+h=6\). Diretamente, \(U=17\) e \(W=T(5)-4=11\) estão estritamente entre triangulares consecutivos. As exclusões deste ramo dizem respeito à massa proposta para a descida \(W\). A possível tripla de partida permanece em aberto.

## A desigualdade que ainda falta

Para \(j\) anterior ao posto do suposto segundo encontro e posterior ao posto de 28, seja \(y_j=P(p_j)\). Ponha \(z_j=L_T(y_j)\) e \(w_j=L_C(z_j)\). A perda é a soma de duas diferenças genuínas, ambas inteiras não negativas:
\[
                  y_j-w_j=(y_j-z_j)+(z_j-w_j).
\]
Uma prova de descida por esses pisos precisaria forçar, em pelo menos um desses postos,
\[
                 (y_j-z_j)+(z_j-w_j)<1.                       \tag{3}
\]
A margem demonstrada vale separadamente a cada posto e só coloca a soma abaixo do salto primo \(p_j\). Por (1), toda diferença inteira entre 1 e \(p_j-1\) tem a mesma imagem na projeção seguinte. A complementação só garante que \(U\) é prefixo primo. Em \(W\) ela nem garante triangularidade, como (2) mostra. Um argumento de descida teria de acoplar as duas perdas à igualdade na altura inicial com precisão inteira, ou fornecer uma transformação que preserve as três pertenças de outra forma.

Na altura de um eventual segundo encontro, \(U>B^2/(2\log B)>28\) e \(W>T(t-2h)>28\), e ambos são menores que \(Y=U+W\). Assim uma descida por \(U\) precisaria provar simultaneamente sua pertença às sequências triangular e não prima. A descida por \(W\) precisaria converter a soma de um intervalo primo em prefixo e estabelecer as duas pertenças restantes.
