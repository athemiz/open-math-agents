# Uma obstrução simultânea de norma no prefixo sucessor

Considere um encontro genuíno \(Y=P(p)=T(t)\). Seja \(B\) o menor inteiro com \(C(B)\ge Y\), \(U=P(B)\), e \(q\) o sucessor primo de \(p\). Ponha
\[
 A^+=8P(q)+1,\qquad D^+=A^++8U .
\]
A equação \((2t+1)^2-A^+=-8q\) vale automaticamente. Um triplo exigiria \((2B+1)^2-D^+=-8q\). Consequentemente, se os discriminantes forem não quadrados, um triplo exige inteiros algébricos de norma \(-2q\) nos dois campos quadráticos reais. Este teste usa o prefixo sucessor. O teste análogo no prefixo antecessor tem norma \(+2p\). [Campos do prefixo antecessor](ClassesBiquadraticas.md)

**No cruzamento genuíno \(P(8539)=T(2904)\), a primeira equação tem solução inteira e as duas têm soluções primitivas em todos os locais. No segundo campo, porém, nenhum inteiro algébrico tem norma \(-2q\).** O testemunho é uma obstrução simultânea para o percurso que parte de \(P(p)=T(t)\).

## Dados e testes locais

Neste cruzamento,
\[
\begin{gathered}
 t=2904,\quad p=8539,\quad q=8543,\quad Y=4218060,\quad P(q)=4226603,\\
 B=3115,\quad U=633492,\quad C(B-1)=4216563,\quad C(B)=4219678,\\
 A^+=33812825,\qquad D^+=38880761 .
\end{gathered}
\]
Esses dados constam dos catálogos da travessia superior e também são reproduzidos por uma peneira pequena. A solução no primeiro campo é \((5809+\sqrt{33812825})/2\), de norma \(-17086\). No segundo, \(D^+\) é primo e \(D^+\equiv1\bmod8\). O teste de Euler dá
\[
 \left(\frac{D^+}{8543}\right)=
 \left(\frac{-17086}{38880761}\right)=+1 .
\]
O anel quadrático local se decompõe em 2 e \(q\); as duas imagens \(1,-2q\) dão uma solução primitiva nesses lugares. No ramificado \(D^+\), a raiz local de \(-2q\) dá uma solução com coeficiente nulo para o radical. Nos demais primos ímpares, a forma é não degenerada e representa toda unidade no corpo residual, com levantamento por uma derivada parcial não nula. No lugar real podemos tomar as imagens \(1,-2q\). No primeiro campo, a solução inteira já fornece as soluções locais primitivas: a divisibilidade por um primo racional na ordem maximal faria seu quadrado dividir a norma. O discriminante do segundo campo tem apenas um fator primo, de modo que seus caracteres estreitos de gênero são triviais. [Catálogo de cortes canônicos](../../upper-level-audit/results.json) · [Catálogo de sucessores](../../upper-level-audit/bilateral_results.json) · [Gêneros estreitos, §3](https://arxiv.org/pdf/1806.06250)

## Quatro ideais e suas frações contínuas

Escreva \(D=D^+\), \(n=2q=17086\), \(\omega=(1+\sqrt D)/2\) e \(\mathcal O=\mathbb Z[\omega]\). Um elemento de norma \(\pm n\) gera um ideal de norma \(n\). Como 2 e \(q\) se decompõem, existem quatro candidatos, cada qual produto de um primo acima de 2 e outro acima de \(q\). Eles são
\[
 I_b=\left(n,\frac{b+\sqrt D}{2}\right),\qquad
 b\in\{9573,26659,7513,24599\}.
\]
De fato \(b\) percorre as quatro soluções de \(b^2\equiv D\bmod8q\) entre 0 e \(4q-1\). A verificação usa \(b\equiv1,3\bmod4\) e as raízes \(1030,7513\bmod q\). A mudança de \(b\) por \(4q\) preserva a congruência. O mapa \(\omega\mapsto(1-b)/2\bmod n\) é sobrejetivo e tem núcleo \(I_b\), o que comprova a norma.

Se \(I_b=(\gamma)\), dividir a sua base \(\big(n,(b+\sqrt D)/2\big)\) por \(\gamma\) fornece uma base inteira de \(\mathcal O\). Então a razão \((b+\sqrt D)/(4q)\) se obtém de \(\omega\) por uma transformação fracionária inteira de determinante \(\pm1\). Tais transformações preservam a cauda da fração contínua regular. Para ver a implicação usada aqui, basta compor as três operações \(v\mapsto v+1,\ v\mapsto1/v,\ v\mapsto-v\), que geram as transformações unimodulares pelo algoritmo de Euclides. As duas primeiras preservam a cauda diretamente, usando também a terceira para a inversão de um número negativo. Para a terceira, após subtrair a parte inteira, a troca é de uma parte fracionária \(u\) para \(1-u\). Se \(u=[0;a_1,a_2,\ldots]\) e \(a_1>1\), obtém-se \([0;1,a_1-1,a_2,\ldots]\); se \(a_1=1\), obtém-se \([0;a_2+1,a_3,\ldots]\).

Para calcular a cauda em inteiros, represente cada quociente completo por \((h+\sqrt D)/d\), com \(d\) inteiro possivelmente negativo. Se \(s=\lfloor\sqrt D\rfloor\), a parte inteira é \(\lfloor(h+s)/d\rfloor\) para \(d>0\) e \(\lfloor(h+s+1)/d\rfloor\) para \(d<0\). Com essa parte inteira \(a\), o passo seguinte tem
\[
 h'=ad-h,\qquad d'=(D-h'^2)/d .
\]
A divisão é exata pois \(d\mid D-h^2\), propriedade preservada pelo passo. A representação \((h,d)\) é única para \(D\) fixo. A primeira repetição determina o ciclo.

| Ponto inicial | Passos antes do ciclo | Comprimento do ciclo | Menor par \((h,d)\) no ciclo |
|---|---:|---:|---:|
| \((1,2)\), ideal principal | 1 | 1063 | \((171,6128)\) |
| \((9573,34172)\) | 3 | 1315 | \((309,6280)\) |
| \((26659,34172)\) | 3 | 1315 | \((309,6280)\) |
| \((7513,34172)\) | 3 | 1315 | \((309,6176)\) |
| \((24599,34172)\) | 3 | 1315 | \((309,6176)\) |

Cada ciclo candidato é disjunto do principal. Os comprimentos distintos já bastam, e o verificador confere também a disjunção das listas. Portanto nenhum \(I_b\) é principal, e não há inteiro algébrico de norma \(17086\) nem de norma \(-17086\) nesse segundo campo.

## Comparação com a direção antecessora

Para os mesmos dez cortes genuínos \(P(p)=T(t)\), o segundo discriminante do prefixo **antecessor** é \((2t+1)^2-8p+8U\). Nenhum falso corte do catálogo dá outra obstrução simultânea nesse sentido. No corte \(B=6\) o segundo discriminante é o quadrado \(121\). Dos outros oito falsos, quatro falham em \(p\) e quatro já falham em um primo ramificado de valuação exatamente 1 no discriminante. As testemunhas ramificadas são \((B,\ell)=(3115,5),(176637805,151),(706985480161,13),(1673744414056,5)\). O verificador lê somente os cortes arquivados nessa comparação. As duas normas locais no prefixo sucessor que acabamos de verificar usam os mesmos \(Y,B,U\) genuínos, com o outro passo primo.

~~~sh
python -B check_successor_norm.py
~~~
