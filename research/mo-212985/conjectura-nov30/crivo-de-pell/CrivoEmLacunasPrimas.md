# Deslocamentos inteiros de Pell nas lacunas dos primos reais

Escreva \(U=P(B)=\sum_{q\le B,\ q\text{ primo}}q\), \(V=(2B+1)^2\), \(X=V-8U=8C(B)+1\) e
\[
L_j=X+8jU=V+8(j-1)U.
\]
Se \(P(p)=C(B)\), essas são as mesmas massas da diagonal genuína. A condição adicional de que o valor comum é triangular implica que \(X\) é quadrado. Para cada solução inteira de \(j(j-1)=2k^2\), um tal quadrado força \(L_j\) a ser uma norma com sinal de \(\mathbb Q(\sqrt2)\). Em particular, nenhum primo \(q\equiv3,5\pmod8\) pode ter valoração 1 em \(L_j\). Os três primeiros deslocamentos relevantes já dão exclusões pontuais em diagonais arquivadas. [Três deslocamentos fixos](../cinco-termos-reais/CincoTermos.md)

**Há constantes absolutas \(c,C>0\) tais que, em \([x,2x]\), no máximo \(Cx\exp(-c\sqrt{\log\log x})\) cortes inteiros passam todos os testes de valoração 1 descritos abaixo.** Basta usar \(4K\) deslocamentos inteiros com \(K=\lfloor\sqrt{\log\log x}/100\rfloor\) e \(|j|<e^{4K}\), para \(x\) suficientemente grande. O crivo age sobre o valor verdadeiro de \(P(B)\) em cada lacuna de primos. Em particular, a cota vale para os cortes genuínos que passam pelo crivo, sem supor equidistribuição da soma dos primos módulo um inteiro.

## Deslocamentos disponíveis nos dois sinais

Ponha \(a_n+b_n\sqrt2=(1+\sqrt2)^n\) e \(j_n=(1+a_n^2+2b_n^2)/2\), com \(1\le n\le2K\). Usamos \(j_n\) e \(1-j_n\). Como \(a_n^2-2b_n^2=(-1)^n\), temos
\[
 (j_n,1-j_n)=
 \begin{cases}
   (a_n^2,-2b_n^2),& n\text{ par},\\
   (2b_n^2,-a_n^2),& n\text{ ímpar}.
 \end{cases}
\]
Isso dá \(j_n(j_n-1)=2(a_n b_n)^2\) e as normas anunciadas, pois \(L_j=(1-j)X+jV\) e \(X,V\) são quadrados num triplo. Os \(4K\) deslocamentos são distintos. De \(a_n^2+2b_n^2=((1+\sqrt2)^{2n}+(1-\sqrt2)^{2n})/2\) segue \(j_{2K}<e^{4K}\). Logo, para \(q>e^{6K}\), todos os coeficientes \(1-j\) são não nulos e distintos módulo \(q\).

Fixe um primo inerte \(q\equiv3,5\pmod8\) que não divide \(U\). Para \(q\equiv5\pmod8\), \((-1/q)=1\) e \((2/q)=-1\). Cada par de deslocamentos refletidos tem um coeficiente \(1-j\) quadrático e o outro não quadrático. Para \(q\equiv3\pmod8\), \((-1/q)=(2/q)=-1\). Os dois coeficientes são resíduos quando \(n\) é par e não resíduos quando \(n\) é ímpar. Assim, para qualquer símbolo de \(8U\) módulo \(q\), há pelo menos \(K\) escolhas distintas de \(j\) para as quais \(8(1-j)U\) é resíduo não nulo.

Em uma lacuna entre dois primos consecutivos, \(U\) é constante. Para cada \(j\) escolhido, a congruência \((2B+1)^2=8(1-j)U\pmod q\) dá duas raízes simples. As raízes dos diferentes \(j\) são disjuntas. Cada raiz tem exatamente uma elevação que ainda é raiz módulo \(q^2\). Nas \(q-1\) outras elevações, \(v_q(L_j)=1\). Escolhendo exatamente \(K\) deslocamentos, obtemos \(2K(q-1)\) classes proibidas módulo \(q^2\) e densidade
\[
                  \mu_q=\frac{2K(q-1)}{q^2}.
\tag{1}
\]

## Crivo em uma lacuna

Considere um intervalo de \(g\) inteiros consecutivos em que \(U\) é constante. Selecione quaisquer primos \(q\le Y\) com as classes proibidas de (1), e escreva \(s=\sum_q\mu_q\). O teorema chinês dos restos dá a contagem de inteiros em qualquer interseção de classes proibidas, com densidade \(\prod_q\mu_q\) e erro absoluto menor que o produto dos números de classes proibidas. Para um subconjunto de \(r\) primos esse erro é no máximo \((2KY)^r\). Há no máximo \(Y^r\) subconjuntos. Portanto a inclusão–exclusão truncada numa ordem par \(m\) dá uma cota superior com erro \(O((2KY^2)^m)\).

Para a parte principal, compare com eventos independentes de probabilidades \(\mu_q\). O produto \(\prod_q(1-\mu_q)\) é no máximo \(e^{-s}\). Por Bonferroni, o excesso da truncagem par é no máximo \(s^{m+1}/(m+1)!\). Se \(m=2\lceil2e(s+1)\rceil\), esse excesso é no máximo \(e^{-s}\). Assim a contagem de sobreviventes é no máximo
\[
                     2g e^{-s}+O((2KY^2)^m).
\tag{2}
\]
Nenhuma distribuição dos valores \(U\) entra nessa estimativa. Ela será usada para dois intervalos de primos de crivo, com limites \(Y\) diferentes.

## Lacunas de comprimento intermediário e três âncoras genuínas

Ponha \(w=\log\log x\), \(Y_-=e^{6K}\), \(Y_+=e^{12K}\), \(H_0=\exp(e^{3K})\) e \(H_1=\exp(e^{4K})\). As lacunas que intersectam \([x,2x]\) têm pontas entre \(x/2\) e \(4x\), pelo postulado de Bertrand. Seus comprimentos somam \(O(x)\), e há \(O(x/\log x)\) delas. As de comprimento menor que \(\sqrt{\log x}\) contribuem, portanto, \(O(x/\sqrt{\log x})\) posições. Nesta seção, as lacunas restantes têm comprimento \(g\le H_0\).

Use os primos inertes em \((Y_-,Y_+]\), com massa harmônica \(T\). Pelo teorema dos números primos nas classes \(3,5\pmod8\) e somação parcial, \(T=\tfrac12\log2+o(1)\). De fato, nessa faixa a contagem de primos inertes até \(y\) é \((1/2+o(1))y/\log y\), uniformemente a partir do limite inferior. Integrar \(dy/(y\log y)\) e incluir os termos das pontas dá a fórmula. [Teorema dos números primos em progressões, Thorner e Zaman, §1.2](https://arxiv.org/pdf/2108.10878#page=3)

Chame uma lacuna de excepcional se a massa harmônica dos primos de crivo que não dividem seu \(U\) for menor que \(T/4\). Nas demais lacunas, \(s\ge K T/4\ge K/16\) em (2), pois \(\mu_q\ge K/q\). Também \(s\le2KT\le K\), de modo que \(m\le30K\) para \(K\) grande. Neste caso \(\log((2KY_+^2)^m)\le780K^2<w/4\), usando \(\log(2K)\le2K\). Como \(g\ge e^{w/2}\), o erro em (2) é \(O(g^{1/2})\). A soma sobre essas lacunas é \(O(xe^{-K/16})+O(xe^{-w/4})\).

Para controlar as lacunas excepcionais, divida a faixa das pontas esquerdas em blocos de comprimento \(H_1\). Se três lacunas excepcionais começam no mesmo bloco, chame seus valores iniciais de \(U_1,U_2,U_3\) na ordem. A interseção dos conjuntos de primos de crivo que dividem cada \(U_i\) tem massa harmônica pelo menos \(T/4\). De fato, a união das três partes ausentes tem massa menor que \(3T/4\). O produto \(Q\) dos primos da interseção satisfaz
\[
 \log Q\ge Y_-\log Y_-\cdot T/4 >3\log H_1
\]
para \(x\) grande. Por outro lado, sejam \(d_1,d_2\) as quantidades positivas de primos novos entre as duas primeiras e as duas últimas pontas. Todos os primos do segundo bloco superam todos os do primeiro, e todos os primos dos dois blocos estão num intervalo de largura \(H_1\). As duas médias, portanto, dão
\[
       0<d_1(U_3-U_2)-d_2(U_2-U_1)\le d_1d_2H_1\le H_1^3.
\]
Esse inteiro é divisível por \(Q\), uma contradição. Há no máximo duas lacunas excepcionais começando em cada bloco. Como cada lacuna aqui tem comprimento no máximo \(H_0\), contribuem \(O((x/H_1+1)H_0)=O(xe^{-K})\) posições. Essa restrição usa os saltos efetivos de \(P\) entre as âncoras, inclusive quando o suporte primo de \(U\) contém a maioria dos módulos de crivo.

## Lacunas longas

Para \(g>H_0\), selecione os primos inertes no intervalo
\[
  (\log x)^2<q\le Y=\exp\bigl((\log H_0)/w^2\bigr).
\]
A massa harmônica é \((3/2+o(1))K\): o logaritmo duplo da ponta superior é \(3K-2\log w\) e o da inferior é \(\log(2w)\). A somação parcial em módulo 8 dá a estimativa relativa como na seção anterior. A contribuição dos divisores de \(U\) é \(o(1)\). Com efeito, para \(Z=(\log x)^2\), vale
\[
 \sum_{q>Z,\ q\mid U}\frac1q\ le\ \frac{\log U}{Z\log Z}\ =o(1),
\]
porque \(U\le T(2x)\). Todos os primos restantes superam \(Y_-\) e dão as classes de (1). Na expressão (2), temos \(s\asymp K^2\), \(m=O(K^2)\) e \(m\log(2KY^2)=o(\log H_0)\). A última estimativa usa \(K^2=O(w)\) e \(\log H_0=e^{3K}\). Cada lacuna longa contribui \(O(g\exp(-c_0K^2)+g^{1/2})\). Somando seus comprimentos, obtemos \(O(x\exp(-c_1K^2))\) para algum \(c_1>0\).

As três faixas de comprimentos dão a cota enunciada. Ela mede os sobreviventes ao crivo entre todos os cortes inteiros. Para as diagonais exatas isoladamente, a contagem pelo número de primos superiores possíveis já dá \(O(x/\sqrt{\log x})\), porque \(p\asymp x\sqrt{\log x}\) e cada prefixo primo corresponde a no máximo um corte não primo. O método aqui ainda não dá uma redução relativa dentro desse conjunto mais esparso. A prova também não obriga um corte genuíno específico a falhar nos testes de Pell.
