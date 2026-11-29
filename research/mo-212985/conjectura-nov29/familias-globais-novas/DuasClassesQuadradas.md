# Dois núcleos livres de quadrados nos índices de Pell

Sejam $T(v)=v(v+1)/2$, $P(v)$ a soma dos primos até $v$ e $C(v)=T(v)-P(v)$. Fixe dois inteiros positivos livres de quadrados $D_B,D_t$. Entre os encontros inferiores $C(B)=T(t)>0$ com $B\ge4$ não primo e $B\le X$, **$O(1+\log\log\log X)$** têm $T(B)$ de parte livre de quadrados $D_B$ e o valor $T(t)$ de parte livre de quadrados $D_t$, para $X\ge16$. A constante é absoluta e a mesma cota vale para os encontros triplos desse par de classes. Se as duas classes são iguais, não há encontros inferiores com $B\ge4$. Em 28 o par $(D_B,D_t)$ é $(5,7)$. [Problema original](https://mathoverflow.net/questions/212985)

## Os dois expoentes

Para $D=2$, a equação $(2v+1)^2-8Dz^2=1$ é uma diferença de quadrados e não tem solução positiva. Para qualquer outro $D>0$ livre de quadrados, escreva
$\varepsilon_D>1$ para a solução fundamental de norma um, nas coordenadas inteiras da equação de Pell de radicando $8D$. Assim, $T(v)=Dz^2>0$ corresponde a um único expoente inteiro $j\ge1$, com

\[
v=\frac{\varepsilon_D^j+\varepsilon_D^{-j}-2}{4},\qquad
T(v)=\frac{(\varepsilon_D^j-\varepsilon_D^{-j})^2}{32}.
\]

Considere um encontro inferior e ponha $A=\log\varepsilon_{D_B}$, $a=\log\varepsilon_{D_t}$. Denote os expoentes respectivos por $n,m$. Como $0<P(B)<T(B)$, temos $t<B$. Também $C(B)\ge T(\lfloor B/2\rfloor)$, pois $1,4,6,\ldots,2\lfloor B/2\rfloor$ são não primos. Logo $T(B)/T(t)\le5$ para $B\ge4$. Se $D_B=D_t$, teríamos $n>m$ e, pela fórmula de Pell, $T(B)/T(t)>\varepsilon_{D_B}^2>5$. A última desigualdade segue porque a coordenada inteira $2v+1$ da solução fundamental é pelo menos 3. [Parametrização e exemplos de unidades fundamentais](../../pell-values-nov29/PellPrefixValues.md)

Suponha então $D_B\ne D_t$. As duas unidades pertencem a corpos quadráticos distintos, porque as partes livres de quadrados de $8D_B$ e $8D_t$ são distintas. A interseção dos corpos é $\mathbb Q$. Uma unidade racional de norma um é $1$ ou $-1$. Portanto $\xi=A/a$ é irracional, pois a igualdade entre potências positivas das duas unidades daria uma unidade racional maior que 1.

Ponha $w=\log B$. A fórmula de Pell dá $w=nA-\log 4+O(e^{-nA})$. A expansão da soma de primos, seguida da expansão do logaritmo, dá

\[
\frac{P(B)}{T(B)}=\frac1w+\frac1{2w^2}+O(w^{-3}),
\qquad
\log\frac{T(B)}{C(B)}=\frac1w+\frac1{w^2}+O(w^{-3}).
\]

Em particular $C(B)/T(B)\to1$, de modo que $ma\sim nA$. Tomar o logaritmo da razão entre as duas fórmulas de Pell para $T(B)$ e $T(t)$ dá $2(nA-ma)+O(e^{-2nA}+e^{-2ma})$. Substituir $w=nA-\log4+O(e^{-nA})$ resulta em

\[
\delta(n):=n\xi-m=\frac{c}{n}+\frac{d}{n^2}+O_{D_B,D_t}(n^{-3}),
\qquad c=\frac1{2Aa},\qquad d=\frac{1+\log4}{2A^2a}>0. \tag{1}
\]

A expansão só é afirmada nos expoentes que correspondem a encontros genuínos. Para $n$ suficientemente grande, $0<\xi-m/n<1/(2n^2)$ porque $A,a>1$. Assim $m/n$, reduzida a termos mínimos, é uma convergente inferior de $\xi$ pelo critério de Legendre. Um expoente admissível $n$ determina $B$, e $T(t)=C(B)$ determina $t$ e $m$. [Axler, equação (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

## Separação entre dois expoentes

Considere dois expoentes admissíveis $n<n'$ e escreva $r=n'/n$. O determinante inteiro das duas direções satisfaz, por (1),

\[
nm'-n'm=c(r-r^{-1})+\frac d n(r-r^{-2})+O_{D_B,D_t}(r/n^2). \tag{2}
\]

Isso é positivo para $n$ suficientemente grande, uniformemente em $r$. Com efeito, $d>0$, $r-r^{-1}\ge r-1$ e $r/(r-1)\le n+1$ porque $n'\ge n+1$. Assim o determinante é pelo menos 1. Fixe $\rho>1$ com $c(\rho-\rho^{-1})<1/2$. Se $r<\rho$, o lado direito de (2) é menor que 1 em altura suficiente. Consequentemente $n'/n\ge\rho$ para todo par alto. Mais precisamente, (2) dá, de maneira uniforme no par,

\[
\frac{n'}n\ge Aa+\sqrt{(Aa)^2+1}-O_{D_B,D_t}(1/n).
\]

Para ver a uniformidade na última afirmação basta separar as razões maiores que a raiz indicada. Nas menores, o erro total após o primeiro termo de (2) é $O_{D_B,D_t}(1/n)$, e a derivada de $r-r^{-1}$ é pelo menos 1.

## Separação entre quatro expoentes

Tome quaisquer quatro expoentes admissíveis $N=n_0<n_1<n_2<n_3$, com $N$ suficientemente grande, e ponha $r_i=n_i/N$. Considere o determinante inteiro com linhas

\[
(n_i^2,n_i m_i,m_i^2,1).
\]

Operações de coluna transformam as linhas em $(n_i^2,n_i\delta(n_i)-c,\delta(n_i)^2,1)$, preservando o módulo do determinante. De fato, a segunda coluna antes da subtração de $c$ vem de $\xi n_i^2-n_i m_i$, e a terceira vem de $\xi^2n_i^2-2\xi n_i m_i+m_i^2$. A transformação linear das três primeiras colunas tem determinante $-1$. Fatorando $N^2,d/N,c^2/N^2,1$ das colunas e multiplicando cada linha por $r_i^2$, obtemos o módulo

\[
\frac{dc^2}{N\prod_i r_i^2}
\left|\det\left(r_i^4,\ r_i+O(1/N),\ 1+O(1/(Nr_i)),\ r_i^2\right)_{0\le i\le3}\right|. \tag{3}
\]

As constantes implícitas dependem apenas das duas classes. O determinante sem os erros tem módulo

\[
\left(\sum_i r_i\right)\prod_{i<j}(r_j-r_i).
\]

Para obter a fórmula, ordene as colunas pelos graus (0,1,2,4) e substitua $x^4$ por $(\sum_i r_i)x^3$ mais um polinômio de grau no máximo 2, pois os quatro $r_i$ são raízes de $\prod_i(x-r_i)$. Resta o determinante de Vandermonde. Por (2), $r_j-r_i\ge(1-1/\rho)r_j$, logo seu módulo é pelo menos $(1-1/\rho)^6r_1r_2^2r_3^4$. Cada erro relativo nas duas colunas perturbadas em (3) é $O(1/N)$. Em cada termo do determinante, o produto das quatro entradas sem erros é no máximo $r_1r_2^2r_3^4$, pela desigualdade de rearranjo aplicada às potências (0,1,2,4). A perturbação total é portanto $O(r_1r_2^2r_3^4/N)$. Isso prova que (3) é um inteiro não nulo para $N$ grande, mesmo quando as razões crescem sem teto.

O determinante modelo também é no máximo $r_1r_2^2r_3^4$. Dividir por esse produto deixa $(\sum_i r_i/r_3)\prod_{i<j}(1-r_i/r_j)$. Somente os três fatores com $j=3$ já compensam o primeiro fator, porque $(1+\sum_{i<3} x_i)\prod_{i<3}(1-x_i)\le1$ para $x_i=r_i/r_3\in(0,1)$. Isso segue de $1+z\le e^z$ e $1-x\le e^{-x}$. Segue de (3) que

\[
1\le \frac{dc^2}{N}(1+O_{D_B,D_t}(1/N))\frac{r_3^2}{r_1}.
\]

Equivalentemente, os quatro expoentes satisfazem

\[
 n_3^2\ \ge\ \frac{1-O_{D_B,D_t}(1/n_0)}{dc^2}\, n_0^2 n_1,
 \qquad \frac1{dc^2}=\frac{8A^4a^3}{1+\log4}. \tag{4}
\]

Em particular $n_3\gg_{D_B,D_t}n_0^{3/2}$. Listando os encontros ordenados por $n$, cada subsequência obtida ao tomar um de cada três tem $n_{i+3}\ge n_i^{4/3}$ para $n_i$ suficientemente grande. Logo há $O_{D_B,D_t}(1+\log\log N)$ encontros até expoente $N$. Como $n\asymp_{D_B}\log B$, isso prova a cota em $X$. O segundo termo de (1) permite extrair o fator $1/N$ do determinante de quatro pontos.

## Forma uniforme nas duas classes

A constante da cota de contagem pode ser absoluta. Para ver isso, trabalhe em $x=nA$ e $y=ma$, sem dividir a expansão por $a$. A fórmula de Pell dá $x=\log(4B)+O(1/B)$ com constante absoluta e a expansão da soma prima dá

\[
x-y=\frac1{2x}+\frac{1+\log4}{2x^2}+O(x^{-3}).
\]

O erro é absoluto, pois $t\sim B$ uniformemente e os termos exponenciais das duas fórmulas de Pell são $O(B^{-2})$. No argumento de dois pontos, $xy'-x'y=Aa(nm'-n'm)$ é positivo uniformemente para $x$ grande. A prova de (2) usa agora $x'-x\ge A>1$, que garante $r/(r-1)\le x+1$. Logo o determinante é pelo menos $Aa>1$ e as razões de dois valores distintos de $x$ ficam separadas de 1 por uma constante absoluta.

Para quatro pontos, as colunas $(x^2,xy,y^2,1)$ dão um determinante que é $(Aa)^3$ vezes o inteiro original. O cálculo de (3) aplica-se com $N=x_0$, $c=1/2$, $d=(1+\log4)/2$ e a separação absoluta. Portanto, uniformemente em qualquer par de classes,

\[
x_3^2\ge \frac{8(Aa)^3}{1+\log4}\bigl(1-O(1/x_0)\bigr)x_0^2x_1
\]

para $x_0$ acima de uma constante absoluta. Isso dá $x_{i+3}\ge x_i^{4/3}$ para todo $x_i$ acima de outro limiar absoluto. Os cortes abaixo do limiar pertencem a um conjunto finito independente das classes. Segue a cota $O(1+\log\log\log X)$ com constante absoluta para cada par.

A cota controla a quantidade de encontros para um par de classes de cada vez. As classes podem variar no problema original, e (4) permite encontros isolados e encontros muito afastados mesmo dentro de um par fixo.

Para o par $(5,7)$, a condição de fração contínua junto com cotas explícitas para a soma prima dá uma exclusão finita por aritmética inteira até o expoente $10^{1000}$ do corte inferior. [Certificado para o par do encontro em 28](ParCincoSete.md)
