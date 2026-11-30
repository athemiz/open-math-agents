# Uma cota efetiva para as classes em direções próximas de 1

Considere um encontro inferior genuíno \(T(t)=C(B)\). Escreva \(g=\gcd(2t+1,2B+1)\), \(a=(2t+1)/g\), \(b=(2B+1)/g\), \(\Delta=b-a\), \(L=\log B\) e \(X=\log L\). Para \(j=-1,2,9\), defina
\[
 F_j=a^2+j(b^2-a^2),\qquad d_j=\operatorname{sf}(F_j),\qquad
 d=\operatorname{sf}(F_{-1}F_2F_9).
\]
O símbolo \(\operatorname{sf}\) denota a parte livre de quadrados positiva. Os três \(F_j\) são os fatores primitivos ligados à classe de 28. [Definição dos fatores](../cinco-termos-reais/CincoTermos.md)

**Se \(X\ge 10^{120}\) e \(\log(2\Delta)\le X^{1/4}\), pelo menos dois dos três \(d_j\) excedem \(\sqrt X\). Em particular, \(d>X/49\).** O limiar é uniforme, inclusive com classes variáveis, e qualquer um dos três fatores pode ter a parte livre de quadrados menor. Há também uma exclusão mais elementar em um intervalo maior de \(\Delta\). Se \(L>31.4\) e \(\Delta\le L/20\), então \(d\) tem pelo menos três divisores primos distintos.

As duas conclusões usam apenas o encontro da soma triangular com a soma não prima. A aplicação a um possível encontro triplo é imediata.

## A altura e a separação dos quadrados

A relação com a altura genuína é
\[
  \frac{49}{26}L<\frac{a}{\Delta}
  =\frac{2t+1}{2(B-t)}<3L\qquad(L>31.4).
  \tag{1}
\]
Usam-se \(t>.98B\) e \(B/(2L)<B-t<.52B/L\), que seguem das cotas da soma prima em \(B\) e de \(2P(B)=(B-t)(B+t+1)\). Em particular \(\Delta/a<1/50\). Assintoticamente \(a/\Delta\sim 2\log B\). [Cotas no encontro genuíno](../divisores-nos-centros/DoisDivisoresNaTravessia.md)

As três identidades que dão acesso à direção são
\[
             F_j=(a+j\Delta)^2-j(j-1)\Delta^2,\qquad
             j(j-1)\in\{2,2,72\}.
             \tag{2}
\]
Se \(a>36\Delta^2\), todos os \(F_j\) ficam estritamente entre \((a+j\Delta-1)^2\) e \((a+j\Delta)^2\). Para \(j=9\), por exemplo, a distância \(72\Delta^2\) ao quadrado superior é menor que \(2a+18\Delta-1\). Os outros dois casos usam \(2\Delta^2\). A hipótese \(\Delta\le L/20\) fornece \(36\Delta^2\le(9/5)L\Delta<a\) por (1).

Como \(\gcd(a,b)=1\), vale \(\gcd(F_i,F_j)\mid j-i\). Nenhum dos primos 3 ou 5 divide \(F_{-1}=2a^2-b^2\), pois 2 é não resíduo nesses primos. As formas são ímpares. Assim \(F_{-1}\) é coprimo aos outros dois, enquanto \(\gcd(F_2,F_9)\mid7\). Como \(a,b\) são ímpares, cada \(F_j\) e cada \(d_j\) é 1 módulo 8. Se os três \(d_j>1\), cada um fornece um primo distinto a \(d\). Para \(d_2,d_9\) pode-se escolher um primo diferente de 7, pois nenhum dos dois é 7. O único primo que pode desaparecer do produto das partes livres de quadrados é 7, quando aparece duas vezes. Portanto \(d_k\le7d\) para cada \(k\) e \(d_{-1}d_2d_9\le49d\).

## A razão de duas soluções de Pell

Tome \(i<j\) em \(\{-1,2,9\}\) com \(d_i,d_j>1\). Escreva \(N_j=j(j-1)\Delta^2\), \(N=72\Delta^2\), e escolha a unidade \(\epsilon_j>1\) de menor valor positivo com norma \(+1\) em \(\mathbb Q(\sqrt{d_j})\). Ponha \(R_j=\log\epsilon_j\), e use as mesmas definições para \(i\). A cota efetiva é
\[
\boxed{\;
 X-\log25
 < 10^{15}R_iR_j(R_i+R_j+2\log N)
     \bigl(1+\log(2\log(3a))\bigr).
 \;}
 \tag{3}
\]

Com efeito, defina \(\alpha_j=a+j\Delta+\sqrt{F_j}\) na imersão real escolhida. O conjugado vale \(N_j/\alpha_j>0\) por (2). As duas quantidades \(\alpha_i,\alpha_j\) estão em \((\sqrt{N_i},3a)\), \((\sqrt{N_j},3a)\), respectivamente, pois \(\Delta/a<1/50\). Sua razão satisfaz
\[
 0<\frac{\alpha_j}{\alpha_i}-1<44\frac{\Delta}{a}<\frac{25}{L}.
 \tag{4}
\]
Para a cota superior, basta usar \(\Delta<a/4\), \(b^2-a^2<(9/4)a\Delta\) e \(\sqrt{F_k}>a/2\) para os três \(k\). A identidade
\[
 \alpha_j-\alpha_i
   =(j-i)\Delta+\frac{(j-i)(b^2-a^2)}{\sqrt{F_j}+\sqrt{F_i}}
\]
dá \(\alpha_j-\alpha_i<(65/2)\Delta\), e \(\alpha_i>3a/4\) completa (4).

Reduza \(\alpha_k=\beta_k\epsilon_k^{n_k}\) com \(n_k\ge0\) e \(\sqrt{N_k}\le\beta_k<\sqrt{N_k}\epsilon_k\). Os dois conjugados de \(\beta_k\) são positivos e o menor é \(N_k/\beta_k\le\sqrt{N_k}\). Como \(\beta_k\) é inteiro algébrico, sua altura logarítmica absoluta é no máximo \((R_k+\log N_k)/2\). As unidades têm altura \(R_k/2\). Temos \(n_k<2\log(3a)\), pois o traço inteiro de \(\epsilon_k>1\) tem valor pelo menos 3 e \(R_k>1/2\).

A quantidade positiva em (4) é a expressão multiplicativa não nula
\[
       \epsilon_j^{n_j}\epsilon_i^{-n_i}(\beta_j/\beta_i)-1 .
\]
Ela está em um corpo real de grau no máximo 4. No limite explícito de Matveev usam-se \(2R_i,2R_j,2(R_i+R_j)+4\log N\) como parâmetros de altura. Eles dominam o grau vezes as alturas e os módulos dos logaritmos reais. Com três fatores e grau no máximo quatro, o coeficiente do teorema é menor que \(10^{14}\). Se algum expoente for zero, pode-se omitir o fator correspondente, já que cada parâmetro excede 1. Se sobra só a razão \(\beta_j/\beta_i\), a desigualdade de altura elementar \( -\log|\gamma-1|\le4h(\gamma-1)\le4h(\gamma)+4\log2\), para \(0<|\gamma-1|<1\), é suficiente. Comparar a cota inferior resultante com (4) prova (3). [Matveev, Corolário 2.3](https://www.mathnet.ru/eng/im314) · [Forma multiplicativa explícita, Teorema 3.5](https://pure.mpg.de/pubman/item/item_3181483_3/component/file_3181484/arXiv%3A1803.10434.pdf)

## Uma subfamília variável com cota uniforme

Para \(d_k>1\), vale \(R_k\le8\sqrt{d_k}\log(2d_k)\). De fato, para o discriminante fundamental \(D_k\le4d_k\), a fórmula analítica dá \(2h_k\log\epsilon_{\mathrm{fund}}=\sqrt{D_k}\,L(1,\chi_{D_k})\). O primeiro período da série é majorado por \(1+\log D_k\), e a cauda por 1, usando a soma nula em cada período e somação parcial. Como \(h_k\ge1\) e \(\epsilon_k\) é a unidade fundamental ou seu quadrado, segue \(R_k\le\sqrt{D_k}(2+\log D_k)\le8\sqrt{d_k}\log(2d_k)\). [Fórmula de classe quadrática real](https://arxiv.org/abs/0706.0206)

Suponha agora \(X\ge10^{120}\) e \(\log(2\Delta)\le X^{1/4}\). Já \(X\ge16\) basta para implicar \(\Delta\le L/20\), pois \(X-X^{1/4}\ge\log10\). Logo todos os \(d_k>1\). Se dois deles fossem \(\le\sqrt X\), teríamos
\[
 \begin{aligned}
 R_i,R_j&\le8X^{1/4}\log X,&
 \log N&\le 4X^{1/4},\\
 \log(3a)&\le 2X,&
 1+\log(2\log(3a))&\le2\log X .
 \end{aligned}
\]
A terceira desigualdade usa \(a<3L\Delta\) de (1). Assim o lado direito de (3) seria menor que \(2\cdot10^{19}X^{3/4}(\log X)^4\). No extremo \(X=10^{120}\), temos \(2\cdot10^{19}\cdot300^4<X^{1/4}/2\), e \(X^{1/4}/(\log X)^4\) cresce quando \(\log X>16\). Portanto o lado direito é menor que \(X/2<X-\log25\) em toda a faixa, contradição. Pelo menos dois \(d_k>\sqrt X\), e \(49d\ge\prod_k d_k>X\).

Em particular, o argumento dá uma condição efetiva em \(\Delta,d_i,d_j\) via (3) e uma cota uniforme para \(d\) quando \(\Delta\) cresce devagar. A hipótese sobre \(\Delta\) corresponde a um máximo divisor comum \(g\) muito grande. De \(2(B-t)>B/L\) segue, nesse caso, \(g>2B/(L\exp(X^{1/4}))\). As cotas não obrigam um novo encontro a ter um máximo divisor comum dessa ordem e deixam em aberto as classes cujas partes livres de quadrados são todas grandes.

## Cota para uma lacuna primitiva prescrita

Fixe \(\Delta\) e duas partes livres de quadrados \(d_i,d_j>1\). Ponha
\[
 K_0=10^{15}R_iR_j(R_i+R_j+2\log N),\qquad
 K_1=K_0+\log(9\Delta)+4 .
\]
Então \(X<16K_1^2\). Se \(X\ge16K_1^2\), de \(a<3L\Delta\) segue \(\log(3a)<2X\), logo \(1+\log(2\log(3a))\le1+\log(4X)<2\sqrt X\). O lado direito de (3) seria menor que \(2K_0\sqrt X<X/2\), contrariando o lado esquerdo. Esta cota também dá um limite efetivo em função de \((\Delta,d)\) apenas. Se há ao menos dois fatores não quadrados, use \(d_i,d_j\le7d\) na cota explícita dos reguladores. Se algum fator for quadrado, vale \(L<20\Delta\) pelo argumento de espaçamento dos quadrados.

Para reguladores fixados e \(\Delta\le L\), (3) dá ainda, quando \(X\ge32\),
\[
 \log\Delta>
 \frac{X}{16\cdot10^{15}R_iR_j\log X}
     -\frac{R_i+R_j}{4}-\frac{\log72}{2}.
\]
De fato \(\log(3a)<3X\), \(1+\log(2\log(3a))\le2\log X\) e \(X-\log25>X/2\). Portanto um par de partes livres de quadrados fixas exige que a lacuna primitiva \(\Delta\) cresça pelo menos como \(\exp(cX/\log X)\) para alguma constante efetiva dependente do par, ainda que a terceira parte livre de quadrados varie.
