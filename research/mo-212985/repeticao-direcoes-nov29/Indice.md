# Quantas vezes uma direção racional pode ocorrer

Escreva $T(x)=x(x+1)/2$, $P(x)$ para a soma dos primos até $x$ e $C(x)=T(x)-P(x)$. Fixe uma razão reduzida $u/d$ dos centros $(2t+1)/(2x+1)$ em uma das duas famílias. Na família inferior, $x$ é não primo e $C(x)=T(t)$. Na superior, $x$ é primo e $P(x)=T(t)$. Seja $X$ o primeiro corte dessa direção na família escolhida. Em ambas as famílias $u,d$ são ímpares e coprimos. Para $X$ grande, ponha

\[
\alpha=\begin{cases}
1-(u/d)^2,&\text{família inferior},\\
(u/d)^2,&\text{família superior},
\end{cases}
\qquad
J=\sqrt{\frac{2(X+1)}{\alpha d}} .
\]

Para todo $\sigma>17/30$ fixo, a multiplicidade da direção em toda a semirreta $x\ge X$ satisfaz

\[
M_d\ll_\sigma
1+\frac{X^\sigma}{\max\{d,\min(d^2,\sqrt{X\log X/d})\}} .
\tag{1}
\]

Em particular, o passo efetivo passa de $d$ a $d^2$ quando $d^5$ está abaixo da escala $X\log X$. Para $d$ entre as escalas $(X\log X)^{1/5}$ e $(X\log X)^{1/3}$, o passo fornecido pela prova é da ordem de $\sqrt{X\log X/d}$. Para $d\ge X^\sigma$ e $X$ suficientemente grande há apenas um corte em ambas as famílias. A prova dá ainda um reforço por crivo para a família superior e um módulo conjunto para os três centros de uma coincidência exata. Para estender (1) a todo $X\ge2$, absorva na constante o número finito de direções que começam abaixo do limiar da estimativa. Cada uma tem multiplicidade finita porque $\alpha>0$ é fixo e o quociente centrado tende a zero. A direção inferior de $X=1$ só ocorre em $1$, pois $P(x)>0$ para todo $x\ge2$. [Problema original](https://mathoverflow.net/questions/212985) · [Comparação anterior de direções inferiores](../RationalScalingOfTriangularNonprimePrefixes.md)

## O diâmetro da direção

Em qualquer corte da direção, $P(x)=\alpha T(x)+\gamma$, com $\gamma=\alpha/8$ na família inferior e $\gamma=(\alpha-1)/8$ na superior. Em particular, se $x<y$ são dois cortes na mesma direção, então, com $H=y-x$ e $m=(x+y+1)/2$,

\[
P(y)-P(x)=\alpha Hm.
\tag{2}
\]

A expansão da soma prima por somação parcial, aplicada no corte $x$, dá

\[
\alpha=\frac1{\log x}+\frac1{2(\log x)^2}+O((\log x)^{-3}).
\tag{3}
\]

Para $x^\sigma\le H\le x^{.99}$, a estimativa de Guth–Maynard para a contagem de primos em intervalos curtos dá
$\pi(y)-\pi(x)=H/\log x+O_\sigma(H/(\log x)^4)$. A substituição de cada primo por $m$ muda o quociente $(P(y)-P(x))/(Hm)$ em $O(H/(x\log x))$. Logo esse quociente é $1/\log x+O_\sigma((\log x)^{-3})$, em desacordo com (2) e (3). Se $x^{.99}<H<x$, subdivida em intervalos de comprimentos comparáveis a $x^{.9}$ e menores que $x^{.99}$. Em cada trecho o quociente pela soma de todos os inteiros é no máximo $1/\log x+O((\log x)^{-3})$. A soma preserva a comparação. Para $H\ge x$, use (3) nos dois cortes. A diferença entre os termos $1/\log x$ e $1/\log y$ é de pelo menos uma constante positiva vezes $(\log x)^{-2}$. Os segundos termos têm a mesma ordem monotônica e os erros são menores. Basta fazer a prova para $17/30<\sigma<.9$, pois qualquer $\sigma$ maior afrouxa a cota. Isso coloca toda a direção no intervalo de comprimento $S=X^\sigma$ iniciado no primeiro corte $X$. [Guth e Maynard, Corolário 1.3](https://arxiv.org/html/2405.20552v2) · [Axler, expansão (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

## O módulo do passo próximo

Cada corte da direção tem $2x+1=g d$ com $g$ ímpar. Logo $d\mid H$. Seja $A=\alpha d^2$, inteiro positivo coprimo a $d$, e $K=\pi(y)-\pi(x)$. Cada primo contado em $K$ fica a uma distância de no máximo $(H-1)/2$ de $m$. Também $K(x+1)\le \alpha Hm$ por (2). Segue que

\[
|K-\alpha H|\le\frac{K(H-1)}{2m}
\le\frac{\alpha H(H-1)}{2(x+1)}.
\tag{4}
\]

Se $H\le J$, a última expressão é menor que $1/d$. Como $\alpha H=A(H/d)/d$, ou essa expressão é inteira ou a sua distância de um inteiro é pelo menos $1/d$. Portanto

\[
K=\alpha H,\qquad d^2\mid H .
\tag{5}
\]

Na família superior, $H$ é sempre par e $A=u^2$ é ímpar. Para um passo $H\le J$, (5) faz $K$ par. A soma dos $K$ primos ímpares também é par, enquanto (2) dá essa soma como $(K/2)(x+y+1)$. Como $x+y+1$ é ímpar, temos $4\mid K$ e **$4d^2\mid H$**.

Como controle da paridade, tome $u=1$, $d=3$, $x=397$ e $y=433$. O subconjunto de primos $\{401,409,419,433\}$ tem exatamente a contagem $K=4$ e a soma $1662=K(x+y+1)/2$ exigidas para $H=4d^2$. O intervalo genuíno contém também 421 e 431. A paridade e o momento, quando considerados apenas para o subconjunto, permitem atingir o primeiro múltiplo positivo de $4d^2$.

Assim, em uma família use $q_0=d,q_1=d^2$ e na outra $q_0=2d,q_1=4d^2$. Todos os passos são múltiplos de $q_0$. Os passos de tamanho até $J$ são múltiplos de $q_1$. Em particular, a separação entre dois cortes é pelo menos

\[
\Lambda=\min\left\{q_1,\ q_0\bigl(\lfloor J/q_0\rfloor+1\bigr)\right\}.
\tag{6}
\]

Em um intervalo de comprimento $S$ isso dá $M_d\le1+\lfloor S/\Lambda\rfloor$. Como $J\asymp\sqrt{X\log X/d}$ por (3), obtemos (1). Também é possível testar uma diferença $H=d v$ diretamente. A distância do inteiro $A v$ a $d\mathbb Z$ deve ser no máximo $d\alpha H(H-1)/(2(X+1))$, pela própria (4).

Há uma consequência independente de um limite prévio sobre $d$. Se $H^3\le 2(X+1)/\alpha$, então $d\le H$ implica $H\le J$. Em particular, todo passo repetido nessa faixa cruza um número de primos divisível por $d^2-u^2$ na família inferior e por $4u^2$ na superior. Esses múltiplos são positivos. Como $d^2-u^2$ é divisível por 8, a família inferior precisa cruzar pelo menos oito primos. A superior precisa cruzar pelo menos quatro. Pelas relações (3) e (4) e pelo diâmetro $S=o(X)$, todo passo repetido tem $K\sim H/\log X$ uniformemente. Portanto, para uma constante absoluta suficientemente pequena $c>0$, os mesmos testes de divisibilidade valem quando se especifica o limite $K\le cX^{1/3}(\log X)^{-2/3}$.

## Crivo dos cortes primos

Defina

\[
\mathcal B(H,q)=1+\frac{H}{\varphi(q)\log(2+H/q)} .
\]

O número de primos em qualquer classe módulo $q$ dentro de um intervalo de comprimento $H$ é $O(\mathcal B(H,q))$. Para $H>2q$ isso segue de Brun–Titchmarsh, com até um primo quando a classe é não reduzida. Para $H\le2q$ a contagem de inteiros da classe basta. Na família superior todos os cortes estão na mesma classe módulo $2d$. Além disso, dentro de cada subintervalo de comprimento até $J$, estão em uma só classe módulo $4d^2$. Particionando o intervalo total, obtemos a cota adicional

\[
M_d\ll
\min\left\{
\mathcal B(S,2d),\
(1+S/J)\,\mathcal B(\min\{S,J\},4d^2)
\right\}.
\tag{7}
\]

Toma-se o menor limite entre (6) e (7). Por exemplo, se $d\le X^{1/5-\delta}$ para $\delta>0$ fixo, então $J/d^2\gg X^{5\delta/2}$ e $J\ll S$. Logo (7) vale com $O_{\sigma,\delta}(1+X^\sigma/(\varphi(4d^2)\log X))$. Se $d$ é no máximo uma potência fixa de $\log X$, essa cota ganha quase um fator $\log X$ sobre a contagem pela separação. [Brun–Titchmarsh para intervalos arbitrários](https://arxiv.org/abs/2312.16090)

## Uma direção de três centros

Fixe a direção primitiva $(a,b,w)$, com inteiros positivos ímpares e $\gcd(a,b,w)=1$, de coincidências exatas $T(t)=C(B)=P(p)$. Assim
$(2t+1,2B+1,2p+1)=g(a,b,w)$ em cada coincidência. Sejam $(B_0,p_0)$ os cortes da primeira. As direções reduzidas nas duas famílias têm denominadores

\[
d_B=\frac b{\gcd(a,b)},\qquad d_p=\frac w{\gcd(a,w)} .
\]

Use os valores $J_B,J_p$ definidos acima com os respectivos cortes e razões, e escreva

\[
R=\min\{B_0^\sigma/b,\ p_0^\sigma/w\},\qquad
J_*=\min\{J_B/b,\ J_p/w\},\qquad
E=\operatorname{lcm}\left(
\frac{d_B^2}{\gcd(d_B^2,b)},\frac{4d_p^2}{\gcd(4d_p^2,w)}
\right).
\]

A diferença entre multiplicadores ímpares é $2v$, de modo que as diferenças dos cortes são $bv$ e $wv$. O diâmetro força $v<R$. Como $w$ é ímpar e os dois cortes superiores são primos ímpares, $v$ é par. Para $v\le J_*$, os dois módulos de passo exigem $E\mid v$. Por isso a multiplicidade é no máximo

\[
1+\left\lfloor
\frac{R}{\min\{E,\ 2(\lfloor J_*/2\rfloor+1)\}}
\right\rfloor.
\tag{8}
\]

Na situação em que $a,b,w$ são coprimos dois a dois, obtemos $E=4bw$. O passo curto do corte inferior é então múltiplo de $4b^2w$, enquanto a condição inferior sozinha dava $b^2$. O crivo também se aplica aqui. No intervalo de comprimento $wR$ todos os $p$ ficam em uma classe módulo $2w$, e em cada subintervalo de comprimento $wJ_*$ ficam em uma classe módulo $wE$. A cota adicional é

\[
O\!\left(\min\{\mathcal B(wR,2w),\
(1+R/J_*)\mathcal B(w\min(R,J_*),wE)\}\right).
\tag{9}
\]

Como $w/b=(p_0/B_0)(1+O(1/B_0))\asymp\sqrt{\log B_0}$ por (3) e as identidades triangulares, o diâmetro observado em $B$ também satisfaz $bR\ll B_0^\sigma(\log B_0)^{-(1-\sigma)/2}$ para $\sigma<1$. Isso usa o intervalo mais curto, em termos relativos, do corte superior.

## Uma formulação por momentos locais

Há uma contagem independente em função dos momentos da contagem prima na janela que abriga a direção. Fixe $17/30<\sigma<.9$ e escreva $L=\log X$. Para $1\le H\le S$, seja $m_H$ o número de pares consecutivos nessa direção com diferença em $[H,2H]$. Para cada inteiro fixo $j\ge1$, vale

\[
m_H\ll_{j,\sigma}
\frac{L^{4j+4}}{H^{2j+2}}
\int_X^{X+2S}\int_H^{3H}
\left(\pi(v+h)-\pi(v)-\frac h{\log v}\right)_+^{2j}
\,dh\,dv ,
\tag{10}
\]

onde $u_+=\max(u,0)$. Para um par com início $x$ e diferença $\Delta$, (3) e (4) dão
$K-\Delta/\log x\ge\Delta/(3(\log x)^2)$ para $X$ grande. Aqui o erro de (4) é $O(\Delta^2/(X L))=o(\Delta/L^2)$, pois $\Delta\le S=o(X/L)$. Ponha $e=H/(100L^2)$. Em todo retângulo
$x\le v\le x+e$, $\Delta\le h\le\Delta+e$, o extremo direito é pelo menos $x+\Delta$. No extremo esquerdo podem ser perdidos no máximo $e$ inteiros, pois $x$ é inteiro. A mudança de $\Delta/\log x$ para $h/\log v$ é no máximo $e/\log x$. O excesso portanto continua $\gg H/L^2$ em uma área $e^2$. Os retângulos de pares consecutivos da direção têm projeções de interior disjunto no eixo $v$, já que os inícios estão separados por pelo menos $H$. Somar as suas contribuições prova (10).

A cota (10) precisa de estimativas de momentos concentradas na janela $[X,X+2S]$ para superar o espaçamento. Por exemplo, estender a integral em $v$ à oitava inteira e usar uma medida excepcional global de ordem $X^{\mu+o(1)}$ produz um custo da ordem de $X^{\mu+o(1)}/H$ ao aplicar o mesmo argumento aos retângulos. A contagem elementar dos pares dessa única direção já é $O(1+S/H)$. As cotas globais de segundo e quarto momentos examinadas em escalas como $H=X^{.50}$ e $H=X^{.54}$ têm expoentes de medida maiores que $17/30$. Nesses casos o ganho exige informação localizada ou uma desigualdade adicional. [Gafni e Tao, §§2–3](https://arxiv.org/html/2505.24017v1) · [Tabela local de majorantes](../MultiplicityOfPrimePrefixSquareclasses.md)

O trabalho anterior sobre homotetias centradas já continha o diâmetro (em termos de pares) e o argumento de (4) para o corte inferior. A formulação global por denominador, a paridade superior que quadruplica o módulo de passo, as contagens por crivo, a combinação dos módulos nos três centros e a carga por momentos locais são as extensões aqui apresentadas.
