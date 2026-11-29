# Espaçamento de pares com excesso primitivo fixo

Escreva \(P(x)=\sum_{q\le x,\ q\text{ primo}}q\), \(T(t)=t(t+1)/2\) e \(C(B)=T(B)-P(B)\). Em dois encontros triplos de valores crescentes, use \((p,t,B)\) e \((p',t',B')\) para os dois conjuntos de cortes. Ponha

\[
 K=\pi(p')-\pi(p),\quad W=t'-t,\quad J=(B'-\pi(B'))-(B-\pi(B)),
 \quad g=\gcd(K,W,J),\quad (k,w,j)=(K,W,J)/g.
\]

O excesso primitivo \(n=w-j\) é um inteiro positivo. Seja \(E=w^2-j^2-k^2\). Uniformemente em **todos** os pares, com \(L=\log p'\to\infty\),

\[
 \frac{k^2}{n^2}=4L+O(\log L),\qquad
 \frac{E}{n^2}=2\log L+O\!\left(\frac{(\log L)^2}{L}\right)
 =4\log\frac{k}{2n}+O\!\left(\frac{(\log L)^2}{L}\right). \tag{1}
\]

Para cada \(n\) fixo, isso permite apenas \(O_n(1+\log\log X)\) direções primitivas de pares com \(p'\le X\). Para \(p'\) suficientemente grande, cada direção confina o seu primo final a um intervalo multiplicativo de razão \(e+o(1)\). Em ordem crescente de \(p'\), janelas de direções distintas são separadas por um fator de pelo menos \(\exp(1/(2n^2))-o_n(1)\) na escala \(\log p'\). Se o primeiro encontro for fixado, cada direção permite no máximo um segundo encontro suficientemente alto. Em particular, a contagem \(O_n(1+\log\log X)\) vale para os segundos encontros de excesso primitivo \(n\) medido a partir de 28. A multiplicidade \(g\) e a distância entre os cortes podem crescer arbitrariamente. [Resultado anterior para excesso absoluto fixo](../intervalos-entre-triplas/RepeatedShortPairs.md)

Há também uma cota de distância sem fixar \(n\). Escrevendo \(D=W-J=gn\), em todo par com \(p'\) suficientemente grande,

\[
 W,J\ge (2-o(1))D\log p',\qquad
 p'-p\ge \left(\tfrac12-o(1)\right)D\sqrt{\log p'}\,\log\log p'. \tag{2}
\]

Efetivamente, para todo par com primeiro corte não primo \(B\ge45\,500\,250\,000\,000\) e sem restrição no segundo corte, vale

\[
 W^2>J^2+\left(1+\frac{9\log\log B'}{20\log B'}\right)K^2. \tag{2a}
\]

Se o segundo corte satisfizer \(B'\ge10^{18}\), vale para **todo** primeiro encontro, inclusive 28,

\[
 W^2>J^2+\left(1+\frac{2\log\log B'}{5\log B'}\right)K^2. \tag{2b}
\]

## As duas inclinações verdadeiras

Interpole linearmente as somas primas no posto real \(r\) e denote a massa por \(y(r)\). Seja \(\tau(y)=T^{-1}(y)\) e seja \(\mathfrak j(y)\) a inversa da interpolação das somas não primas no seu próprio posto. No interior de uma célula prima o primo ativo é \(q\) e \(y'(r)=q\). O não primo ativo \(b\) é dado por \(C(b)-b<y(r)<C(b)\), fora das transições. Quase em toda parte, as duas taxas exatas são

\[
 A_1(r)=\frac{d}{dr}\tau(y(r))=\frac{q}{\sqrt{2y(r)+1/4}},\qquad
 A_2(r)=\frac{d}{dr}\mathfrak j(y(r))=\frac{q}{b}.
\]

As funções são contínuas nas variáveis que se integram, com número finito de transições em qualquer intervalo compacto. Integre de \(\pi(p)\) a \(\pi(p')\) e use uma barra para denotar a média uniforme em \(r\). As coincidências genuínas nos dois extremos dão

\[
 \overline{A_1}=W/K=w/k,\qquad \overline{A_2}=J/K=j/k. \tag{3}
\]

O sinal de \(n\) também é exato. Se \(b<c\) são dois não primos consecutivos, \(C(c)-C(b)=c\). Para \(\rho=T^{-1}(C(b))\), temos \(\rho\le b\), com \(\rho<b\) para \(b\ge4\), e \(\rho+1<c\) também para \(b=1,c=4\). Segue \(T^{-1}(C(c))-\rho>1\). Somando ao longo dos \(J\) não primos, obtemos \(W>J\).

## Cota efetiva para todo o intervalo entre dois encontros

Na faixa de (2a), ponha \(v(x)=2P(x)/x^2\), \(l=\log b\), \(\ell=\log q\), \(y=P(q)-\alpha q=C(b)-\beta b\) em cada célula com \(0\le\alpha,\beta\le1\). Denote por \(a_0= (2y+1/4)/q^2\) o denominador da diferença de quadrados. As taxas verdadeiras dão

\[
 A_1^2-A_2^2-1
 =\frac{v(b)-v(q)-(1-2\beta)/b-1/(4b^2)+2\alpha/q-1/(4q^2)}{a_0}.
\]

Nesta faixa as estimativas explícitas das mesmas células dão \(l>31\), \(q>b\), \(\ell<2l\), \(q/b>0.97\sqrt\ell\) e \(a_0<1.02/\ell\). A penúltima segue de \(\sqrt{2y+1/4}/b>0.98\) e da última. Assim \(\ell-l>\tfrac12\log l+\log(0.97)>0.48\log l\), usando \(\log l>3\) e \(\log(0.97)>-3/97\). As cotas de Axler para \(v\) têm os três primeiros coeficientes iguais, \(1,1/2,1/2\), e quartas constantes \(3/10\) e \(53/40\). Como \(l<\ell\), segue \(v(b)-v(q)>(\ell-l)/(l\ell)-(41/40)\ell^{-4}\). O numerador acima é maior que essa diferença menos \(2/b\). Usando \(b>200l^2\), \(\ell<2l\) e \((41/40)l^{-2}<0.002\), segue

\[
 A_1^2-A_2^2-1>
 \frac{0.48\log l-0.022}{1.02l}>
 \frac{9}{20}\frac{\log l}{l}.
\]

Aqui \(b\le B'\) e a função \(\log l/l\) decresce em \(l>31\). Logo \(A_1>\sqrt{A_2^2+c}\) em todo o intervalo fora das transições, com \(c=1+9\log\log B'/(20\log B')\). Pela convexidade de \(z\mapsto\sqrt{z^2+c}\), temos \(\overline{A_1}>\sqrt{(\overline{A_2})^2+c}\), que dá (2a) por (3). [Margens para as células, fórmulas (2)–(4)](../ranks/ThreeRankDirections.md) · [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Para (2b) seja \(B_0=45\,500\,250\,000\,000\). Todo encontro positivo tem \(B\ge4\), pois o menor prefixo primo vale 2 e \(C(1)=1\). Em todas as células desde \(B\), temos \(P(b)>b/2+1/8\) pelo postulado de Bertrand e pela contribuição de 2. Logo \(2C(b)+1/4<b^2\) e \(A_1>A_2\). Ponha \(f\) igual à fração do intervalo em postos abaixo da massa \(C(B_0)\). Integre a desigualdade \(A_1>\|(A_2,\sqrt c\,\mathbf 1_{y\ge C(B_0)})\|_2\), usando a cota anterior na parte alta e \(A_1>A_2\) na parte baixa. A desigualdade triangular dá \((W/K)^2>(J/K)^2+(1-f)^2c\).

Para limitar \(f\), a massa \(C(B_0)\) é atingida antes de \(7B_0\), pois \(2P(7B_0)/B_0^2>49/\log(7B_0)>49/35>1+1/B_0\). O número de postos primos até \(7B_0\) é menor que \(1.1\cdot10^{13}\), por \(\pi(x)<(26/25)x/\log x\) para \(x=7B_0\). Ponha \(l'=\log B'\). Como \(p'>B'\) e \(\pi(p')>p'/\log p'\), quando \(f>0\) o total de postos no intervalo é maior que \(B'/l'-1.1\cdot10^{13}\). Para \(B'\ge10^{18}\), segue \(f<1.2\cdot10^{13}l'/B'<0.01(\log l')/l'\), pois \(l'^2/(e^{l'}\log l')\) decresce e na altura inicial \(41<l'<42\), \(\log l'>3\). Portanto, escrevendo \(s=\log l'/l'\), temos \((1-f)^2c\ge c-2fc>1+0.4s\), pois \(s<4/41\) e \(c=1+0.45s<1.1\). Isto dá (2b). [Dusart, Teorema 6.9 e cota (6.7)](https://arxiv.org/pdf/1002.0442#page=9)

## Funções suaves e média dos logaritmos

Ponha \(I(x)=\int_2^x t\,dt/\log t\). Para \(a\) grande, tome \(b_0(e^a)\) como a solução grande de \(T(b_0)-I(b_0)=I(e^a)\). Defina

\[
 S(a)=\frac{e^a}{\sqrt{2I(e^a)}},\quad R(a)=\frac{e^a}{b_0(e^a)},\quad U_\pm(a)=S(a)\pm R(a).
\]

Com \(a=\log q\), as estimativas do teorema dos números primos dão, para todo \(N>0\) fixo,

\[
 A_1(r)=S(a)+O_N(a^{-N}),\qquad A_2(r)=R(a)+O_N(a^{-N}). \tag{4}
\]

De fato \(0\le P(q)-y(r)\le q\) e \(0\le C(b)-y(r)\le b\), enquanto \(P(x)=I(x)+O_N(x^2/(\log x)^N)\). Primeiro resulta \(b\sim q/\sqrt a\). A inversão de \(T-I\) tem derivada de módulo \(\asymp b\) perto de \(b\) e \(b_0(q)\). As perdas em potências fixas de \(a\) são absorvidas aumentando o \(N\) da estimativa para \(P\). Nenhuma distribuição de primos num intervalo curto é usada aqui. [Axler, equações (1.2)–(1.3)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

As expansões suaves necessárias são

\[
 \begin{aligned}
 S(a)^2&=a-\tfrac12+O(a^{-1}),\\
 S(a)^2-R(a)^2&=1+\frac{\log a}{2a}+O\!\left(\frac{(\log a)^2}{a^2}\right),\\
 U_-(a)&=\frac1{2\sqrt a}+O\!\left(\frac{\log a}{a^{3/2}}\right),\\
 U_-'(a)&=-\frac1{4a^{3/2}}+O\!\left(\frac{\log a}{a^{5/2}}\right),\qquad
 U_-''(a)=O(a^{-5/2}),\qquad U_+''(a)=O(a^{-3/2}). \tag{5}
 \end{aligned}
\]

Para ver as duas primeiras, escreva \(F(a)=2e^{-2a}I(e^a)\), \(u=\log b_0(e^a)\). A equação implícita dá \(2(u-a)=\log F(a)-\log(1+e^{-u}-F(u))\), logo \(u=a-\frac12\log a+O(a^{-1})\). Integração por partes dá \(F(a)=a^{-1}+\frac12a^{-2}+O(a^{-3})\). Então \(S^2=1/F(a)\) e \(S^2-R^2=(F(u)-e^{-u})/F(a)\). As expansões têm restos diferenciáveis duas vezes com a perda de uma potência de \(a\) por derivada. Isso se vê para \(F\) pela fórmula integral \(2\int_0^{a-\log2}e^{-2z}/(a-z)\,dz\), expandindo para \(z\le a/2\) e estimando exponencialmente a cauda e os termos de fronteira. Para \(u\), diferenciar a equação implícita dá \(u'=1-1/(2a)+O(a^{-2})\) e \(u''=1/(2a^2)+O(a^{-3})\). Diferenciar \(S=F^{-1/2}\) e \(R=e^{a-u}\) dá \(U_+'=O(a^{-1/2})\), \(U_+''=O(a^{-3/2})\). A expressão \(U_-=(S^2-R^2)/(S+R)\) dá as cotas restantes. [Derivação das taxas suaves](../../ThreeWayCurvatureBound.md)

Cada célula prima tem exatamente comprimento um no intervalo de integração de (3). A distribuição de \(a\) é, portanto, a dos logaritmos dos primos em \((p,p']\) com pesos iguais. Ponha \(\mu=\overline{L-a}\), \(a_*=L-\mu\). Ao omitir os primos até \(p\), a média de qualquer função crescente de \(L-a\) só pode diminuir. Para todos os primos até \(p'\), a média de \(L-a\) é \(L-\vartheta(p')/\pi(p')=1+O(L^{-1})\), pela expansão da contagem e \(\vartheta(p')=p'(1+O(L^{-2}))\). Para \(0\le z\le L/2\) a proporção com \(L-a\ge z\) é \(O(e^{-z})\), por \(\pi(p'e^{-z})/\pi(p')\). Para \(z>L/2\), até o limite \(z=L\), a mesma proporção é \(O(e^{-L/2})\). Integrar essas cotas dá segundo momento limitado. Em particular,

\[
 0\le\mu\le1+O(L^{-1}),\qquad \overline{(a-a_*)^2}=O(1),\qquad
 \mathop{\rm Prob}(a<L/2)=O(e^{-L/2}). \tag{6}
\]

Taylor em \(a_*\) cancela o termo linear na média. Em \(a\ge L/2\), os limites das segundas derivadas em (5) controlam o termo quadrático. Na cauda \(a<L/2\), as taxas reais e as funções e os termos lineares na expansão são \(O(1+\sqrt L)\), pelo teorema dos números primos e pelos poucos postos pequenos. Assim a contribuição da cauda é exponencialmente pequena, inclusive se as funções suaves forem estendidas de maneira limitada para logaritmos pequenos. De (3)–(6) segue

\[
 \frac nk=U_-(a_*)+O(L^{-5/2}),\qquad
 \frac{w+j}{k}=U_+(a_*)+O(L^{-3/2}). \tag{7}
\]

O produto das duas equações de (7) tem erro \(O(L^{-2})\), pois \(U_-=O(L^{-1/2})\), \(U_+=O(L^{1/2})\). Usando (5), \(a_*=L+O(1)\) e \(k^2/n^2=4L+O(\log L)\), obtemos (1).

## Janelas, distância e ponto inicial fixo

Para \(n\) fixo, o erro absoluto na segunda relação de (1) é \(O_n((\log k)^2/k^2)\). Quando \(k'>k\) são inteiros grandes, a diferença dos termos principais é ao menos \(4n^2\log(1+1/k)\), que domina a soma dos erros. Logo \(E\) cresce estritamente entre valores distintos de \(k\), e para o mesmo \(k\) há no máximo um \(E\) inteiro. Esse inteiro fixa \(j=(E+k^2-n^2)/(2n)\) e \(w=j+n\). A cota para o número de direções vem de \(E=O_n(1+\log\log X)\). Os casos com \(p'\) limitado só acrescentam uma constante. Pela primeira expressão de (1) para \(E\), dois \(E\)'s distintos ordenam da mesma forma as alturas suficientemente grandes e impõem \(\log\log p'_2-\log\log p'_1\ge1/(2n^2)-o_n(1)\). Quando \(k^2\) tem o mesmo resíduo módulo \(2n\), a congruência \(E\equiv n^2-k^2\pmod{2n}\) melhora a separação para \(1/n-o_n(1)\).

Para explicitar a janela de um \(k\), seja \(v_{k,n}\) a solução grande de \(U_-(v_{k,n})=n/k\). Ela existe e é única pela positividade, convergência a zero e derivada estritamente negativa em (5). De (7) e (5), primeiro \(v_{k,n}\sim L\), depois \(|v_{k,n}-a_*|\ll L^{-1}\) pelo teorema do valor médio. Então

\[
 v_{k,n}-O(v_{k,n}^{-1})\le \log p'\le v_{k,n}+1+O(v_{k,n}^{-1}). \tag{8}
\]

Para obter uma janela que também leva em conta a posição de \(p\), ponha \(\delta=\log(p'/p)\) e \(\phi(z)=1-z/(e^z-1)\) para \(z>0\), com \(\phi(0)=0\). Vale uniformemente

\[
 \mu=\phi(\delta)+O(L^{-1}),\qquad
 \log p'-\phi\big(\log(p'/p)\big)=v_{k,n}+O(v_{k,n}^{-1}). \tag{9}
\]

Quando \(\delta\le1/L\), ambas as médias estão entre \(0\) e \(\delta\). Caso contrário, a contagem dos primos e a soma de \(\log(p'/q)\) são dadas, por somação parcial, pelos dois integrais \(p'\int_0^\delta s^r e^{-s}(L-s)^{-1}ds\), para \(r=0,1\), com erro \(O_A(p'L^{-A})\) para qualquer \(A\) fixo. Pode-se primeiro truncar \(s\) em \(L/2\), pois tanto as somas quanto os integrais restantes são \(O(p' L e^{-L/2})\). No trecho restante o resto do teorema dos números primos é uniforme, e o termo de fronteira do primeiro momento é limitado por \(O_A(p'\delta e^{-\delta}L^{-A})\) se \(\delta\le L/2\). Substituir \((L-s)^{-1}\) por \(1/L\) nos integrais truncados dá erro \(O(p'(1-e^{-\delta})/L^2)\) em cada um, pois os primeiros dois momentos da exponencial truncada são limitados. Como \(1-e^{-\delta}\gg1/L\), dividir os dois integrais principais dá \(\int_0^\delta s e^{-s}ds/\int_0^\delta e^{-s}ds=\phi(\delta)\), com erro \(O(L^{-1})\). Isto prova (9).

Para um valor conhecido de \(p\), (9) localiza \(\log p'\) num intervalo de comprimento \(O(v_{k,n}^{-1})\), mesmo quando \(p\) varia. Com efeito, a função \(L\mapsto L-\phi(L-\log p)\) tem derivada entre \(1/2\) e \(1\). Para verificar \(\phi'(z)\le1/2\) basta usar \(e^z-e^{-z}\ge2z\), e \(\phi'(z)\ge0\) segue de \((z-1)e^z+1\ge0\). Quando \(p\) é fixo e \(p'\) cresce, a janela em (9) é \(\log p'=v_{k,n}+1+O_p(v_{k,n}^{-1})\).

Para um ponto inicial fixo vale ainda a unicidade por direção. Com \(r_0=\pi(p)\), defina

\[
 H(r)=\frac{[\tau(y(r))-\mathfrak j(y(r))]-[\tau(y(r_0))-\mathfrak j(y(r_0))]}{r-r_0}.
\]

Para todo \(r\) grande, dentro da célula cujo primo ativo é \(x=e^L\), a fórmula da média continua válida, com a última célula de peso entre zero e um. A retirada de uma fração dessa célula e dos \(\pi(p)\) primeiros primos altera a média completa em \(O_p(L^2/x)\) e preserva as cotas dos momentos em (6), já que o total dos pesos é \(\asymp x/L\). Assim \(H(r)=U_-(L-\mu)+O(L^{-5/2})\) com \(\mu=1+O_p(L^{-1})\). Quase em toda parte,

\[
 (r-r_0)H'(r)=A_1(r)-A_2(r)-H(r)
 =U_-(L)-U_-(L-\mu)+O(L^{-5/2})<0
\]

para \(r\) suficientemente grande, por (5). A continuidade atravessa todas as transições. Logo \(H\) estritamente decrescente admite a inclinação \(n/k\) no máximo uma vez nessa faixa. Em particular a cota de direções limita o número dos encontros medidos a partir de 28 com esse \(n\).

Finalmente \(K=(2+o(1))D\sqrt L\) por (1), e as médias de (3) são ambas \((1+o(1))\sqrt L\). Isso dá as duas primeiras cotas de (2). Para \(H_0=p'-p\), o limite de Brun–Titchmarsh em módulo 1 dá \(K\le2H_0/\log H_0\), enquanto \(H_0\ge K\). Daí \(\log H_0\ge\frac12\log L+O(1)\) e segue a última cota de (2). [Montgomery–Vaughan, Teorema 2](https://doi.org/10.1112/S0025579300004708)

Como crivo sem fixar um único excesso, no intervalo \(V\le\log\log p'\le V+1\), todo par com \(n\le N\) exige que \(\log\log p'\) esteja a distância \(O(V^2e^{-V})\) de alguma fração \(E/(2n^2)\), por (1). A união dessas janelas tem comprimento \(O(N^3V^2e^{-V})\) nessa escala, pois há \(O(n^2)\) centros por \(n\). Por exemplo, um conjunto de medida \(1-o(1)\) nessa escala exclui todos os excessos primitivos \(n\le e^{V/3}/V\). Um encontro isolado acima de 28 ainda pode cair em uma janela admissível ou ter excesso primitivo maior.
