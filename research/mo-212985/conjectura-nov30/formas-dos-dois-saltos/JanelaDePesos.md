# Uma janela curta de pesos futuros

Seja \(Y=T(t)=C(B)\) um encontro inferior, com \(L=\log B>31.4\). Escreva \(p\) para o primeiro primo com \(P(p)\ge Y\), e ponha

\[
 E=P(p)-Y,\quad U=P(B),\quad w=\log p,\quad
 A=8P(p)+1,\quad D=A+8U.
\]

Sejam \(s_1<s_2<\cdots\) os primos imediatamente posteriores a \(p=s_0\) e \(Q_j=P(s_j)-P(p)=\sum_{i=1}^j s_i\). Em uma orientação fixa, a forma do peso \(Q_j\) pede

\[
 Q_j A+pD=Q_j a_j^2+p b_j^2 .
\]

A orientação oposta troca \(A,D\). Se \(E>0\), no máximo \(\lceil H/2\rceil\) dos primeiros \(H=\lfloor w/8\rfloor\) pesos têm uma representação em ímpares positivos, em cada orientação. Para \(w\ge100\), vale a mesma cota sem hipótese de paridade, com \(H=\lfloor w/32\rfloor\). Se \(E=0\), todos os pesos têm a representação pelas raízes centrais, em ambas as orientações. [Definição das formas e rigidez para dois pesos](DoisPesos.md)

## Cotas para os dois coeficientes

Na faixa \(L>31.4\), usam-se \(2P(z)/z^2<1.02/\log z\) para \(z\ge B\), \(t>0.98B\), \(B-t<0.52B/L\) e \(5B<p<1.05B\sqrt L\). Essas cotas valem para o cruzamento canônico, inclusive com excesso positivo. Como \(2Y/B^2>1-1.02/L\) e \(P(p)\ge Y\), também temos

\[
 \frac{p^2}{B^2 w}>\frac{1-1.02/L}{1.02}>0.97^2.
\]

Segue que \(0<A\le D\) e

\[
 \frac{wD}{p^2}
   <4.08+\frac{4.08}{0.97^2 L}+\frac{w}{p^2}
   <4.08+\frac{4.08}{0.97^2\cdot31.4}+0.001<4.23.
\]

Para \(w/p^2<0.001\), basta \(e^{2w}>(2w)^3/6\) e \(w>31.4\). [Cotas para as somas e os cortes canônicos](../divisores-nos-centros/DoisDivisoresNaTravessia.md) · [Axler, teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

## Os restos dos primeiros pesos

O Corolário 5.5 de Dusart, na versão publicada de 2018, fornece um primo em \((z,z(1+1/(5000\log^2 z))]\) para todo \(z\ge468\,991\,632\). Isso implica a cota mais fraca com \(25\) no lugar de \(5000\) que usamos abaixo. O enunciado da Proposição 6.8 da versão de 2010 dá essa cota fraca desde \(396\,738\), mas aqui todos os argumentos já excedem \(e^{31.4}\). [Dusart, versão publicada, Corolário 5.5](https://doi.org/10.1007/s11139-016-9839-4) · [Versão de 2010, Proposição 6.8](https://arxiv.org/pdf/1002.0442#page=8)

Para \(0\le j\le H\le w/8\), provamos por indução que \(s_j-p\le 2jp/(25w^2)\). No passo de \(j-1\) para \(j\), o limite indutivo dá \(p\le s_{j-1}<2p\), pois \(2H/(25w^2)\le1/(100w)\). A cota do intervalo primo com \(z=s_{j-1}\) dá

\[
  s_j-s_{j-1}\le \frac{s_{j-1}}{25(\log s_{j-1})^2}
      \le\frac{2p}{25w^2}.
\]

Logo, para \(1\le j\le H\),

\[
 0<Q_j-jp\le\frac{p\,j(j+1)}{25w^2}
     \le\frac{p}{200}\left(\frac18+\frac1w\right)<p.
\]

Assim todo \(Q_j\) na janela é invertível módulo \(p\), e \(Q_j/p<j+1\).

## Dois pesos adjacentes

Para qualquer representação e qualquer das orientações, as cotas anteriores dão

\[
 a_j^2<\frac{8.46 p^2}{w},\qquad
 b_j^2<\frac{4.23(2+j)p^2}{w}.
\]

Quando \(H\le w/8\), ambas são menores que \(p^2\), pois \(8.46/31.4<1\) e \(4.23(1/8+2/31.4)<1\). Se os pesos \(Q_j,Q_{j+1}\) têm representações em ímpares positivos, aplique a rigidez dos dois pesos com \(Q=Q_j\) e \(r=s_{j+1}>p\), pois \(Q_{j+1}=Q_j+r\). Resulta \(A=a_j^2\) e \(D=b_j^2\) na primeira orientação, com a troca correspondente na outra. [Teorema formal em Lean](TwoWeights.lean)

Se \(w\ge100\) e \(H\le w/32\), as duas cotas são menores que \(p^2/4\), pois \(8.46/100<1/4\) e \(4.23(1/32+2/100)<1/4\). Podemos então tomar os valores absolutos de quaisquer coordenadas inteiras. Dois números em \([0,\ell/2)\) com quadrados congruentes módulo um primo \(\ell\) são iguais. De fato, \(\ell\) divide a diferença ou a soma, a primeira tem módulo menor que \(\ell\) e a segunda está em \([0,\ell)\). O cancelamento primeiro em \(p\) e depois em \(r\) funciona, portanto, sem usar paridade. Para apenas os dois primeiros pesos, a cota mais precisa \(Q_2/p\le2+6/(25w^2)\) dá \(b_j^2<4.23(3+6/(25w^2))p^2/w\). Para \(w\ge51\), temos \(4.23(3+6/(25\cdot51^2))/51<1/4\) e \(8.46/51<1/4\), logo os mesmos limites valem sem paridade.

Os dois quadrados centrais forçam \(E=0\) nesta faixa. Para ver isso, ponha \(x=2t+1,\ y=2B+1\), de modo que \(A=x^2+8E,\ D=y^2+8E\). Se \(E>0\), suas raízes positivas, necessariamente ímpares, teriam a forma \(x+2k,\ y+2l\) com \(k>l\ge1\) e \(k(x+k)=l(y+l)=2E\). Então

\[
 l(y-x)=(k-l)(x+k+l)\ge x.
\]

Usando \(x>1.96B\) e \(y-x<1.04B/L\), obtemos \(l>(1.96/1.04)L\). Por outro lado, \(0\le E<p\) e \(y>2B\) dão \(l<2p/y<1.05\sqrt L\), o que é incompatível com \(L>31.4\). Para \(E>0\), portanto, os índices que passam não contêm dois consecutivos, e a contagem fica limitada por \(\lceil H/2\rceil\).

Para pesos separados por dois índices, o cancelamento em \(p\) ainda força a mesma primeira coordenada na versão correspondente. Como \(Q_{j+2}-Q_j=s_{j+1}+s_{j+2}\) é coprimo a \(p\), essa soma de dois primos consecutivos divide \(b_{j+2}^2-b_j^2\). A soma pode ser composta e esse argumento não fornece um fator primo grande o bastante para repetir a unicidade das raízes. Para um intervalo maior, o divisor é a soma de todo o bloco de primos intermediários.
