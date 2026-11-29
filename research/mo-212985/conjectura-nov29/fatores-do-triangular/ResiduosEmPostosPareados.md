# Fatores de \(t\) e \(t+1\) nos prefixos vizinhos pareados

Escreva \(P(x)\) e \(C(x)\) para as somas dos primos e dos inteiros positivos não primos, e \(T(t)=t(t+1)/2\). Comece com um encontro inferior genuíno \(Y=T(t)=C(B)\), e tome o primeiro primo \(p\) com \(P(p)\ge Y\). Sejam \(i=\pi(p)\) e \(j=B-\pi(B)\). Use \(p_r\) e \(b_r\) para o primo e o não primo nos respectivos postos \(i+r\) e \(j+r\). Assim \(p_0=p,\ b_0=B\). Ponha

\[
 D_r=P(p_r)-C(b_r),\qquad E=D_0=P(p)-Y,\qquad x_r=p_r-b_r .
\]

Os testes abaixo valem para um único encontro, sem condição sobre os fatores das duas massas. Use postos que existam, com primos ímpares e não primos pelo menos 4 nas parcelas. Então \(x_r\) é não decrescente, pois primos ímpares sucessivos distam pelo menos dois e não primos sucessivos distam no máximo dois. Nos altos encontros sob consideração \(p>B\).

## Separação dos dois fatores em blocos genuínos

Escolha \(r,s\ge1\) e sejam \(d_0\mid\gcd(t,D_s)\), \(d_1\mid\gcd(t+1,D_{-r})\). Ponha \(c_0=t/d_0,\ c_1=(t+1)/d_1\). Em qualquer encontro triplo, as médias

\[
 \mu_-=\frac1r\sum_{\ell=1-r}^{0}x_\ell,\qquad
 \mu_+=\frac1s\sum_{\ell=1}^{s}x_\ell
\]

satisfazem a restrição

\[
 \boxed{\quad
 d_0d_1\mid \Delta,\qquad
 0<\Delta=rs\big((t+1)\mu_+-t\mu_-\big)
 \le rs\big[p_s+t(p_s-p_{1-r})\big].\quad}                         \tag{1}
\]

Em particular, no vizinho imediato de cada lado, em **todo eventual segundo encontro** vale

\[
                       c_0c_1>24(\log p)^{3/2}>4142.             \tag{2}
\]

Assim, dois resíduos zero nos fatores \(t,t+1\) nessa ordem, com produto dos cofatores no máximo 4142, excluem um segundo encontro. Os resíduos são os das diferenças de dois prefixos reais no mesmo deslocamento de posto. São admissíveis os fatores completos de \(t,t+1\), inclusive a parte diádica. [Comparações anteriores usando somente vizinhos da soma prima](../alvo-primitivo/NeighborFactors.md)

De fato, sejam \(A_-=r\mu_-\) e \(A_+=s\mu_+\). Temos \(D_{-r}=E-A_-\) e \(D_s=E+A_+\). A coprimalidade de \(t,t+1\) dá

\[
 d_0d_1\mid (t+1)rD_s+tsD_{-r}=\Delta+\big((t+1)r+ts\big)E .
\]

Quando \(E=0\), isso dá a divisibilidade de (1). Como \(\mu_+\ge\mu_-\) e \(\mu_+\ge p-B>0\), \(\Delta>0\). Além disso, \(\mu_+\le p_s\) e \(\mu_+-\mu_-\le x_s-x_{1-r}\le p_s-p_{1-r}\). O teste é exato para um candidato quando \(\Delta\not\equiv0\bmod d_0d_1\), inclusive se o módulo não exceder \(\Delta\). O cálculo de \(\Delta\) usa apenas as novas parcelas nos dois lados.

Para os vizinhos imediatos, escreva \(H=p-B\), \(\gamma=p_1-p\), \(\beta=b_1-B\). Então \(\Delta=H+(t+1)(\gamma-\beta)\), com \(\gamma\ge2\) e \(1\le\beta\le2\). A cobertura contínua e as cotas nos verdadeiros cortes de um segundo encontro dão \(B>47\,000\,250\,000\,000\), \(p>B\), \(t>0.9B\) e \(\ell=\log p<2L\), com \(L=\log B>31\). A cota inferior de Axler para \(P(p)\) dá \(p^2<\ell t(t+1)\), e Dusart dá \(\gamma\le p/(25\ell^2)\). Portanto

\[
 \frac{\Delta}{t(t+1)}
 <\frac{\sqrt{1+1/t}}{\ell^{3/2}}
              \left(\frac{\ell^2}{t+1}+\frac1{25}\right)
 <\frac1{24\ell^{3/2}} .
\]

Na última comparação, \(\ell^2/(t+1)<1/1000\) por \(B/L^2>47\cdot10^{12}/32^2\) e \(t>0.9B\). Aqui se usa que \(B/(\log B)^2\) cresce e que o logaritmo da fronteira é menor que 32. Também \(\sqrt{1+1/t}<1.001\). Finalmente \(4142^2<24^2\,31^3\). Isso prova (2). [Fronteira contínua](../fronte-47/README.md) · [Comparação \(p/B\) nas células reais](../ranks/ThreeRankDirections.md) · [Cotas para \(t/B\)](../area-dos-dois-cortes/README.md) · [Axler, Teorema 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf) · [Dusart, Proposição 6.8](https://arxiv.org/pdf/1002.0442#page=8)

Para \(1\le r,s\le p^{21/40-\varepsilon}\), o limite pontual de Baker–Harman–Pintz põe todos os primos dos dois blocos dentro de \([p-(1+o(1))p^{21/40},p+p^{21/40}]\). Aplique o teorema acima de \(p\) e a partir de \(p-(1+1/\log p)p^{21/40}\). Ambas as janelas contêm mais que o número pedido de parcelas. Como \(t\sim p/\sqrt{\log p}\), (1) implica

\[
                  rs\,c_0c_1\ge (1/2-o(1))p^{19/40}/\sqrt{\log p}.
\]

Em particular, com cofatores limitados, dois rótulos nessa ordem e lags \(O(p^{19/80-\varepsilon})\) são incompatíveis com um encontro suficientemente alto. [Baker–Harman–Pintz, cota final na p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

## A ordem oposta e as lacunas dos quatro vizinhos

Na ordem oposta dos vizinhos imediatos, tome \(d_0\mid\gcd(t,D_{-1})\) e \(d_1\mid\gcd(t+1,D_1)\). No encontro exato, \(d_0d_1\mid t(\gamma-\beta)-H\). Se esse módulo exceder \(|t(\gamma-\beta)-H|\), as duas identidades exigidas são

\[
 p=B+t(\gamma-\beta),\qquad p_1=b_1+(t+1)(\gamma-\beta).
\]

Por primalidade dos dois termos do lado esquerdo, \(\gcd(B,t)=\gcd(b_1,t+1)=1\), pois os fatores comuns são menores que os respectivos primos. Pelas paridades, também é necessário que \(\beta=1\) e que \(B,t\) tenham paridades opostas. De fato, \(\beta=2\) exige \(B\) par e faz \(\gamma-\beta\) par, tornando \(p\) par. Para \(\beta=1\), \(\gamma-\beta\) é ímpar e a primeira identidade exige \(B+t\) ímpar.

Um segundo teste usa dois resíduos de cada lado. Sejam

\[
 d_-\mid\gcd(t,D_{-1},D_{-2}),\quad
 d_+\mid\gcd(t+1,D_1,D_2),\quad
 \Delta_- = x_0-x_{-1},\quad \Delta_+=x_2-x_1 .
\]

Se \(B>6\), as condições \(d_->\Delta_-\) e \(d_+>\Delta_+\) juntas excluem um encontro triplo. De fato, em \(E=0\) as segundas diferenças \(D_{-2}-2D_{-1}=\Delta_-\) e \(D_2-2D_1=\Delta_+\) seriam múltiplas dos respectivos divisores. Como são não negativas, as duas teriam de ser zero. Cada igualdade força uma lacuna prima de tamanho dois e uma lacuna não prima igualmente de tamanho dois. A lacuna anterior a \(B\) força \(B-1\) primo e \(B\) par. A lacuna imediatamente depois de \(b_1\) força \(b_1+1\) primo e \(b_1\) par. Como \(b_1-B\le2\), segue \(b_1=B+2\) e \(B+1\) primo. Isso faria de \(B-1,B+1,B+3\) três primos maiores que 3, embora um seja múltiplo de 3.

## Postos racionais nos alvos \(T(t-1)\) e \(T(t+1)\)

Interpole os prefixos linearmente nos respectivos postos. Nos alvos \(T(t-1)=Y-t\) e \(T(t+1)=Y+t+1\), as distâncias dos postos inferiores ao posto central \(j\) são exatamente \(t/B\) e \((t+1)/b_1\). De fato, \(t<B\), \(t+1\le b_1\) e as parcelas dos dois segmentos que tocam \(Y\) são \(B,b_1\). Em um encontro triplo, as distâncias dos postos superiores a \(i\) são analogamente \(t/p\) e \((t+1)/p_1\). Os denominadores superiores são os próprios primos, pois \(p>t,\ p_1>t+1\).

Para os denominadores inferiores reduzidos \(m_-,m_+\), vale

\[
 m_-m_+\ge \frac{Bb_1}{|B-\beta t|}\qquad(B\ne\beta t).            \tag{3}
\]

Com efeito, a diferença das duas frações é \((B-\beta t)/(Bb_1)\). Mais precisamente, \(\gcd(t,B)\gcd(t+1,b_1)\) divide \(B-\beta t\), porque os dois divisores são coprimos e cada um divide o numerador. Num encontro alto, \(B-\beta t\ne0\). Se \(\beta=1\), o produto dos denominadores é pelo menos \(B(B+1)/(B-t)\sim2B\log B\). Se \(\beta=2\), é pelo menos \(B(B+2)/(2t-B)>B\). Assim os dois postos racionais inferiores não podem ambos ter denominadores menores que \(\sqrt B\). No primeiro caso a restrição é maior por um fator logarítmico no produto. Isso usa os segmentos imediatamente adjacentes ao mesmo alvo inferior.

## Fatores partilhados com as duas somas completas no salto de \(p\)

No encontro triplo, \(P(p_0)=Y\) e \(P(p_{-1})=Y-p\), enquanto o prefixo não primo \(C(p)\) vale também em \(p-1\). Portanto as duas somas completas do salto são

\[
 T(p)=Y+C(p),\qquad T(p-1)=Y-p+C(p).
\]

Sejam \(d_0\mid t,\ d_1\mid t+1\), e suponha que, para cada \(i\), \(d_i\) divida \(p-1\) ou \(p+1\). Para divisores ímpares isso equivale a partilhar cada \(d_i\) com a soma completa \(T(p-1)\) ou \(T(p)\), respectivamente. Basta notar que \(d_i<p\) e que \(p\) é primo. Em qualquer segundo encontro, \(p>2t+1\) pelas cotas \(p>0.97B\sqrt{\log p}\) e \(t<B\). Logo

\[
                         d_0d_1\le p+2t+1 .                    \tag{4}
\]

Para provar (4), escreva \(p\equiv r_i\pmod{d_i}\) com \(r_i\in\{-1,1\}\). Como \(t\equiv-1\pmod{d_1}\) e \(t\equiv0\pmod{d_0}\), segue
\[
p\equiv (r_0-r_1)t+r_0 \pmod{d_0d_1}.
\]
O inteiro à direita é um dos quatro valores \(\pm1,\ \pm(2t+1)\), e a diferença positiva em relação a \(p\) é no máximo \(p+2t+1\). Isso prova a cota. Em particular, se \(d_0,d_1\) são potências de primos ímpares e \(d_0d_1>p+2t+1\), não podem ambos dividir \(p^2-1\). De fato, \(\gcd(p-1,p+1)=2\) força cada potência a caber inteira em um dos dois fatores. Assim fica excluída, por exemplo, a classe de segundos encontros com \(P(p)\) semiprimo e \(P(p)\mid p^2-1\). Para um \(Y\) semiprimo, \(t,t+1\) são um primo e duas vezes um primo, com ambas as bases ímpares na faixa aberta, e as partes ímpares dão \(d_0d_1=Y\gg p+2t+1\). A cota \(p^2<(\log p)t(t+1)\) e \(\log p<2\log B\), com \(t>0.9B\), dão essa desigualdade já a partir da fronteira. [Limites nos cortes genuínos](../ranks/ThreeRankDirections.md) · [Fatores compartilhados entre os cortes \(B,p\)](../../excesso-zero-nov29/divisores-entre-somas/SharedPrimeFactors.md)

## Controles com somas genuínas

O verificador lê as duas somas centrais já conferidas por Deléglise–Rivat e Lagarias–Miller–Odlyzko. Recriva os primos locais, encontra os não primos adjacentes por divisão e calcula as somas dos blocos com até 16 parcelas de cada lado. Conferiu 4.928 pares de blocos, dos quais 541 têm rótulos não triviais nos dois fatores. O teste de resto não nulo exclui 13 falsos cruzamentos catalogados e preserva 28. Nenhum controle satisfaz as duas desigualdades estritas do teste com os quatro vizinhos. A cota (3) foi conferida nos 20 alvos. A cota (4) passou nos 72 testes dos quatro pares de sinais nos 18 alvos com \(p>2t+1\). [Somas de entrada](../niveis-do-deficit/catalogo/catalog.json) · [Verificador](check_paired.py) · [Resultados](paired_controls.json)

Por exemplo, no maior alvo, com \(B=19\,124\,668\,901\,030\), os blocos \(r=3,s=1\) têm \(d_0=12,d_1=5\). O resto de \(\Delta\bmod60\) é 36. Em \(Y=28\), os postos inferiores adjacentes têm distâncias \(7/9,4/5\), com produto de denominadores 45, exatamente o limite em (3).

    python -B check_paired.py

Os resultados excluem encontros isolados que apresentem os padrões de resíduos demonstrados. Ainda é possível um encontro sem esses padrões.
