# Resíduos simultâneos nos dois cruzamentos canônicos

Seja \(T(t)=t(t+1)/2\), seja \(P(x)\) a soma dos primos até \(x\) e ponha \(C(b)=T(b)-P(b)\). Para cada inteiro positivo \(t\), sejam \(p=p(t)\) e \(B=B(t)\) os primeiros cortes com \(P(p)\ge T(t)\) e \(C(B)\ge T(t)\). Os excessos são \(E_P=P(p)-T(t)\) e \(E_C=C(B)-T(t)\).

**Para todo módulo inferior fixo \(M\), cada par de resíduos \((E_P\bmod 2,E_C\bmod M)\) ocorre em uma proporção positiva dos inteiros \(t\in[X,2X]\), para todo \(X\) suficientemente grande.** Quando \(8\nmid M\), o módulo superior pode ser qualquer potência de 2 fixa. Para \(M\) coprimo a 3, o módulo superior pode ser 3. Em particular, os resíduos \((0,0)\) módulo \((3,5)\) coexistem com excessos estritamente positivos nos próprios cruzamentos. O primeiro resultado já controla, por exemplo, todos os resíduos inferiores módulo 30 e o resíduo superior módulo 2. [Problema original](https://mathoverflow.net/questions/212985)

## Cota quantitativa

Sejam \(M,N\ge1\), \(N=2^a3^b\) com \(b\in\{0,1\}\), e admita uma das condições

| \(b\) | Condição |
| --- | --- |
| 0 | \(a\le 1\) ou \(v_2(M)\le 2\) |
| 1 | \(3\nmid M\), e \(a=0\) ou \(v_2(M)\le 1\) |

Fixe \(0<\alpha<\beta<1\). Ponha \(L=\log X\), \(F=\varphi(M)/M\) e \(K=\operatorname{lcm}(M,2N)\). Se \(K=o(\sqrt L)\), então para cada par de resíduos \(u\bmod N,v\bmod M\) há

\[
   \gg_{\alpha,\beta}\frac{F^2X}{K}
\]

inteiros \(t\in[X,2X]\) com \(E_P\equiv u\pmod N\), \(E_C\equiv v\pmod M\) e \(\alpha<E_P/p<\beta\). Os pontos construídos também satisfazem \(\min(E_C,B-E_C)\gg FX\) com constante absoluta. Há \(\gg F^2X/\sqrt L\) cortes primos distintos entre os pontos dessa construção. A cota vale para módulos que variam com \(X\), com constantes independentes deles.

Por exemplo, dado \(0<\varepsilon<1/2\), tome \(M\) o produto dos primos \(\ell\le (1/2-\varepsilon)\log\log X\) e \(N=2\). O teorema dos números primos dá \(K=X^{o(1)}\le L^{1/2-\varepsilon/2}\) para \(X\) grande. Escolhendo os resíduos zero, todos esses primos dividem o excesso inferior genuíno, que é positivo, e o excesso superior genuíno é positivo e par. A demonstração deixa livre uma igualdade exata que esteja isolada dos pontos construídos.

## Intervalos entre primos inferiores

Estenda \(T\) aos reais não negativos. Para \(s\in[X,2X]\) real, defina \(B(s)\) pelo mesmo cruzamento de \(T(s)\) em \(C\) e escreva

\[
 b(s)=T^{-1}(T(s)+P(B(s))),\qquad D(s)=\lceil b(s)-s\rceil.
\]

Como \(B(s)\) é não primo e \(C(B(s)-1)<T(s)\le C(B(s))\), tem-se \(B(s)-1<b(s)\le B(s)\). Em particular \(D(t)=B(t)-t\) quando \(t\) é inteiro. Nas aberturas das células, com \(U=P(B(s))\) constante,

\[
 T(b(s))-T(s)=U,
 \qquad (b(s)-s)'=\frac{s+1/2}{b(s)+1/2}-1<0.
\]

O valor de \(U\) muda apenas ao cruzar um primo inferior \(q\). O evento está em \(s(q)=T^{-1}(C(q))\). Para \(q>3\), nessa transição os limites de \(b(s)\) são \(q-1\) pela esquerda e \(q\) pela direita, pois \(q-1,q+1\) são não primos. Logo \(D\) pode subir apenas nesses eventos e o salto para cima entre os intervalos abertos é de uma unidade. Se \(q-1-s(q)\) é inteiro, a diminuição de \(b(s)-s\) nos dois lados dá o mesmo teto nos limites laterais. O valor no próprio evento pode ser ignorado. Nos demais pontos de descontinuidade, \(D\) desce uma unidade ao atingir um inteiro com \(U\) fixo. Há um número finito de eventos no intervalo.

O teorema dos números primos e a soma parcial dão \(P(x)\sim x^2/(2\log x)\) e \(C(x)\sim x^2/2\). Assim, uniformemente em \(s\in[X,2X]\), \(B(s)\sim s\), \(b(s)\sim s\), e

\[
 D(s)=\frac{2P(B(s))}{b(s)+s+1}+O(1)
      =(1+o(1))\frac{s}{2L}.
\]

Isto vale também para os limites laterais. Use os valores de \(D\) imediatamente dentro das duas pontas de \([5X/4,7X/4]\). A diferença entre o último nível e o primeiro é \((1+o(1))X/(4L)\), logo entre eles há \((1+o(1))FX/(4L)\) níveis inteiros \(d\) coprimos a \(M\). De fato, a periodicidade das classes reduzidas dá erro máximo \(O(M)\) na contagem. Temos \(M=o(\sqrt L)\) e \(F\ge 1/(1+\log_2 M)\), pois o \(i\)-ésimo fator primo distinto é pelo menos \(i+1\) e o número desses fatores é no máximo \(\log_2 M\). [Axler, equação (1.4)](https://www.numdam.org/item/10.5802/jtnb.1081.pdf#page=3)

Para cada nível \(d\) estritamente entre os níveis extremos, escolha a última subida de \(d-1\) a \(d\) antes do fim do intervalo. Cada subida escolhida ocorre em um primo inferior distinto \(q\). Depois desse evento, o nível de um intervalo aberto não pode cair abaixo de \(d\) antes do fim. Se caísse, seria necessária outra subida de \(d-1\) a \(d\) para alcançar o nível terminal. Até o próximo primo inferior, \(D\) só pode descer. Logo nesse trecho após \(s(q)\) tanto \(D=d\) quanto \(U=P(q)\) são constantes.

Seja \(H=\lfloor c FL\rfloor\), com \(c>0\) absoluto suficientemente pequeno. Para primos consecutivos \(q,q'\) com \(q\asymp X\), a diferença de massas inferiores é a soma de todos os inteiros estritamente entre eles. Portanto

\[
 s(q')-s(q)=\frac{(q'-q-1)(q'+q)}{s(q')+s(q)+1}\ge\frac{q'-q-1}{2},
\]

usando \(s(q)\le q\), \(s(q')\le q'\). O número de subidas escolhidas com \(q'-q\le H\) é \(O(H X/L^2)\), com constante absoluta. Esta é a cota superior de crivo para lacunas primas pequenas, aplicada até um múltiplo fixo de \(X\). Descarte também os eventos a distância de até \(H\) da extremidade \(7X/4\), que são \(O(H+1)\) pela separação acima. Com \(c\) pequeno, restam \(\gg FX/L\) intervalos disjuntos de comprimento \(H/3\) logo à direita de \(s(q)\), cada um com \(D=d\) coprimo a \(M\) e massa prima inferior constante. Os eventos simultâneos em que \(D\) conserva o nível também são respeitados, pois os intervalos terminam antes do próximo primo. [Goldston, Pintz e Yıldırım, Teorema 3, equação (4.1)](https://real.mtak.hu/10064/1/pintz.pdf#page=11)

Para todos os inteiros no interior desses intervalos, \(B=t+d\) e

\[
 E_C=d t+T(d)-U,\qquad 0\le E_C<B.
\]

O resíduo \(v\) é obtido por uma única classe de \(t\) módulo \(M\), e isso vale para todo \(U\) observado. Trabalhe no terço médio do intervalo. Comparar cada \(t\) ali com inteiros a distância \(\gg H\) no mesmo intervalo à esquerda e à direita dá \(E_C\gg dH\) e \(B-E_C\gg (d-1)H\), já que os dois lados têm diferenças afins de inclinações \(d\) e \(1-d\), respectivamente. Aqui \(d\asymp X/L\), de onde vem a margem \(\gg FX\).

## Ajuste no cruzamento superior

Para cada primo \(p\) escreva \(a_p=T^{-1}(P(p))\). Se \(p^-\) é seu predecessor, então \(p(t)=p\) exatamente quando \(a_{p^-}<t\le a_p\), e

\[
 a_p-a_{p^-}=\frac{2p}{a_p+a_{p^-}+1}\asymp\sqrt L.
\]

A cota vale uniformemente nos segmentos que encontram \([X,2X]\), pela assíntota de \(P\) e porque \(p\sim a_p\sqrt{\log a_p}\). Cada terço médio inferior contém \(\gg F\sqrt L\) desses segmentos superiores completos e consecutivos. Em cada segmento completo, o subconjunto com \(\alpha<(P(p)-T(t))/p<\beta\) é um intervalo de comprimento \(\asymp_{\alpha,\beta}\sqrt L\). Isso segue do teorema do valor médio, pois \(T'(s)=s+1/2\asymp X\) nessa faixa.

Fixe a classe inferior \(t\equiv\tau\pmod M\). Para o fator \(2^a\) do módulo superior, observe que

\[
 T(t')-T(t)=\frac{(t'-t)(t'+t+1)}2.
\]

Quando \(t'\equiv t\pmod2\) e \(t'\ne t\), o segundo fator é ímpar, de modo que \(v_2(T(t')-T(t))=v_2(t'-t)-1\). Se \(v_2(M)=0\), a classe inferior permite todos os índices módulo \(2^{a+1}\). Se \(v_2(M)=1\), ela permite todos os índices de uma paridade e, pelo cálculo da valoração, percorre todos os resíduos triangulares módulo \(2^a\). Quando \(v_2(M)=2\), os valores possíveis de \(T(t)\) são exatamente a classe de uma paridade módulo \(2^a\). Para \(a=1\) e qualquer \(v_2(M)\ge2\), a paridade é fixa. Assim, nos casos com restrição de paridade superior e \(b=0\), basta tomar um dos dois primos superiores consecutivos, cujas somas têm paridades opostas.

Para \(b=1\), a condição \(3\nmid M\) deixa \(t\) livre módulo 3. Os valores de \(T\) são \(0,1\) nesse módulo, e \(P(p)\) muda de resíduo a cada primo superior, pois cada parcela é maior que 3. Portanto entre dois primos consecutivos pelo menos um permite \(T(t)\equiv P(p)-u\pmod3\). Quando também há um fator \(2^a\) na linha \(b=1\), a hipótese \(v_2(M)\le1\) garante que esse fator já é solúvel em cada segmento. O teorema chinês dos restos combina as escolhas mod 3 e mod \(2^{a+1}\) com a classe inferior. Em termos das corridas reais, a quantidade que muda é \(P(p)\bmod3=\pi(p;3,1)-\pi(p;3,2)\bmod3\), incluindo a contribuição de 2. O valor inferior usa a corrida no próprio \(B\) quando \(3\mid M\). A prova usa o incremento genuíno superior e a massa prima inferior observada na mesma escolha de \(t\).

Divida os segmentos superiores completos de cada intervalo inferior em pares consecutivos. Ao menos um segmento do par permite todos os restos solicitados. Nesses segmentos existe uma classe de \(t\) módulo \(K\) que satisfaz os dois testes, pois \(2N\) é um período de \(T\) módulo \(N\). O intervalo interior escolhido tem \(\gg_{\alpha,\beta}\sqrt L/K\) inteiros dessa classe. Multiplicando pelo número de segmentos e de intervalos inferiores obtém-se a cota. Segmentos superiores completos em intervalos inferiores disjuntos usam primos distintos. Os dois excessos são estritamente positivos nos pontos contados e o resultado não fornece uma contagem de zeros exatos.

## Uma forma linear dos excessos em qualquer módulo fixo

Para todo \(M\ge2\) fixo existe \(c_M\in(0,1)\) tal que, para \(X\) suficientemente grande, há \(\gg_M X\) índices inteiros em \([c_M X,X]\) com ambos os excessos positivos e

\[
 A E_P+G E_C\equiv w\pmod M,
\]

para quaisquer inteiros \(A,G,w\) com \(\gcd(A,M)=1\). Também há \(\gg_M X/\sqrt{\log X}\) escolhas com \(E_P=O_M(t)\). Em particular pode-se fixar a soma ou a diferença dos dois excessos módulo \(M\). Igualar os dois restos por essa via permite que o resto comum dependa do índice.

Escreva \(H=X\sqrt{\log X}/2\). O teorema de Maynard dá \(\gg_M H/\log H\) inícios \(p_0\le H\) de listas de \(M\) primos consecutivos da mesma classe reduzida módulo \(M\), cada lista com diâmetro \(O(\log H)\). Descarte \(p_0<\delta_M H\), com \(\delta_M>0\) suficientemente pequena. Pelo teorema dos números primos, restam \(\gg_M X/\sqrt{\log X}\) listas. Os segmentos superiores completos dessas listas ficam em \([c_M X,X]\) para \(c_M>0\) suficientemente pequeno, pois os primeiros e últimos índices desses segmentos são assintóticos a \(p_0/\sqrt{\log p_0}\). [Maynard, Teorema 3.3](https://doi.org/10.1112/S0010437X16007296)

Nesse intervalo de índices, \(U=P(B(s))\) muda \(O_M(X/\log X)\) vezes pela contagem dos primos inferiores, e há no máximo uma subida de \(D(s)\) por mudança de \(U\). Como os níveis nas pontas são \(O_M(X/\log X)\), o número de descidas de \(D\) tem a mesma cota. Descarte as listas cujos segmentos encontram qualquer um desses pontos. Um ponto pertence a segmentos completos de no máximo dois primos e elimina no máximo \(2M\) inícios de listas. Sobram \(\gg_M X/\sqrt{\log X}\) listas com \(U,D=d\) constantes.

Em cada lista restante, fixe uma classe de \(t\bmod 2M\). Isso fixa \(T(t)\) e \(E_C=dt+T(d)-U\) módulo \(M\). As \(M\) massas primas superiores percorrem todos os resíduos módulo \(M\) pelos incrementos constantes e invertíveis. Assim um dos segmentos satisfaz a forma linear em todos os seus índices da classe escolhida. Há \(\gg_M\sqrt{\log X}\) desses índices, com um possível zero do excesso inferior pela inclinação positiva de \(E_C\) e um possível zero do superior no topo do segmento. Escolher no interior e até \(4M+1\) do topo também garante pelo menos um índice com \(E_P=O_M(t)\). Cada índice provém de no máximo \(M\) listas. Para prescrever separadamente o resto inferior \(v\), seria preciso \(\gcd(d,M)\mid v+U-T(d)\) na lista selecionada. [Compatibilidade local para os dois resíduos](../../pivot_sieve244_exact.md#what-lower-prime-free-blocks-and-upper-prime-strings-yield-for-sum-residues)

## Controles inteiros

O verificador testa 17.472 escolhas de classe inferior e de incremento invertível no ajuste dos dois segmentos superiores. Também refaz os cortes canônicos com um crivo de Eratóstenes e somas inteiras para 348.164 índices triangulares em quatro oitavas. Ele inspeciona 7.085 últimos passos ascendentes na versão amostrada em índices inteiros e confere a identidade do excesso com a soma prima congelada. No maior teste, com \(X=262.144\), todos os pares de resíduos ocorrem nos seis pares de módulos testados, mantendo \(1/4<E_P/p<3/4\), \(E_C>0\) e \(\gcd(B-t,M)=1\). No primeiro teste faltam quatro pares módulo \((16,12)\). [Verificador](check_canonical_residues.py) · [Saída integral](controls.json)

Por exemplo, em \(t=4.136\), o crivo obtém \(B=4.424\) e \(p=12.409\). A massa triangular é \(8.555.316\), as somas primas são \(P(B)=1.231.939\) e \(P(p)=8.559.360\) e os dois excessos são \(E_P=4.044\), \(E_C=845\). O superior é múltiplo de 3 e o inferior é múltiplo de 5.

```sh
python3 -B check_canonical_residues.py
```
