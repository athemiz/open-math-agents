# Determinantes de dois prefixos vizinhos do corte superior

Seja \(S_j=P(p_j)\), a soma dos primos até o \(j\)-ésimo primo. Num encontro inferior genuíno \(Y=C(B)=T(t)\), escreva \(U=P(B)\). Para testar se \(S_j=Y\) no primeiro primo \(p_j\) com \(S_j\ge Y\), pode-se usar apenas os resíduos de **dois prefixos externos**, a ordem de seus postos e a distância entre seus primos. A regra vale em qualquer altura e usa qualquer produto de módulos dos fatores de \(Y,U,T(B),2t+1,2B+1\). [Problema original](https://mathoverflow.net/questions/212985) · [Famílias de fatores já usadas](../duas-fatoracoes-reais/ResiduosDosDoisCortes.md)

Com os dois vizinhos imediatos, a regra exclui os 19 encontros inferiores catalogados além de 1 e 28. Cada certificado usa um módulo livre de quadrados no máximo 115. Em 28 a condição necessária passa. A avaliação de \(S_j\) e os valores dos primos dentro da janela não entram no teste. [Auditoria](audit.json)

## Teste exato no centro

Escolha \(i<j<k\), com \(p_i>2\), e ponha

\[
r=j-i,\qquad s=k-j,\qquad g=\gcd(r,s),\qquad W=p_k-p_i.
\]

As médias das parcelas reais em \((p_i,p_j]\) e \((p_j,p_k]\) são \(\mu_1=(S_j-S_i)/r\), \(\mu_2=(S_k-S_j)/s\). Como os primos são ímpares e distintos, \(\mu_1\le p_j-r+1\), \(\mu_2\ge p_j+s+1\), \(\mu_1\ge p_i+r+1\) e \(\mu_2\le p_k-s+1\). Segue que o inteiro

\[
D=\frac{rS_k+sS_i-(r+s)S_j}{g}
=\frac{rs}{g}(\mu_2-\mu_1)
\]

é par e pertence a

\[
\mathcal I=\left[\frac{rs}{g}(r+s),\ \frac{rs}{g}(W-r-s)\right]. \tag{1}
\]

A paridade vem de \((S_j-S_i)\equiv r\) e \((S_k-S_j)\equiv s\pmod2\), usando os coeficientes inteiros \(r/g,s/g\). Para qualquer \(Q\ge2\), se \(S_j\equiv Y\pmod Q\), então

\[
D\equiv \frac rg S_k+\frac sg S_i-\frac{r+s}{g}Y\pmod Q. \tag{2}
\]

Portanto a ausência de um único representante par da classe (2) em (1) exclui \(S_j\equiv Y\pmod Q\) e, em particular, a igualdade. É suficiente conhecer \(S_i,S_k\) módulo \(Q\). A classe pode ser obtida por CRT a partir de fatores coprimos de \(Q\). Ao contrário da propagação por um único vizinho, este teste não requer a soma ou os valores das parcelas interiores.

Por exemplo, o alvo \(435=C(34)=T(29)\) tem vizinhos primos 53 e 61 com somas 381 e 501. O módulo 7 divide \(T(34)\). A classe (2) é \(5\bmod 7\), enquanto (1) é \([2,6]\). O menor representante par positivo da classe é 12. No maior corte auditado, \(B=19\,124\,668\,901\,030\), os vizinhos excluem o alvo módulo 13, pois o menor representante par positivo é 26 e o intervalo é \([2,12]\).

## Quantos prefixos podem compartilhar uma classe

Considere \(N\) postos primos consecutivos, com todos os primos ímpares e distância \(W\) entre o primeiro e o último. Uma classe qualquer módulo \(Q\) é assumida por, no máximo,

\[
2+\left(\frac{W(N-1)^2}{2Q}\right)^{1/3} \tag{3}
\]

das massas absolutas \(S_j\bmod Q\). Tome os \(M\ge3\) postos encontrados, as \(M-1\) distâncias positivas em postos \(h_a\) entre eles e as médias crescentes \(\mu_a\) das parcelas de cada segmento. Cada soma de segmento é múltipla de \(Q\). Aplicando (1)–(2) a três postos sucessivos, a diferença entre duas médias sucessivas é pelo menos \(2Q/(h_a h_{a+1})\). De fato, se \(Q\) é ímpar, o determinante é um múltiplo par positivo de \(Q\). Se \(Q\) é par, os dois lags têm de ser pares, de modo que o seu máximo divisor comum é ao menos 2. O determinante reduzido é um múltiplo positivo de \(Q\), e a diferença das médias ganha o fator 2 pelo máximo divisor comum.

Como \(\sum_a h_a\le N-1\), a desigualdade aritmético-geométrica e a convexidade de \(x^{-2}\) dão

\[
W\ \ge\ 2Q\sum_{a=1}^{M-2}\frac1{h_a h_{a+1}}
\ \ge\ \frac{2Q(M-2)^3}{(N-1)^2}.
\]

Esta é (3). Para apenas três postos, uma versão direta é \(rs(W-r-s)\ge2Q\). Em particular, se dois prefixos externos dão o próprio resíduo estrutural \(Y\bmod Q\) e \(rs(W-r-s)<2Q\), o pivô entre eles é excluído. Isso permite testar um só encontro, sem supor a existência de um segundo encontro inferior.

Em qualquer janela de \(N\) postos cujo span é \(W\), quando \(Q>W(N-1)^2/8\), nenhuma classe pode ocorrer três vezes. Isso usa \(rs\le(N-1)^2/4\). Para cada \(\varepsilon>0\) pequena e qualquer corte primo suficientemente grande \(p\), a afirmação vale na vizinhança de \(\lfloor p^{13/60-\varepsilon}\rfloor\) postos de cada lado para todo \(Q\ge p\). Com efeito, Corolário 1.3 de Guth–Maynard fornece mais que esse número de primos de cada lado a distância \(p^{17/30+\varepsilon}\), aplicando o corolário com \(\varepsilon/2\). Então \(W(N-1)^2=O(p^{1-\varepsilon})\). A conclusão se aplica ao produto estrutural sempre que ele alcança \(p\). [Guth–Maynard, Corolário 1.3](https://arxiv.org/html/2405.20552v1#S1)

## Módulos e classes que mudam de uma célula inferior para outra

Considere \(N\) postos de uma oitava \([H,2H]\). Em cada um de \(J+1\) intervalos disjuntos de postos consecutivos, fixe um rótulo \((Q_a,R_a)\) com \(Q_a\ge Q_{\min}\). Os módulos e os resíduos podem depender de quaisquer dados genuínos do corte inferior. Pela soma de (3) e Hölder, o número dos postos rotulados com \(S_j\equiv R_a\bmod Q_a\) é no máximo

\[
2(J+1)+\left(\frac{H N^2}{2Q_{\min}}\right)^{1/3}. \tag{4}
\]

Usam-se apenas \(\sum_a W_a\le H\) e \(\sum_a N_a\le N\). Em particular, com \(N\asymp H/\log H\), o segundo termo dividido por \(N\) é \(O((\log H/Q_{\min})^{1/3})\), uniforme nos produtos e nas classes escolhidas.

Há uma aplicação com o alvo inferior exato, sem atribuir rótulo a falsos encontros. Em coordenada triangular real \(z\), seja \(B(z)\) o primeiro corte não primo com \(C(B(z))\ge T(z)\), e escreva

\[
U(z)=P(B(z)),\qquad b(z)=T^{-1}(T(z)+U(z)),\qquad d(z)=\lceil b(z)-z\rceil.
\]

Fora dos pontos de transição, cada intervalo em que \(U,d\) são constantes contém no máximo um encontro inferior inteiro, pois

\[
C(t+d)-T(t)=dt+T(d)-U.
\]

Rotule somente as células que contêm tal encontro. Em cada célula rotulada, o alvo \(R_a=T(t)\) e qualquer produto estrutural \(Q_a\) do encontro genuíno são constantes. Nos postos com \(T^{-1}(S_j)\) dentro dessa célula, (4) conta todos os prefixos na classe do alvo genuíno daquela célula. Podem-se omitir as células em que \(Q_a<Q_{\min}\). Os pontos de transição, e as janelas superiores que atravessam uma dessas transições, são no máximo \(O(N/\sqrt{\log H})\). Isso decorre de \(B(z)\asymp H/\sqrt{\log H}\), das \(O(H/(\log H)^{3/2})\) mudanças de \(U\) e do fato de \(d\) subir no máximo um nível por troca de \(U\) e ter variação líquida \(O(H/(\log H)^{3/2})\). As fases e o tratamento dos extremos são os mesmos dos cortes canônicos. [Células inferiores e número de mudanças](../corridas-canonicas/CanonicalResiduePairs.md)

A parcela \(2(J+1)\) de (4) pode acomodar um posto central por célula genuína. A cota restringe a concentração dos resíduos em blocos, e o teste de dois vizinhos depende de seus resíduos observados. Continua aberta a exclusão de todos os centros genuínos acima da fronteira.

## Auditoria

O verificador usa a lista arquivada de somas já calculadas nos dois primos adjacentes a cada cruzamento. No próprio teste só utiliza os dois primos externos e os resíduos das duas somas. Busca produtos livres de quadrados de primos até 2.000 entre os cinco fatores estruturais. Em um crivo independente até 5.000, verifica a paridade e os limites de 5.952 determinantes e as cotas de concentração de 288 pares de janela e módulo. A origem das somas arquivadas é a verificação prévia por Deléglise–Rivat, com conferências Lagarias–Miller–Odlyzko. [Somas arquivadas](../duas-fatoracoes-reais/transported_witnesses.json) · [Verificador](check_residuos.js)

    node work/conjectura-nov29/residuos-soma-superior/check_residuos.js
