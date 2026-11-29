# Distribuição das somas primas por posto e por célula inferior

Seja \(S_j=P(p_j)\), a soma dos primos até o \(j\)-ésimo primo. Os resultados abaixo dizem respeito aos resíduos absolutos dessas somas. O teste determinístico para excluir um único alvo inferior com dois prefixos externos está separado. [Teste dos dois vizinhos](DeterminantesDosPrefixos.md) · [Problema original](https://mathoverflow.net/questions/212985)

## Blocos genuínos com contagem exata dos resíduos

Há constantes absolutas \(c,C>0\) tais que, para \(H\) grande e \(2\le Q\le c\log\log\log H\), há

\[
\gg\frac{H}{Q\log H\,(2Q)^{\exp(CQ)}}
\]

blocos disjuntos de \(Q\) postos primos na oitava \([H,2H]\) com duas propriedades. As \(Q\) massas \(S_j\) percorrem todos os resíduos módulo \(Q\), uma vez cada. Os \(Q\) intervalos superiores completos em coordenadas triangulares ficam na mesma célula inferior, onde \(U=P(B(t))\) e \(d=B(t)-t\) são constantes nos índices inteiros.

Na prova do Teorema 3.3 de Maynard, tome \(q=Q\), \(a=1\) e \(m=Q\), para obter \(Q+1\) primos consecutivos em \(1\bmod Q\). A equação (6.26) conta os intervalos com início \(qn\) para \(n\in[x,2x]\). Com \(x=H/Q\), o argumento de multiplicidade por primeiro primo entre (6.26) e (6.27) dá \(\gg H/(\log H\,(2Q)^{\exp(CQ)})\) inícios distintos. Os primos ficam em \([H,2H+O(\log H)]\), e descartar inícios cujas listas chegam além da segunda ponta elimina \(O(\log H+Q)\). A faixa adotada está dentro dos limites uniformes \(q\le(\log x)^{1-\epsilon}\) e \(m\le c_\epsilon\log\log x\) da prova. [Maynard, Teorema 3.3 e equações (6.26)–(6.27)](https://arxiv.org/pdf/1405.2593#page=12)

Tome os \(Q\) últimos primos de cada lista, usando o primeiro como predecessor do primeiro intervalo superior. Os intervalos são \((T^{-1}(S_{j-1}),T^{-1}(S_j)]\). Há \(O(H/(\log H)^{3/2})\) transições de \(U,d\) na faixa de \(t\) correspondente. Uma transição afeta \(O(Q)\) inícios. A perda é menor que a cota de Maynard, porque \(Q(2Q)^{\exp(CQ)}=(\log H)^{o(1)}\) para \(c\) pequeno. Uma seleção gulosa dá uma subfamília disjunta ao custo de um fator \(O(Q)\). Os \(Q\) incrementos de massa são todos 1 módulo \(Q\). [Contagem das transições inferiores](../corridas-canonicas/CanonicalResiduePairs.md)

Em cada bloco, fixe \(\tau\bmod 2Q\), além de \(0<\alpha<\beta<1\). Sob \(t\equiv\tau\bmod 2Q\), os valores de \(t,B(t)=t+d,T(t),T(B(t)),2t+1,2B(t)+1\) módulo \(Q\) são fixos. Por sua vez, \(U\) é constante como inteiro. Assim qualquer produto estrutural truncado a um divisor \(M\) de \(Q\) que dependa só desses dados permanece fixo. Uma classe prescrita de \(S_j\bmod M\) aparece em exatamente \(Q/M\) dos intervalos superiores. Cada um desses intervalos tem

\[
(\beta-\alpha+o(1))\,\frac{\sqrt{\log H}}{2Q}
\]

índices genuínos da classe \(\tau\) com \(\alpha<(S_j-T(t))/p_j<\beta\). Pelo teorema dos números primos e soma parcial, o comprimento da faixa real de \(t\) é \((\beta-\alpha+o(1))\sqrt{\log H}\), uniformemente, porque \(T'(t)\sim p_j/\sqrt{\log H}\). O erro de contagem de uma progressão no intervalo é \(O(1)\), desprezível para os módulos considerados.

Um exemplo de produto é

\[
M=\gcd\bigl(Q,T(t)\,U\,T(B(t))(2t+1)(2B(t)+1)\bigr).
\]

Ao fixar a classe \(\tau\), qualquer comparação de \(S_j\bmod M\) com um resíduo calculado desses dados inferiores é satisfeita na fração exata \(1/M\) dos intervalos superiores de cada bloco. A restrição a um encontro inferior exato selecionaria no máximo um índice por célula, pois \(C(t+d)-T(t)=dt+T(d)-U\). O equilíbrio no bloco deixa livre esse índice.

## Um critério quantitativo para equidistribuição por posto

Considere \(N\) postos primos consecutivos, todos os primos maiores que \(Q\). Associe a cada posto um divisor \(M_j\mid Q\) e um resíduo \(R_j\bmod M_j\). Permita \(J\) mudanças de rótulo. Seja \(2\le K\le N/2\), e seja \(\delta_K\) a distância de variação total entre a distribuição empírica das palavras

\[
(p_{j+1},\ldots,p_{j+K-1})\bmod Q
\]

e a distribuição de \(K-1\) unidades independentes e uniformes em \((\mathbb Z/Q\mathbb Z)^\times\). Use todos os inícios para os quais a palavra está dentro do bloco. Então

\[
\left|\frac1N\sum_j
\left(\mathbf1_{S_j\equiv R_j\bmod M_j}-\frac1{M_j}\right)\right|
\ \le\
\sqrt{(Q-1)(3/K+\delta_K)}
+O\!\left(\frac{K(J+1)}N\right). \tag{1}
\]

Para provar, substitua a média dos \(N\) indicadores centrados pela média das \(K\)-janelas, ao custo \(O(K/N)\). Fora de \(O(KJ)\) inícios, o rótulo fica constante em toda a janela. A inversão finita de Fourier limita o desvio nessa janela pelo máximo, em \(a\ne0\bmod Q\), de

\[
\left|\frac1K\sum_{h=0}^{K-1}
e\bigl(a(S_{j+h}-S_j)/Q\bigr)\right|.
\]

O quadrado de cada módulo é uma função da palavra com valores em \([0,1]\). Para a distribuição independente seu valor médio é no máximo \(3/K\). Com efeito, cada correlação de lag \(l\) é \(c_a^l\) em que
\(c_a\) é a média de \(e(au/Q)\) sobre as unidades \(u\). Se o caráter tem ordem \(D\ge3\), então \(c_a=\mu(D)/\varphi(D)\) e \(|c_a|\le1/2\). Se a ordem é 2, as parcelas alternam e a média quadrática é no máximo \(1/K^2\). A distância de variação total acrescenta no máximo \(\delta_K\). A média do máximo dos módulos é no máximo a raiz da soma das médias quadráticas, como em (1).

Para \(Q\) fixo, as frequências assintóticas conjecturadas para todas as palavras de primos consecutivos implicariam \(\delta_K\to0\) para cada \(K\) fixo. Tome primeiro \(N\to\infty\), depois \(K\to\infty\). Seguiria equidistribuição para qualquer família de rótulos com \(J=o(N)\), incluindo alvos definidos usando as células inferiores. As frequências de palavras são uma hipótese. As corridas uniformes de Maynard fornecem numerosos blocos com equilíbrio exato, mas não estabelecem as frequências necessárias em (1). [Lemke Oliver e Soundararajan, distribuição conjectural das palavras](https://pmc.ncbi.nlm.nih.gov/articles/PMC4978288/)

## Por que os dados de ordem fixa deixam aberta a distribuição

Para qualquer \(K\ge1\), existe uma sequência infinita de unidades módulo 3 que tem as frequências independentes exatas de todas as palavras de comprimento até \(K\), e densidade inferior positiva para cada palavra finita, mas cujas somas acumuladas têm distribuição não uniforme.

Para cada \(i\ge0\), tome um ciclo binário de de Bruijn de ordem \(K+i\) com alfabeto \(+1,-1\). Ele tem comprimento \(2^{K+i}\), contém cada palavra de ordem \(K+i\) exatamente uma vez ciclicamente e tem soma zero. A existência segue de um circuito de Euler no grafo de sobreposição cujas arestas são as palavras dessa ordem. Gire os ciclos para começar com \(K-1\) símbolos \(+1\). Em qualquer concatenação desses ciclos, as palavras de comprimento até \(K\) nos inícios de cada ciclo têm as mesmas contagens que na leitura cíclica, pois os primeiros \(K-1\) símbolos do ciclo seguinte são os mesmos.

Escolha um inteiro \(L\ge12\cdot2^K\). No bloco de número \(n\), use o ciclo de tipo \(i\) para \(L^i\mid n\), \(L^{i+1}\nmid n\). O peso assintótico dos símbolos provenientes do tipo \(i\) é \((1-2/L)(2/L)^i\), pela contagem dos múltiplos. A cauda da série geométrica domina a contribuição dos tipos grandes uniformemente, e o comprimento do último bloco parcial é \(O(n^{\log_L 2})=o(n)\). Toda palavra finita aparece inteiramente dentro de algum ciclo de ordem suficientemente grande. De fato, para uma palavra de comprimento \(k\), a ordem \(m\) fornece \(2^{m-k}\) ocorrências cíclicas e só \(k-1\) podem atravessar o extremo. O ciclo escolhido tem peso positivo.

As somas acumuladas retornam a zero no fim de cada ciclo. No ciclo de tipo 0 uma classe tem proporção pelo menos \(1/3+1/(3\cdot2^K)\), porque \(3\) não divide o comprimento \(2^K\). O peso daquele ciclo na sequência é \(1-2/L\). Mesmo atribuindo zero ocorrências nessa classe a todos os demais ciclos, sua frequência é pelo menos \(1/3+1/(6\cdot2^K)\). O exemplo isola a informação ausente nas estatísticas finitas de palavras e na positividade de corridas. A sequência usada aqui é uma palavra abstrata módulo 3.
