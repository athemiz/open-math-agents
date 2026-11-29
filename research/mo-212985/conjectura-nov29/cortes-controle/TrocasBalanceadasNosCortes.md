# Trocas balanceadas em torno dos três cortes

Fixe um limite inteiro \(N\) e um módulo \(M\ge2\). Há um conjunto auxiliar \(A\) de inteiros positivos que coincide com os primos até \(N\) e tem coincidências triplas acima de qualquer limite, usando \(A\) e seu complemento nas duas somas. Escreva

\[
 P_A(x)=\sum_{\substack{n\in A\\n\le x}}n,\quad
 \pi_A(x)=\#\{n\in A:n\le x\},\quad C_A(x)=T(x)-P_A(x)
\]

com \(T(x)=x(x+1)/2\) para \(x\) inteiro. O conjunto pode ser escolhido com as seguintes propriedades.

- Para todo \(x\), \(\pi_A(x)-\pi(x)=O_M(1)\) e \(P_A(x)-P(x)=O_M(x)\). Os erros da contagem são uniformes também em classes de resíduo de qualquer módulo. Fora de intervalos multiplicativos disjuntos, as duas funções são exatamente as genuínas. Cada intervalo completo também conserva o total de termos de cada classe módulo \(M\).
- Cada coincidência construída \(T(t)=C_A(b)=P_A(p)\) usa como \(b\) um composto genuíno e como \(p\) um primo genuíno. As palavras de pertinência nas vizinhanças \(|n-b|\le b/8\), \(|n-p|\le p/8\) e \(|n-t|\le b/16\) são genuínas. Nessas vizinhanças, a contagem por classe módulo \(M\) é genuína e a diferença na soma dos selecionados é um múltiplo constante de \(M\). Em particular, os postos no novo encontro são \(\pi(p)\) e \(b-\pi(b)\).
- A sequência pode conservar todas as exclusões por divisibilidade por fatores de \(M\), incluindo os pares ao substituir \(M\) por \(\operatorname{lcm}(2,M)\). Toda inserção é um composto cuja classe módulo \(M\) é a do primo que substitui.

O resultado dá um limite para argumentos baseados apenas em verificações finitas, estimativas assintóticas que aceitem esses erros, postos, palavras locais e resíduos fixos. As coincidências da construção pertencem às somas auxiliares. A conjectura sobre as somas dos primos permanece aberta. [Enunciado no MathOverflow](https://mathoverflow.net/questions/212985)

## Lema de correção exata com compensação

Fixe \(M\) e um primo \(q\nmid M\). Para \(x\) suficientemente grande e qualquer \(E\in M\mathbb Z\) com \(|E|\le Kx\), uma quantidade \(O_K(1)\) de pares de trocas permite elevar \(P(x)\) em \(E\). Todas as trocas ocorrem nas duas bandas

\[
 I_-(x)=[21x/40,17x/20],\qquad I_+(x)=[23x/20,59x/40].
\]

Cada banda conserva suas contagens por classe módulo \(M\). As duas bandas juntas conservam a soma exata.

Para \(E\ne0\), escolha \(W\) como o maior múltiplo positivo de \(M\) até \(x/10-M\) que \(q\) não divide. Há um entre os dois últimos múltiplos candidatos, porque \(q\nmid M\). Em particular \(W\ge x/20\) para \(x\) suficientemente grande. Divida \(|E|\) por \(W\) e dê ao quociente de cópias de \(W\) e ao resto o sinal de \(E\). Se o resto assinado \(r\ne0\) for divisível por \(q\), substitua-o por \(M+(r-M)\). O resultado escreve \(E\) como soma de até \(20K+2\) deslocamentos \(s\in M\mathbb Z\) com \(|s|\le x/10\) e \(q\nmid s\). Para \(E=0\) use a soma vazia.

Para cada deslocamento \(s\), use um primo \(a\in[5x/8,3x/4]\), \(a\equiv-s\pmod q\), e um primo \(c\in[5x/4,11x/8]\), \(c\equiv s\pmod q\). Retire \(a,c\) e insira \(a+s,c-s\). Os dois destinos pertencem às bandas declaradas e são múltiplos de \(q\) maiores que \(q\), portanto eram compostos. Para cada \(s\), basta excluir das escolhas os primos já retirados e as origens cujos destinos já foram inseridos. Cada uma das classes reduzidas módulo \(q\) contém \(\gg_q x/\log x\) primos nos intervalos das origens pelo teorema dos números primos em progressões aritméticas. Isso permite fazer todas as escolhas sem repetição. [Kedlaya, Teorema 5.10](https://kskedlaya.org/ant/chapter-5.html)

Para todo ponto entre as duas bandas a primeira troca de cada par já contribuiu com \(+s\), enquanto a segunda ainda fará a compensação \(-s\). A diferença no prefixo é \(E\) em toda essa zona. Além das duas bandas a diferença é zero. Todo prefixo tem erro de contagem limitado pelo número de termos trocados, e erro de soma no máximo esse número vezes \(59x/40\). A conservação por classe decorre de \(s\equiv0\pmod M\).

## Aplicação aos cortes sem teto

A proposição sobre os restos simultâneos, que usa o Teorema 3.3 de Maynard, fornece índices \((t,b,p)\) das somas genuínas em altura arbitrária. Neles \(p\) é o primeiro primo com \(P(p)\ge T(t)\), e \(b\) é um composto a até \(M\) posições depois do primeiro corte não primo que alcança \(T(t)\). Os excessos

\[
 E_C=C(b)-T(t),\qquad E_P=P(p)-T(t)
\]

são positivos, divisíveis por \(M\) e \(O_M(t)\), com \(b\sim t\sim p/\sqrt{\log p}\). A diferença entre \(b\) e o corte não primo genuíno original é permitida nessa proposição. [Restos simultâneos do checkpoint 287](../contagem/TwoCanonicalOvershoots.md) · [Maynard, Teorema 3.3](https://doi.org/10.1112/S0010437X16007296)

Aplique o lema com \(x=b,E=E_C\) e depois com \(x=p,E=-E_P\). O trecho \([21b/40,59b/40]\) acaba antes de \(21p/40\) para as triplas tomadas suficientemente alto. Assim a primeira correção já foi compensada antes de \(p\) e a segunda ainda não começou em \(b\). Logo

\[
 C_A(b)=T(b)-P(b)-E_C=T(t),\qquad P_A(p)=P(p)-E_P=T(t).
\]

Os dois cortes conservam o indicador de seleção nos próprios extremos. Como as somas são estritamente crescentes quando uma parcela é acrescentada, \(b\) e \(p\) são os respectivos primeiros cortes para \(T(t)\) no conjunto auxiliar. O fato de \(t/b\to1\) garante que a vizinhança declarada de \(t\) fica entre as duas bandas do corte baixo. As vizinhanças de \(b,p\) também ficam entre suas respectivas bandas.

Selecione novas triplas sempre acima de todas as bandas anteriores e com todas as bandas acima de \(N\). Cada prefixo passa no máximo por um trecho ativo \([21x/40,59x/40]\), pois os trechos já terminados zeram os desvios. Isso dá os erros uniformes enunciados, mesmo com infinitos encontros. Também é possível escolher as alturas das triplas tão espaçadas quanto se queira. Cada encontro construído é isolado em índices triangulares. Se \(0<|h|\le p/(4t)\), então \(|T(t+h)-T(t)|<p\) em altura suficientemente grande, enquanto as duas somas de \(A\) imediatamente vizinhas ao valor \(P_A(p)\) na sequência selecionada ficam a distâncias \(p\) e pelo menos \(p+1\). Nenhum desses índices vizinhos pode dar encontro triplo.

Pode-se ainda tomar \(M_j=\operatorname{lcm}(2,\ldots,j+1)\) no estágio \(j\). Para qualquer \(f(x)\) não decrescente que tenda ao infinito, escolha o início de cada par de trechos tão alto que \(f\) já supere a constante do lema naquele estágio, incluindo o fator fixo que compara \(x\) com a altura do trecho. Os erros globais ficam \(O(f(x))\) para a contagem e \(O(xf(x))\) para a soma. Os fatores primos de cada inteiro inserido excedem \(j+1\), pois a inserção é coprima a \(M_j\). Cada módulo fixo divide todos os \(M_j\) de uma cauda.

## Sinais dos postos que resistem às trocas

Considere \(M\) fixo. As expansões de \(\pi\) e \(P\) com qualquer número fixo de termos em \(1/\log x\) continuam válidas com \(A\) no lugar dos primos, com erros da mesma ordem. De fato os novos erros nas quantidades normalizadas \(\pi_A(x)/x\) e \(P_A(x)/x^2\) são \(O_M(1/x)\). Em particular \(S_A(x)=x\pi_A(x)-2P_A(x)\sim x^2/(2(\log x)^2)\). A fórmula das diferenças dos dois quocientes quadrados do checkpoint 284 usa apenas \(S_A\) e o fato de os pares acima de 2 ficarem no complemento. Assim os quocientes \(U_i,V_j\) mantêm os sinais estritos a partir de uma altura dependente de \(M\). A primeira troca pode ser escolhida acima dessa altura para conservar os sinais iniciais genuínos. [Monotonicidade de \(U_i,V_j\) e diferenças exatas](../ranks/RankMonotonicity.md)

Para as funções interpoladas do checkpoint 285, as identidades para \(F,G,z,u,J\) usam somente as partes complementares e os postos interpolados. Com \(L=\log b\), elas continuam dando \(G\sim b/(2L)\) e \(F-2G\sim -b/(2L^2)\), já que os resíduos das expansões requisitadas não mudam. Logo \(G>0,\ F-2G<0,\ F-G>0\) nas células altas. Isso preserva a monotonicidade eventual de \(j/i,H_1,H_2\), inclusive em um conjunto com infinitas coincidências. Entre os trechos de troca também se pode preservar qualquer lista finita de avaliações anteriores. As restrições por posto de 284 e 285, com suas margens assintóticas, ainda permitem encontros isolados em novas direções. [Identidades e margens nas células](../ranks/ThreeRankDirections.md)

## Checagem inteira do exemplo módulo 30

O verificador começa por um crivo genuíno até 200.000 e usa a tripla \((22\,226,23\,487,72\,701)\) do checkpoint 287. Com \(q=7,M=30\), ele faz 21 pares de trocas em torno de \(b\) e dez em torno de \(p\), alterando 124 indicadores a partir de \(14\,723\). Verifica todos os indicadores e os erros de contagem e soma nas três vizinhanças declaradas, além da igualdade completa dos prefixos fora dos dois trechos. As contagens por classe nos cortes são verificadas diretamente. O corte superior e o inferior passam a dar exatamente \(247\,008\,651\). A interseção das três sequências auxiliares até \(1\,709\,600\,813\), inclusive, é \(\{28,247\,008\,651\}\). Cada parcela nova é um múltiplo de 7 maior que 7 e tem a mesma classe módulo 30 que a parcela genuína correspondente.

    node check_balanced_exchanges.js

[Verificador em Node.js](check_balanced_exchanges.js)
