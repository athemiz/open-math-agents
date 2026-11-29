# Densidade natural dos deslocamentos inteiros até uma altura móvel

Escreva \(P(p)\) para a soma dos primos até o primo \(p\), \(T(t)=t(t+1)/2\) e \(C(B)=T(B)-P(B)\) para o prefixo não primo, com \(B\) não primo. Para reais \(A,H\ge3\), seja \(N(A,H)\) o número de quádruplas \((a,t,B,p)\) com \(a\in\mathbb Z\), \(|a|\le A\), \(p\le H\) e
\[
                         T(t)=C(B)=P(p)+a>0 .
\]

**Incondicionalmente**, com constante absoluta,
\[
 N(A,H)\ll
 \frac{A^{5/6}}{(\log A)^{7/6}}+\frac{H^{2/3}}{\log H}. \tag{1}
\]
Em particular, para cada \(\varepsilon>0\), um conjunto de inteiros \(a\), \(|a|\ge3\), de densidade natural um não admite encontros com
\[
                  p\le |a|^{3/2}(\log |a|)^{3/2-\varepsilon}.
\]
A proporção de exceções em \([-A,A]\) é \(O_\varepsilon((\log A)^{-2\varepsilon/3})\). A mesma afirmação vale em cada semieixo e para qualquer horizonte \(h(A)=o((A\log A)^{3/2})\), com proporção de exceções \(o(1)\). Por exemplo, pode-se tomar \(h(A)=(A\log A)^{3/2}/\log\log A\), com proporção \(O((\log\log A)^{-2/3})\). A média do número de encontros por inteiro nessas caixas tem as mesmas cotas. O resultado não decide se um deslocamento fixo admite encontros acima da faixa, inclusive quando \(a=0\).

## Contagem dos alvos inferiores e dos primos

O resultado anterior para as duas sequências dá \(O(X^{2/3}/(\log X)^{2/3})\) coincidências \(Y=T(t)=C(B)>0\) em \(X\le B<2X\). A mesma cota vale cumulativamente até \(X\), por soma diádica. Cada \(Y\) tem um único \(t\) e um único último não primo \(B\). Seja \(q=q(Y)\) o primeiro primo com \(P(q)\ge Y\). Pela assíntota \(P(x)\sim x^2/(2\log x)\), temos \(Y\sim B^2/2\) e \(q\sim B\sqrt{\log B}\), uniformemente quando \(B\) cresce. Para \(Q\le q<2Q\), isso situa \(B\) num número limitado de oitavas da ordem de \(Q/\sqrt{\log Q}\). Portanto,
\[
                \#\{Y=T(t)=C(B)>0:Q\le q(Y)<2Q\}
                     \ll \frac{Q^{2/3}}{\log Q}. \tag{2}
\]
[Contagem incondicional dos dois prefixos](../../TwoSequenceLogarithmicSaving.md) · [Assíntota para a soma de primos, Axler, equação (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Para \(Y\le2A\), há \(O(A^{1/3}/(\log A)^{2/3})\) alvos, pois \(B\ll\sqrt A\). Uma solução tem \(P(p)\le3A\). Assim \(p\ll\sqrt{A\log A}\) e há \(O(\sqrt{A/\log A})\) escolhas de \(p\). Cada par \((Y,p)\) determina \(a\). O produto das duas contagens é o primeiro termo de (1).

Para \(Y>2A\), toda solução tem \(P(p)\in[Y-A,Y+A]\subset(Y/2,3Y/2)\). Também \(P(q)-q<Y\le P(q)\). Segue \(p\asymp q\). Cada intervalo de somas de comprimento \(2A\) contém, nessa faixa, \(O(1+A/q)\) prefixos primos, pois dois prefixos consecutivos têm diferença \(\gg q\). Além disso, \(q\gg\sqrt{A\log A}\) e \(q\ll H\). No grupo \(Q\le q<2Q\), (2) dá no máximo
\[
              \ll\frac{Q^{2/3}+AQ^{-1/3}}{\log Q}
\]
quádruplas. O primeiro termo é dominado, após soma diádica, por \(H^{2/3}/\log H\). O segundo é dominado pelo grupo de menor \(Q\), de ordem \(\sqrt{A\log A}\), e soma \(O(A^{5/6}/(\log A)^{7/6})\). Isso prova (1).

O resultado de densidade segue entre os inteiros ao aplicar (1) com \(H=A^{3/2}(\log A)^{3/2-\varepsilon}\). O número de deslocamentos excepcionais é no máximo o número de quádruplas. A monotonicidade eventual do horizonte dá a afirmação formulada com \(|a|\), em lugar do parâmetro da caixa \(A\). No caso geral, o máximo de \(h(m)\) para \(3\le m\le A\), \(m\) inteiro, ainda é \(o((A\log A)^{3/2})\). Use esse máximo como \(H\) em (1), aumentando-o se necessário para ser pelo menos 3. O segundo termo é \(o(A)\) quando \(H\ge A\), e é \(O(A^{2/3})\) quando \(H<A\).

## Soma dos pesos de deslocamentos genuínos

Para cada \(s>3/2\), vale a convergência da soma
\[
 \sum_{\substack{(a,t,B,p):\,T(t)=C(B)=P(p)+a>0\\
                    |a|\ge3,\ p\le |a|^{3/2}/(\log\log |a|)^s }}
                          \frac1{|a|}<\infty . \tag{4}
\]
Esta soma inclui todas as ocorrências, mesmo quando várias têm o mesmo deslocamento. De fato, em \(A\le|a|<2A\), com \(A\) diádico, (1) limita a contribuição por
\[
 O_s\!\left(\frac{A^{-1/6}}{(\log A)^{7/6}}+
              \frac1{\log A\,(\log\log A)^{2s/3}}\right).
\]
Ambas as parcelas são somáveis sobre as oitavas. Assim também é finita a soma recíproca dos módulos dos inteiros excepcionais nesse horizonte.

## Comparações explícitas entre os cortes

Para \(A\ge10^{16}\), no trecho \(Y\le2A\) pode-se usar \(B\le3\sqrt A\), \(p<2\sqrt{A\log A}\) e menos de \(5\sqrt{A/\log A}\) escolhas de \(p\). De fato, os pares não primos e o 1 dão \(C(B)\ge(B^2-1)/4-1\). Escreva \(z=2\sqrt{A\log A}\) e \(L=\log A\). Temos \(L/2<\log z<(2/3)L\) nessa faixa. A cota inferior de Axler dá \(P(z)>z^2/(2\log z)>3A\), enquanto \(\pi(z)\le z/(\log z-1.1)<5\sqrt{A/L}\) por Dusart.

No trecho \(Y>2A\), temos \(q>\sqrt{A\log A}\) e \(q/2<p<2q\), de modo que cada alvo contribui no máximo \(1+4A/q\) prefixos primos. Para verificar a primeira desigualdade, \(P(\sqrt{A\log A})<2A\) segue aplicando \(P(x)<(1+1/\log x)x^2/(2\log x)\) nesse ponto. Além disso, \(P(q)-q>0.99P(q)\) pela cota inferior \(P(q)>q^2/(2\log q)\). As mesmas margens em \(q/2,q,2q\) dão \(P(q/2)<0.4P(q)\) e \(P(2q)>3P(q)\). Como \(P(p)\) está entre \(Y/2\) e \(3Y/2\), valem as comparações anunciadas. A cota superior simplificada vem dos três primeiros termos e do termo quártico de Axler para \(\log x>18\), e a inferior vale nos pontos usados pelo Corolário 3.3. O limiar \(A\ge10^{16}\) assegura que todos esses pontos estejam nas faixas citadas. [Axler, Teorema 1.1 e Corolário 3.3](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf) · [Dusart, cota (6.6)](https://arxiv.org/pdf/1002.0442#page=9)

## Um único resíduo por alvo inferior genuíno

Para um alvo inferior exato \(Y\) cujo primeiro primo \(q=q(Y)\) tem antecessor \(q^-\), suponha \(|a|<q^-\). Há uma solução com esse \(Y\) se e somente se
\[
                          a\equiv Y-P(q)\pmod q .
\]
Os únicos prefixos relevantes são \(P(q)\) e \(P(q^-)=P(q)-q\). Os prefixos acima de \(P(q)\) estão a distância de \(Y\) maior que \(q^-\). Os abaixo de \(P(q^-)\) também, pois \(Y>P(q^-)\) e a última parcela de \(P(q^-)\) é \(q^-\). O resíduo tem um representante em \((-q,0]\) e outro em \((0,q]\), correspondentes aos dois prefixos. Em particular, para \(a=0\) o primeiro representante precisa ser zero. A raiz conjugada do teste da norma não entra nessa classe única, porque o alvo inferior já é inteiro e exato. [Teste da norma para os níveis gerais](../niveis-do-deficit/IntegerLevels.md)

A cota (2) dá
\[
 \sum_{\substack{Y=T(t)=C(B)>0\\q(Y)\ge Q_0}}\frac1{q(Y)}
                         \ll \frac{Q_0^{-1/3}}{\log Q_0}. \tag{3}
\]
Uma união finita das classes exatas na cauda tem densidade em \(\mathbb Z\) limitada por (3). A união infinita tem a mesma cota em medida de Haar em \(\widehat{\mathbb Z}\). Portanto, por Borel–Cantelli, quase todo elemento profinito pertence a apenas finitas dessas classes. Os próprios inteiros formam um conjunto de medida de Haar zero. Na caixa \([-A,A]\), contar uma classe de módulo \(q\) custa \(O(1+A/q)\). O termo \(1\) por alvo explica por que (3) não resolve a cauda em inteiros sem um limite superior nos cortes.

A diferença entre os dois quantificadores ocorre mesmo com classes únicas e módulos cujas inversas têm a cauda de (3). Tome primos distintos \(q_m\) que cresçam pelo menos geometricamente. Atribua a \(q_m\) o resíduo \(a_m\bmod q_m\), onde \((a_m)\) visita cada inteiro infinitas vezes. Todo inteiro passa em infinitas classes, enquanto quase todo elemento profinito passa em apenas finitas. Essa construção é de classes abstratas. A estimativa (1) usa a estrutura das somas genuínas para vencer o termo \(1\) por alvo até o horizonte declarado.

## Exclusão efetiva no intervalo já verificado

Até \(B=47\,000\,250\,000\,000\), a busca contínua esgota todos os alvos inferiores. Os seus prefixos primos vizinhos foram registrados por somas inteiras. Para cada alvo, a distância a um prefixo primo é no mínimo \(\min(P(q)-Y,\,Y-P(q^-))\), uma vez que as duas somas vizinhas cercam \(Y\). Assim, no intervalo \(9<B\le47\,000\,250\,000\,000\), **nenhum deslocamento de módulo até 4** pode ocorrer. Para os intervalos mais curtos, a tabela dá o menor módulo e um testemunho assinado que o atinge. Nenhuma hipótese sobre o primo do encontro é necessária neste resultado finito. [Vizinhos inteiros do catálogo](../niveis-do-deficit/catalogo/catalog.json) · [Cobertura até 45,5 trilhões](../../excesso-zero-nov29/cobertura/ThroughTenTo27.md) · [Extensão da cobertura](../fronte-47/README.md)

| Limite inferior estrito para \(B\) | Menor \(|a|\) | Corte \(B\) que o atinge | \(a\) |
|---:|---:|---:|---:|
| \(9\) | \(5\) | \(34\) | \(-5\) |
| \(34\) | \(105\) | \(160\) | \(105\) |
| \(472\,830\) | \(183\,437\) | \(11\,504\,355\) | \(-183\,437\) |
| \(11\,504\,355\) | \(63\,685\,588\) | \(304\,770\,375\) | \(63\,685\,588\) |
| \(304\,770\,375\) | \(283\,095\,735\) | \(419\,791\,181\) | \(-283\,095\,735\) |
| \(663\,430\,730\) | \(30\,898\,606\,924\) | \(17\,009\,850\,813\) | \(-30\,898\,606\,924\) |
| \(17\,009\,850\,813\) | \(38\,766\,980\,862\,476\) | \(19\,124\,668\,901\,030\) | \(-38\,766\,980\,862\,476\) |

Para reproduzir a tabela, filtre as linhas do catálogo pelo limite estrito em \(B\), calcule \(Y-P(q)\) e \(Y-P(q^-)\) para cada linha e selecione o de menor módulo. Entre o último corte da tabela e o limite superior do intervalo, não há alvo inferior.
