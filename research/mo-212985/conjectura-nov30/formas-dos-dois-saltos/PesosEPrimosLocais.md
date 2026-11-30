# Dois pesos inteiros e a completude dos testes locais

Seja \(Y=T(t)=C(B)\) um encontro inferior genuíno e \(p\) o primeiro primo com \(P(p)\ge Y\). Ponha \(E=P(p)-Y\), \(U=P(B)\), \(x=2t+1\), \(y=2B+1\). Defina os discriminantes no corte superior e o peso de um corte futuro por
\[
 A=8P(p)+1=x^2+8E,\qquad D=A+8U=y^2+8E,\qquad
 Q(s)=P(s)-P(p)\quad(s>p,\ s\text{ primo}).
\]
Na orientação \(A\), use a equação
\[
 Q a^2+p b^2=N_A(Q),\qquad
 N_A(Q)=QA+pD=Q(8P(p-1)+1)+p(8(P(s)+U)+1).
\]
Na orientação \(D\), troque \(A,D\) e use \(N_D(Q)=QD+pA\). Os pesos e os termos independentes vêm dos cortes genuínos. Nenhuma representação pede o valor de \(x,y\) ou do seu máximo divisor comum.

Para os dois primeiros pesos, o teorema de rigidez dá uma equivalência com a solubilidade inteira em uma orientação fixa. Aqui examinamos as condições locais que uma representação teria de satisfazer em cada anel de inteiros locais. [Teorema para os dois pesos](DoisPesos.md).

## Uma orientação fixa e todos os pesos genuínos

**Para \(A,D>0\), a equação na orientação \(A\) é solúvel em \(\mathbb Z_\ell\) para todo primo \(\ell\) e todo peso genuíno \(Q(s)\) se e somente se \(A,D\) são quadrados.** A mesma afirmação vale na orientação \(D\). Para o problema dos cortes, isso equivale a \(E=0\) na faixa aberta. Um único primo local é suficiente para obstruir uma classe inteira de pesos em cada falso candidato.

De fato, fixado \(m\ge3\), cadeias de \(m\) primos consecutivos todos \(1\bmod m\) existem arbitrariamente longe. No interior de cada cadeia, os \(m\) valores sucessivos de \(Q(s)\) percorrem todas as classes módulo \(m\), visto que cada incremento é o próprio primo do passo. Logo cada classe tem testemunhos genuínos arbitrariamente altos, para qualquer corte fixo \(p\). [Shiu](https://doi.org/10.1112/S0024610799007863)

- Se \(D\) não é quadrado, escolha um primo ímpar \(\ell\nmid pAD\) com \((D/\ell)=-1\). Tal primo existe em uma progressão dada pelo caráter quadrático da parte livre de quadrados de \(D\). Escolha \(Q(s)\equiv0\bmod\ell\). A equação local exigiria \(b^2\equiv D\bmod\ell\).
- Se \(D\) é quadrado e \(A\) não, escolha um primo ímpar \(\ell\nmid pAD\) com \((A/\ell)=-1\). Selecione \(Q(s)\) em uma classe módulo \(\ell^2\) para a qual \(QA+pD\equiv0\bmod\ell\), mas \(QA+pD\not\equiv0\bmod\ell^2\). Como \(Q\equiv-pD/A\bmod\ell\), temos \((-pQ/\ell)=(D/A\,/\,\ell)=-1\). Assim \(Qa^2+pb^2=0\) módulo \(\ell\) exige \(a\equiv b\equiv0\bmod\ell\), incompatível com a valoração 1 de \(QA+pD\).

No recíproco, as raízes inteiras servem para todos os pesos. Para um falso candidato fixo, o conjunto de cortes futuros que falham localmente tem inclusive densidade inferior positiva entre os primos. Pelo Teorema 3.3 de Maynard, para o módulo \(m\) já fixado e comprimento \(m\), há \(\gg_m\pi(X)\) inícios dessas cadeias abaixo de \(X/2\), com largura \(\le\log X\). Cada cadeia fornece um candidato à obstrução abaixo de \(X\), e cada primo final pode ser escolhido por no máximo \(m\) inícios. O argumento não fornece um limite para o primeiro peso nem afirma que um dos dois primeiros pesos tenha de falhar localmente. [Maynard, Teorema 3.3](https://arxiv.org/pdf/1405.2593#page=3)

## Testes exatos no catálogo arquivado

Para \(Q_1=q\), a orientação \(A\) exige \(A\) quadrático ou nulo em \(p\) e \(D\) quadrático ou nulo em \(q\). Dos vinte cortes, apenas \(B=9,\ 663\,430\,730,\ 19\,124\,668\,901\,030\) passam ambos. Os dois falsos falham ainda na primeira forma: os primos \(386\,270\,309\) e \(135\,937\), respectivamente, dividem \(N_A(q)\) exatamente uma vez e têm \((-pq/\ell)=-1\). Mesmo os testes locais simultâneos nos dois primeiros pesos, portanto, não deixam falsos sobreviventes nesse catálogo.

Na orientação \(D\), os testes em \(p,q\) deixam \(B=9,\ 160,\ 472\,830,\ 419\,791\,181\). O corte \(472\,830\) falha já no primeiro peso, pelo primo \(7529\) que divide \(N_D(q)\) exatamente uma vez e tem \((-pq/7529)=-1\). Os outros dois cortes falsos dão testemunhas genuínas para apenas a primeira forma.

- Em \(B=160\), \(p=347,q=349,r=353\), o valor \(N_D(q)=65\,890\,808=8\cdot911\cdot9041\) é localmente representado com primitividade e não tem representação inteira. Em \(Q_2=702\) a condição falha módulo 3, pois \(3\mid Q_2\) e \(A\equiv2\bmod3\).
- Em \(B=419\,791\,181\), \(p=1\,865\,955\,979,q=1\,865\,955\,997,r=1\,865\,956\,003\). Temos \(N_D(q)=2^4\cdot2\,294\,077\cdot69\,816\,142\,226\,680\,055\,051\), com dois fatores ímpares primos onde \((-pq/\ell)=+1\). Assim a forma representa esse número primitivamente em todo \(\mathbb Z_\ell\). Para os primos \(p,q\) há uma coordenada não nula pela condição de resíduo. Nos fatores ímpares de \(N_D(q)\), há uma solução isotrópica não nula módulo \(\ell\). Nas outras ímpares, a forma binária não degenerada representa toda unidade no corpo residual. Em todos esses lugares ímpares, o levantamento é por uma derivada parcial não nula. Em \(2\), basta \(a=1\) e \((N_D(q)-q)/p\equiv1\bmod8\). Globalmente, \(a\le1\,171\,901\,773<p\), mas a única raiz ímpar de \(a^2\equiv D\bmod p\) entre \(0\) e \(p\) é \(1\,414\,807\,899\). A outra raiz é \(451\,148\,080\), que dá \(b^2=1\,169\,819\,188\,325\,145\,808\), não quadrado. Com \(Q_2=3\,731\,912\,000\), já não há solução local: \(43\,887\,377\mid N_D(Q_2)\) com valoração 1 e \((-pQ_2/43\,887\,377)=-1\).

Logo a orientação \(D\) também não fornece falso sobrevivente local para as duas primeiras formas. Isso usa somente os vinte cortes arquivados e seus sucessores imediatos. O verificador prova as primalidades por divisão até a raiz ou pelo critério de Pocklington para o maior fator. [Catálogo](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Verificador](check_two_weights_local.py)
