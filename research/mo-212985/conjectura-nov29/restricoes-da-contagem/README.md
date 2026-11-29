# Normas quadráticas obtidas das duas áreas de contagem

Considere um encontro inferior genuíno \(Y=T(t)=C(B)\), com \(B\) não primo, \(U=P(B)\) e \(k=\pi(B)\). Seja \(p=p_i\) o primeiro primo com \(P(p)\ge Y\). Escreva \(E=P(p)-Y\), \(x=2t+1\), \(z=2B+1\) e \(G=\gcd(x,z)\). Assim \(0\le E<p\). O objetivo é detectar \(E>0\) a partir de áreas e postos de primos genuínos. [Problema original](https://mathoverflow.net/questions/212985)

**Em um encontro triplo, a parte do inteiro \(N_{u,n}/\gcd(n,k)\) formada pelos primos ímpares inertes da forma abaixo é um quadrado e divide \(G^2\)**. O teste vale para qualquer posto superior \(n>k\) e qualquer peso inteiro \(u\ge1\). Uma valoração ímpar em um desses primos exclui o encontro para qualquer \(G\). Se \(G=1\), a presença de um único primo inerte exclui o encontro, mesmo com valoração par. Se o mesmo primo divide também \(C(p)\), sua presença exclui a coprimalidade dos **três** centros. [Controles genuínos](rank_norms.json)

## Eliminação do extremo primo entre as duas áreas

Para qualquer posto \(n>k\), seja \(r=p_n\). Defina as áreas sob a contagem inteira total e sob a contagem relativa a \(B\) por
\[
 I(r)=\sum_{a=1}^{r-1}\pi(a)=nr-P(r),\qquad
 J_B(r)=\sum_{a=B}^{r-1}(\pi(a)-k)=(n-k)r-(P(r)-U).
\]
Cada primo \(q\le r\) contribui \(r-q\) à primeira área. Na segunda, só contribuem os primos \(q>B\). Logo ambas são somas ponderadas das lacunas reais, inclusive da porção da primeira lacuna cortada por \(B\). Ponha \(\Delta=P(r)-P(p)\) para a soma assinada entre \(p,r\). Defina
\[
\begin{aligned}
 A_{u,n}&=uT(B)-I(r)-\Delta,\qquad
 J_n=J_B(r)+\Delta,\\
 N_{u,n}&=(n-k)(8A_{u,n}+u+1)+n(8J_n-1).
\end{aligned}
\]
Só a diferença entre dois prefixos intervém na correção e pode ser somada nos primos intermédios. Como \(P(r)-\Delta=Y+E\), expandir cancela o termo \(r\) exatamente e dá
\[
\boxed{\quad N_{u,n}=((u+1)n-uk)z^2-(n+k)x^2-8kE .\quad} \tag{1}
\]
Assim, entre dois postos consecutivos após a correção, o incremento de \(N_{u,n}\) é o inteiro fixo \(C_u=(u+1)z^2-x^2>0\). A construção usa as duas áreas no mesmo corte e os saltos genuínos para cada correção. [Área total no corte canônico](../area-dos-dois-cortes/README.md)

Escreva \(g_r=\gcd(n,k)\), \(a=((u+1)n-uk)/g_r\), \(b=(n+k)/g_r\). Se \(q\) é primo ímpar, \(q\nmid ab\) e \(\left(\frac{ab}{q}\right)=-1\), a congruência \(a z^2\equiv b x^2\pmod q\) força \(q\mid x,z\). De fato, se uma coordenada for uma unidade, a outra também é, e \(ab\) seria quadrado módulo \(q\). Se \(E=0\), retire a potência comum \(q^{v_q(G)}\) das duas coordenadas. A mesma anisotropia exclui outra potência de \(q\) no resultado. Portanto
\[
v_q(N_{u,n}/g_r)=2v_q(G).                                  \tag{2}
\]
Se \(q\mid N_{u,n}/g_r\), o critério mede diretamente uma potência mínima no divisor comum inferior. Se \(q\) divide o complemento superior \(V=C(p)\) e \(E=0\), vale \(8V=(2p+1)^2-x^2\), logo \(q\mid2p+1\). Mais geralmente, se \(e=v_q(V)\ge1\) e \(f=v_q(N_{u,n}/g_r)/2\), então
\[
 v_q(\gcd(x,z,2p+1))\ \ge\ \min\{f,\lceil e/2\rceil\}.
\]
Basta reduzir \((2p+1)^2=x^2+8V\) módulo \(q^{2v}\), ou módulo \(q^{2v-1}\) no caso limítrofe \(e\) ímpar, com \(v=\min\{f,\lceil e/2\rceil\}\).

## Um teste finito em três pesos, sem escolher o posto às cegas

Fixe \(u\ge1\) e \(q\) primo ímpar tal que \(q\nmid k C_u\). Entre quaisquer \(q\) postos superiores consecutivos, há um único posto \(n\) com \(N_{u,n}\equiv0\pmod q\). A partir da área medida no corte canônico, a diferença \(n-i\) é \(-N_{u,i}C_u^{-1}\pmod q\). Isso escolhe o próximo posto apropriado sem precisar determinar \(E\). O primo desse posto existe na sequência genuína, embora possa ficar distante quando \(q\) é grande. Pela identidade (1), nessa classe de postos
\[
\frac{n}{k}\equiv\frac{u z^2+x^2+8E}{C_u}\pmod q.
\]
O caráter do produto \(ab\) é então o caráter de
\[
Q_u(E)=\bigl((2u+1)x^2+8(u+1)E\bigr)
        \bigl((2u+1)z^2+8E\bigr).                              \tag{3}
\]
Para ver isso, substitua o valor de \(n/k\) nos dois termos \((u+1)n/k-u\) e \(n/k+1\). Os seus numeradores sobre \(C_u\) são os dois fatores de (3). Os fatores de escala \(k^2\), \(g_r^2\), \(C_u^2\) são quadrados não nulos no corpo.

Em um encontro inferior suficientemente alto, \(t>B/2\), \(Y>U\), \(p<3B\sqrt{\log B}\) e \(8p<B^2\), pelas cotas dos prefixos. Seja \(u_0\) o menor inteiro positivo com
\[
B^2(2u_0+1)^3>200p^2 .
\]
Então \(u_0=O((\log B)^{1/3})\) e **se \(E>0\), pelo menos um de \(Q_{u_0}(E),Q_{u_0+1}(E),Q_{u_0+2}(E)\) não é quadrado**. Com efeito, trate \(u\) como real. Os fatores em (3) são lineares em \(u\), e o determinante de seus dois pares de coeficientes é
\[
\mathcal D =8E(2x^2-z^2+8E)>0 .
\]
A positividade segue de \(2x^2-z^2=8(Y-U)+1>0\). Para \(f(u)=\sqrt{Q_u(E)}\), tem-se \(f''(u)=-\mathcal D^2/(4Q_u(E)^{3/2})\). Como \(B<x<z<3B\), \(z>2B\), e \(8E<B^2\), valem \(\mathcal D<80EB^2\) e \(Q_u(E)^{3/2}>8B^6(2u+1)^3\). Logo \(-1<f''(u)<0\) para \(u\ge u_0\). Integrar \(f''\) sobre o quadrado unitário dá \(-1<f(u+2)-2f(u+1)+f(u)<0\), impossível se as três raízes forem inteiras. [Cotas no cruzamento canônico inferior](../../lower-class-collision/LowerShiftSquareclasses.md)

Para um desses pesos com \(Q_u(E)\) não quadrado, a parte livre de quadrados \(D>1\) tem um caráter quadrático não trivial de condutor \(\Delta_D\le4Q_u(E)\). Escolha uma classe com caráter \(-1\) módulo o condutor e uma classe 1 módulo cada primo de \(2k C_u\) fora do condutor. O teorema chinês dos restos dá um inteiro ímpar positivo \(v\) nessa classe com
\[
 v\ \le\ \Delta_D\operatorname{rad}(2k C_u)\ \le\ 4Q_u(p)\operatorname{rad}(2k C_u).
\]
Pelo caráter multiplicativo, algum fator primo \(q\) de \(v\) tem \((D/q)=-1\), e \(q\nmid 2k C_u\). Como \(G^2\mid C_u\), temos \(q\nmid G\). O posto determinado pela congruência acima pode ser tomado em \([i,i+q)\), e nesse posto o teste de norma falha. Em suma, os três pesos e as janelas finitas até \(4Q_u(p)\operatorname{rad}(2k C_u)\) distinguem \(E=0\) de \(E>0\). Essa cota para os postos é \(O(B^7)\) nas alturas grandes. De fato, \(Q_u(p)=O(u^2 B^4)\), \(C_u=O(u B^2)\), \(k=O(B/\log B)\) e \(u^3=O(\log B)\). Ela permite testemunhas distantes, e ainda falta provar uma falha no próximo cruzamento genuíno.

## As 19 falhas do catálogo têm testemunhas locais

O peso \(u=1\) já detecta os 19 excessos positivos do catálogo além do caso unitário, com \(|n-i|\le3\) e \(q\le853\). Permitindo \(u=1,2,3,4\), há uma testemunha com **valoração ímpar** para cada um dos 19, em 16 casos no próprio posto e em três casos em um vizinho imediato. O maior primo desse teste foi 601. Portanto essas 19 exclusões não precisam de hipótese sobre nenhum divisor comum de centros. O encontro 28 passa nos quatro pesos e em todos os módulos da auditoria.

Na linha \(B=34\), os postos são \(k=11\), \(i=17\), e \(Y=435\), \(P(p)=440\). No próprio posto, com \(u=1\), usa-se \(q=3\). A valoração do inteiro observado é 1 e o produto dos coeficientes reduzidos é não quadrado módulo 3. A correção pelos primos do intervalo é zero nesta linha.

O verificador recompõe as contagens nos dois cortes por Gourdon e Deléglise–Rivat. Com a opção `--audit`, recompõe também as somas primas nos dois cortes e nas pontas escolhidas por Deléglise–Rivat. O crivo segmentado independente certifica o primo de cada posto vizinho e a soma assinada da sua correção. Lean 4.33.1 verifica a identidade da norma, a forma linear no posto, o produto dos numeradores e o determinante dos fatores, com os axiomas usuais. [Catálogo de alvos](../../cobertura_36t.json) · [Massas vizinhas arquivadas](../duas-fatoracoes-reais/transported_witnesses.json) · [Verificador](check_rank_norms.py) · [Certificado](rank_norms.json) · [Núcleo Lean](RankArea.lean)

```text
python -B check_rank_norms.py --audit
```
