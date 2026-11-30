# Duas formas quadráticas no primo terminal

Escreva \(P(v)=\sum_{q\le v,\ q\text{ primo}}q\), \(T(v)=v(v+1)/2\) e \(C(v)=T(v)-P(v)\). Para um primo ímpar terminal \(p\), ponha \(W=P(p-1)\), \(U=P(B)\), \(x=2t+1\) e \(y=2B+1\). Os dois discriminantes do prefixo precedente são

\[
A_1=8W+1,\qquad A_2=8(W+U)+1.
\]

Defina duas formas binárias inteiras com as mesmas coordenadas diagonais,

\[
Q_\pm(a,b)=A_1a^2+2\beta_\pm ab+A_2b^2,\qquad
\beta_- = \frac{A_1+A_2-(y-x)^2}{2},\quad
\beta_+ = \frac{(y+x)^2-A_1-A_2}{2}.
\]

**Num encontro triplo, ambas as formas têm exclusivamente valores quadrados módulo \(p\), incluindo zero.** Em todo cruzamento falso com \(0<x<y<p\), ancorado em uma das duas igualdades genuínas abaixo, alguma forma representa um não resíduo módulo \(p\). Portanto os testes mistos podem excluir um candidato mesmo quando os dois discriminantes são resíduos não nulos módulo \(p\). O primo auxiliar é o próprio primo do salto.

## A condição de norma

Em \(P(p)=C(B)=T(t)\), temos \(A_1=x^2-8p\), \(A_2=y^2-8p\), \(\beta_-=xy-8p\) e \(\beta_+=xy+8p\). Em \(K=\mathbb Q(\sqrt{2p})\) as formas são

\[
\begin{aligned}
Q_-(a,b)&=N_{K/\mathbb Q}\bigl(xa+yb+2(a+b)\sqrt{2p}\bigr),\\
Q_+(a,b)&=N_{K/\mathbb Q}\bigl(xa+yb+2(a-b)\sqrt{2p}\bigr).
\end{aligned}
\]

Em particular, os valores reduzem a \((xa+yb)^2\) no primo ramificado \(p\).

Para ler o que ocorre em um cruzamento falso, ponha \(\Delta_\pm=\beta_\pm^2-A_1A_2\). Uma forma binária com \(\Delta\ne0\bmod p\) representa não resíduos. De fato, para cada direção projetiva o caráter quadrático do valor é bem definido e a soma dos caracteres é zero. Se \(A_1\ne0\bmod p\), completar o quadrado nos valores \(Q(a,1)\) reduz o cálculo a \(\sum_{u\in\mathbb F_p}\chi(u^2-v)=-1\) para \(v\ne0\). Essa soma decorre das \(p-1\) soluções de \((u-w)(u+w)=v\). A direção \((1,0)\) cancela a contribuição \(-\chi(A_1)\). Se \(A_1=0\bmod p\), a hipótese exige \(\beta\ne0\bmod p\) e a forma \(Q(a,1)\) é linear não constante. As direções de valor zero são \(1+\chi(\Delta)\). Assim uma forma não degenerada tem \((p-\chi(\Delta))/2\) direções de não resíduo.

Existe uma testemunha com \(|a|,|b|\le\lceil\sqrt p\rceil\). Para uma direção \((s,1)\), seja \(m=\lceil\sqrt p\rceil\). Distribua os \(m+1\) resíduos \(0,s,2s,\ldots,ms\), contando multiplicidades, em \(m\) intervalos de comprimento \(p/m\) em \([0,p)\). Dois caem no mesmo intervalo. A diferença dos resíduos satisfaz \(|a|<p/m\) e é congruente a \(bs\) para algum \(1\le b\le m<p\). A direção \((1,0)\) já tem pesos pequenos.

## Os dois cortes canônicos

Se \(Y=T(t)=C(B)\) e \(p\) é o primeiro primo com \(P(p)\ge Y\), escreva \(E=P(p)-Y\), com \(0\le E<p\). O defeito anterior é \(8(p-E)\) nos dois discriminantes. Desenvolvendo as formas, obtemos

\[
\Delta_-=8(p-E)(y-x)^2,\qquad
\Delta_+=8(p-E)(y+x)^2.
\]

Se \(E>0\) e \(0<x<y<p\), a primeira forma é não degenerada módulo \(p\) e fornece a testemunha.

Se \(P(p)=T(t)\) e \(B\) é o primeiro corte com \(C(B)\ge P(p)\), escreva \(E=C(B)-P(p)\), com \(0\le E<B\). Desta vez os defeitos anteriores são \(8p\) e \(8p+8E\). Ponha \(h=B-t\) e \(J=B+t+1\). Segue que

\[
\Delta_-=8p(y-x)^2+16E(E-xh),\qquad
\Delta_+=8p(y+x)^2+16E(E+xJ).
\]

Se \(0<E<p\), as duas formas só poderiam degenerar se \(xh\equiv E\equiv-xJ\pmod p\), o que exigiria \(xy=x(h+J)\equiv0\pmod p\). Na faixa \(0<x<y<p\), alguma das duas formas fornece a testemunha. Os testes são equivalentes ao acerto em cada corte canônico sob essas cotas. A existência de testemunha para um corte falso não decide se existe outro corte exato.

## Verificação nos cortes genuínos arquivados

Nos 29 cortes distintos dos dois catálogos, os 28 falsos têm testemunha com \(|a|\le2\), \(b\in\{0,1\}\). Nove deles têm ambos os discriminantes resíduos não nulos módulo \(p\), quatro ancorados em \(T(t)=C(B)\) e cinco em \(T(t)=P(p)\). Por exemplo, em \(B=1575\), \(p=4091\), a forma \(Q_-(1,1)\) reduz a \(2212\), um não resíduo, embora as duas coordenadas diagonais passem. No maior corte inferior catalogado, \(B=19124668901030\), \(p=106016100865679\), \(Q_+(2,1)\) reduz ao não resíduo \(72353034167634\). No corte exato \(28\), o programa confere as duas formas em todas as direções módulo 11. Os cálculos usam os dados genuínos arquivados e não recompõem os prefixos. [Cortes inferiores](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Cortes superiores](../../upper-level-audit/results.json) · [Verificador](conferir_formas.mjs)

```sh
node conferir_formas.mjs
```
