# Crivo de frações contínuas para duas partes livres de quadrados

Escreva $T(v)=v(v+1)/2$, $P(v)$ para a soma dos primos até $v$ e $C(v)=T(v)-P(v)$. Considere $C(B)=T(t)>0$ com $B$ não primo, $36\,000\,000\,000\,000 < B \le 10^{10^{100}}$ e partes livres de quadrados $D_B$ de $T(B)$ e $D_t$ de $T(t)$ no máximo 97. **A igualdade exige que $(B,t)$ seja um dos 17 pares da lista certificada.** Todos os 17 índices foram calculados como inteiros exatos. O crivo dá condições necessárias para a igualdade. [Lista e certificado de frações contínuas](residual_97.json)

## A condição sobre os expoentes

A classe 2 não fornece índices triangulares positivos, porque a equação correspondente de Pell é uma diferença de quadrados. Classes iguais também não fornecem encontros com $B\ge4$. As demais são enumeradas pelo teste de divisibilidade por $j^2$ para $2\le j\le\sqrt D$. Para cada classe $D$ usamos a unidade fundamental $\varepsilon_D>1$ da equação $u^2-8Dv^2=1$. Ela vem da primeira convergente positiva de $\sqrt{8D}$ que resolve a equação. Toda solução positiva $u,v$ dá uma convergente porque $|u/v-\sqrt{8D}|=1/[v^2(u/v+\sqrt{8D})]<1/(2v^2)$. Os denominadores das convergentes crescem e um $v$ positivo determina $u$. [Parametrização e exclusão das classes iguais](../familias-globais-novas/DuasClassesQuadradas.md) · [Critério de Legendre](https://www.numdam.org/article/JTNB_1994__6_1_81_0.pdf)

Ponha $A=\log\varepsilon_{D_B}$, $a=\log\varepsilon_{D_t}$, $x=nA$, $y=ma$, onde $n,m$ são os dois expoentes de Pell. Temos $A,a\ge\log(3+\sqrt8)>3/2$. A desigualdade estrita segue de $3+\sqrt8>5$ e $\log 5>2(2/3+(2/3)^3/3)>3/2$. Se $w=\log B$, a fórmula de Pell dá

\[
w=x-\log4+2\log(1-e^{-x}),\qquad x-\tfrac75<w<x\quad (x\ge32).
\]

Para a segunda desigualdade use $\log4<1.39$ e $-2\log(1-e^{-x})\le4e^{-x}<0.01$. Em particular, $x>\log(4B)$. O limite em $B$ da afirmação implica $n\le10^{101}$. Se $n>10^{101}$, então $w>x-7/5>10^{100}\log 10$. O corte inferior da afirmação já implica $x\ge32$.

Para $x\ge32$, escreva $q_0=P(B)/T(B)$. A cota inferior de Axler e $B>2w$ dão $q_0>1/w>1/x$. Sua cota superior dá $q_0<1/(w-3/5)<1/(x-2)$. De fato, para $w>30$, o polinômio da cota superior de $2P(B)/B^2$ é menor que $1/w+(3/5)w^{-2}$, pois $1/2+1/(2w)+(53/40)w^{-2}<3/5$. A hipótese $w>30$ também garante que ambas as cotas de Axler se aplicam. [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

Sob a igualdade, $\lambda=\frac12\log(T(B)/T(t))=-\frac12\log(1-q_0)$. Como $q_0/2<\lambda<q_0/[2(1-q_0)]$, temos

\[
\frac12 < x\lambda < \frac{x}{2(x-3)} < \frac12+\frac2x .
\]

Além disso, $T(B)/T(t)\le5$ porque $C(B)\ge T(\lfloor B/2\rfloor)$. Segue da parametrização que $e^y>(e^x-e^{-x})/\sqrt5>e^x/4$. Assim as duas correções logarítmicas da parametrização dão $|(x-y)-\lambda|\le34e^{-2x}$. Para $x\ge32$, temos $34xe^{-2x}<1/x$, por exemplo usando $e^{2x}>(2x)^4/4!$. Portanto o inteiro par de expoentes deve satisfazer

\[
Q=x(x-y),\qquad \left|Q-\tfrac12\right|<\frac3x,\qquad
\frac25<Q<\frac35 . \tag{1}
\]

O último intervalo segue do anterior já em $x=32$.

## Enumeração certificada

Para classes diferentes, $A/a$ é irracional, pois as unidades pertencem a corpos quadráticos distintos. A desigualdade $0<A/a-m/n=Q/(Aa n^2)<1/(2n^2)$ mostra que $m/n=p/q$ em termos mínimos é uma convergente inferior de $A/a$. Denote $n=gq$, $m=gp$, $K=Aq(qA-pa)$. Então (1) exige

\[
\frac25<g^2K<\frac35,\qquad |g^2K-\tfrac12|<\frac3{gqA}.
\]

Intervalos para $A,a$ são calculados com 302 casas decimais, usando raiz quadrada inteira e a série de $\log((1+v)/(1-v))$ com arredondamento dirigido. As duas pontas precisam ter o mesmo piso para certificar um coeficiente da fração contínua. A recorrência de inversão usa frações exatas e termina no primeiro denominador acima de $10^{101}$. A auditoria inclui todos os múltiplos das convergentes, inclusive $g>1$. [Implementação das rotinas de intervalos e recorrência](../familias-globais-novas/check_5_7.py)

Para detalhar a aritmética do filtro, seja $S=10^{302}$ e escreva $K\in[K_-/S^2,K_+/S^2]$ com $K_->0$. A condição ampla exige $5g^2K_+>2S^2$ e $5g^2K_-<3S^2$. As duas raízes quadradas inteiras restringem $g$, em conjunto com $gq\le10^{101}$ e o limite inferior em $x$. Se $x\ge x_-/S$, a condição estreita falha quando

\[
x_-\max(S^2-2g^2K_+,\, 2g^2K_--S^2)\ \ge\ 6S^3.
\]

Isso certifica a exclusão de toda a caixa de intervalos. Nos sobreviventes, a exponenciação binária em coordenadas de Pell recupera $B,t$ exatamente. A lista preserva somente $B>36\,000\,000\,000\,000$.

| Maior classe | Classes possíveis | Pares ordenados | Coeficientes | Convergentes inferiores | Múltiplos na condição ampla | Sobreviventes |
|---:|---:|---:|---:|---:|---:|---:|
| 31 | 19 | 342 | 67.612 | 33.722 | 1.091 | 4 |
| 97 | 60 | 3.540 | 700.904 | 349.574 | 5.256 | 17 |

Os coeficientes incluem um coeficiente de parada por par. O registro completo armazena as duas coordenadas da unidade fundamental de cada classe, as contagens por par e o SHA-256 de cada lista de coeficientes. Os quatro sobreviventes do limite 31 são exatamente os que têm ambas as classes no máximo 31 na rodada até 97. [Programa de enumeração](scan_squarefree_pairs.py) · [Certificado até a classe 97](residual_97.json)

A auditoria independente recalcula os logaritmos com `Decimal.ln` e cotas dirigidas em uma grade de 330 casas decimais. Usa divisão inteira com resto para extrair os coeficientes nas duas pontas, percorre os multiplicadores e aplica o teste estreito com frações exatas. Confere os 3.540 hashes e as contagens por par, e recupera os 17 pares $(B,t)$ pela recorrência dos centros de Pell. [Auditoria independente](audit_squarefree_pairs.py)

```text
python -B scan_squarefree_pairs.py --out replay.json
python -B audit_squarefree_pairs.py replay.json
```
