# Desvios simultâneos módulo o último primo

Para um primo ímpar $p$, tome $Y=P(p)$ e os primeiros índices $t,b$
com $T(t)\ge Y$ e $C(b)\ge Y$. Escreva
\[
u=T(t)-Y,\quad v=C(b)-Y,\quad U=P(b),\qquad
(h,J,D,E)=(b-t,b+t+1,p-t,p+t+1).
\]

Temos $0\le u<t$ e $0\le v<b$ pela minimalidade. No extremo $b$, o
incremento de $C$ é positivo, logo $b$ é não primo e esse incremento
vale $b$. De $C(b)\le T(b)$ segue $t\le b$. A soma de 1 e dos pares
de 4 até $2t$ dá $C(2t)\ge2T(t)-1\ge T(t)$, também para $t=1$. Logo
$b\le 2t$.

Para $p\ge 2^{23}$, as cotas formais de PesosDeSelberg.lean e
CotaFinaDaRoda.lean garantem $J<p$ e $t+1<p$. De fato, $Y\le p^2/18$
dá $t\le\lceil p/3\rceil$. Para $n=\lceil2p/5\rceil$, temos $n\ge1000$
e $C(n)\ge(49/125)n^2>p^2/18$, pois $196/3125>1/18$. Portanto
$b\le\lceil2p/5\rceil$ e $J\le11p/15+3<p$. A partir daqui basta supor
$p\nmid J(t+1)$ e $b<p$, condições verificáveis em exemplos menores.

## Distância entre uma razão real e seu representante modular

Escreva $[w]_p$ para o representante inteiro entre $-(p-1)/2$ e
$(p-1)/2$ de um elemento de $\mathbb F_p$. Defina, com divisões no corpo,
\[
 x_0=\left[\frac UJ-\frac h2\right]_p,
 \qquad z_0=\left[-\frac YE-\frac D2\right]_p.
\]

Dessa forma $(h+2x_0)/J\equiv 2U/J^2$ e $(D+2z_0)/E\equiv-2Y/E^2
\pmod p$. Os numeradores $2x_0,2z_0$ medem o deslocamento das razões
$h/J,D/E$ necessário para atingir as classes construídas com os
prefixos reais. A fatoração da diferença de triangulares dá
\[
 \frac{hJ}{2}=U+v-u,\qquad \frac{DE}{2}=T(p)-Y-u.
\]
Como $T(p)\equiv0\pmod p$ e $E\equiv t+1\pmod p$,
\[
 Jx_0\equiv u-v\pmod p,\qquad (t+1)z_0\equiv u\pmod p.
\]

Temos $|u-v|<b<J$ e $0\le u<t+1$. Como $b<p$, segue que $x_0=0$ se
e somente se $u=v$, e $z_0=0$ se e somente se $u=0$. Quando $u\ne v$,
o inteiro $Jx_0-(u-v)$ é um múltiplo não nulo de $p$, pois $u-v$ tem
módulo positivo menor que $J$. Quando $u>0$, o inteiro
$(t+1)z_0-u$ é também um múltiplo não nulo de $p$. Assim
\[
\begin{aligned}
u\ne v&\ \Longrightarrow\ J|x_0|\ge p-|u-v|>p-b,\\
u>0&\ \Longrightarrow\ (t+1)|z_0|\ge p-u>p-t.
\end{aligned}
\]

No retângulo $|x_0|\le(p-b)/J$, $|z_0|\le(p-t)/(t+1)$, a única
possibilidade é a origem, que equivale à coincidência. Para $t,b$
fixados e abaixo de $p$, as faixas de $u,v$ dão exatamente $tb$ pares
de resíduos admissíveis entre $p^2$. A transformação é injetiva, pois
$z_0$ determina $u\bmod p$ e então $x_0$ determina $v\bmod p$. Essa é
uma contagem algébrica de resíduos. A frequência dos prefixos reais
dentro das classes é uma questão distinta.

Pelo teorema dos números primos e somação parcial,
$P(n)\sim n^2/(2\log n)$, $t\sim b\sim p/\sqrt{\log p}$ e $J\sim2t$.
As identidades exatas dão $h/J\sim1/(4\log p)$ e
$1-D/E\sim2/\sqrt{\log p}$. Assim todo não acerto suficientemente alto
satisfaz
\[
\max\{|x_0|,|z_0|/2\}\ge(1/2-o(1))\sqrt{\log p}.
\]
Em particular, se o prefixo primo é triangular e o dos não primos
fica acima, $|x_0|>(p-b)/J$. Em unidades das razões, as barreiras são
da ordem de $\log(p)/p$ e $\sqrt{\log p}/p$, respectivamente. As
aproximações analíticas usadas aqui operam em escala mais larga.
A separação exclui todo não zero do retângulo e ainda admite a
origem em altura arbitrária.

A cota do §21 dá ainda separação nas duas coordenadas ao mesmo
tempo para todos os primos $p\le X$ salvo $O_\varepsilon(X^{2/3+\varepsilon})$.
O evento $z_0=0$ é uma interseção $P(p)=T(t)$. O evento $x_0=0$
é uma interseção $C(b)=T(t)$. Para cada valor desta segunda
interseção, há no máximo um $p$ com $T(t-1)<P(p)\le T(t)$.
De fato, o primeiro tal $p$ satisfaz $p\ge t$, e qualquer
próxima parcela prima é maior que $t$, a largura da faixa.
Todos os valores das duas interseções são no máximo $T(X)$,
de modo que vale a estimativa $O_\varepsilon(S^{1/3+\varepsilon})$
do §21 com $S=T(X)$, ajustando $\varepsilon$.

## Exceções com os numeradores dobrados antes da redução modular

Use $x=[2U/J-h]_p$ e $z=[-2Y/E-D]_p$, de modo que
$Jx\equiv2(u-v)$ e $(t+1)z\equiv2u\pmod p$. Sob $J|x|+2b<p$ e
$(t+1)|z|+2t<p$ são igualdades inteiras. De $0\le2u<2t$ segue
$z=0$ ou 1. Se $z=0$, temos $u=0$. Como $J>b$, segue $x=0$ ou
$-1$. Se $z=1$, temos $2u=t+1$. Agora $-J<t+1-2v<J$, pela cota
$b\le2t$, de modo que $x=0$.

| $(x,z)$ | Igualdades reais |
|---|---|
| $(0,0)$ | $u=v=0$ |
| $(-1,0)$ | $u=0,\ v=J/2,\ 2U=(h-1)J$ |
| $(0,1)$ | $u=v=(t+1)/2,\ C(b)=T(t),\ Y=(t^2-1)/2$ |

No ramo $(-1,0)$, a condição equivale a $P(p)=T(t)$ e
$C(b-1)=Y-(h-1)/2$. Aqui $h\ge3$ é ímpar e $J$ é par. Em
particular $U$ é par. Como $J-(h-1)=2(t+1)$, se $t$ é ímpar,
as valorações em 2 de $J,h-1$ são ambas 1 ou ambas pelo menos 2,
logo $v_2(U)\ne2$. Se $t$ é par, exatamente uma delas é 1 e
portanto $v_2(U)\ge2$. No ramo $(0,1)$, $t$ é ímpar e
$Y\equiv0\pmod4$.

Para levantar o segundo desvio a módulo $p^a$, sua expressão
ajustada é
\[
 \widetilde z=\frac{2T(p)-2Y}{E}-D=\frac{2u}{E}.
\]
Ela coincide com $z$ módulo $p$. No ramo $(-1,0)$ os desvios
racionais são $-1,0$, com os mesmos valores em todas as potências.
No ramo $(0,1)$ são $0,(t+1)/E=1-p/E$. Nesse caso o segundo
desvio difere de 1 módulo $p^2$, de forma compatível com a
igualdade real. Levantar a expressão $2u/(t+1)$, obtida após
reduzir $E\bmod p$, conserva o valor 1 nesse ramo. As
identidades levantadas distinguem as subclasses e permitem
ambas as exceções.

Para explicitar a limitação, tomem-se ímpares $t,h$ com
$h\sim t/(2\log t)$, $b=t+h$ par composto e um primo
$p\sim t\sqrt{\log t}$. O teorema dos números primos permite
essas escolhas de $p$ em altura arbitrária. Os valores sintéticos
$Y=T(t),U=(h-1)J/2$ realizam o primeiro ramo. Os valores
$Y=(t^2-1)/2,U=hJ/2$ realizam o segundo. Nos dois modelos, ponha
$C(b)=T(b)-U$ e $C(b-1)=C(b)-b$. As desigualdades dos cortes são
satisfeitas e as duas razões têm a ordem assintótica principal.
A identidade entre os valores sintéticos $Y,U$ e somas reais
de primos é o dado aritmético que falta a esses modelos.

## Conferência com prefixos reais

O verificador verificar_desvios_modulo_ultimo_primo.py
usa obstrucoes_primas_4bi.json (§136) e cobertura_36t.json (§174).
A tabela contém os seis prefixos primos triangulares com $p\le4\cdot10^9$.

| $p$ | $t$ | $b$ | $v$ | $J$ | $2v-J$ | $x$ | $z$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 4 | 6 | 1 | 11 | −9 | −2 | — |
| 11 | 7 | 9 | 0 | 17 | −17 | 0 | 0 |
| 1327 | 516 | 564 | 144 | 1081 | −793 | 163 | 0 |
| 8539 | 2904 | 3115 | 1618 | 6020 | −2784 | 1764 | 0 |
| 1207429 | 328777 | 343101 | 90320 | 671879 | −491239 | −270682 | 0 |
| 767241479 | 171790983 | 176637805 | 88415183 | 348428789 | −171598423 | 113027433 | 0 |

O menor $p$ com $u=0<v$ é 5. A segunda coordenada modular nesse
ponto tem denominador nulo módulo 5. A linha de 28 tem os dois
desvios zero. Nenhuma linha acima satisfaz $v=J/2$.

No segundo ramo, $X=C(b)=T(t)$ exige $t\ge3$ ímpar. O prefixo
primo $Y=X-(t+1)/2$ seria o imediatamente abaixo de $X$, pois
$p\ge t$ e o próximo primo é maior que $p$. Aqui $p\ge t$
vem de $T(p)\ge P(p)=Y>T(t-1)$. Das 21 linhas com
$C(b)=T(t)>0$ e $b\le36\cdot10^{12}$, 13 têm $t\ge3$ ímpar.
Em nenhuma delas o campo Below vale $(t+1)/2$.

Os insumos analíticos e a distribuição dos excessos normalizados
estão nos §§15 e 153 de resultado-parcial.txt. A lei do §153
coloca a origem e as duas formas dobradas em conjuntos de
densidade zero entre extremos primos. Para as duas exceções,
os limites normalizados são $(0,1)$ e $(1/2,1/2)$.
