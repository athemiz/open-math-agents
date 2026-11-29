# Três primos no produto dos prefixos primitivos

Considere um encontro genuíno $Y=T(t)=P(p)=C(B)>0$, em que $p$ é primo e $B$ não é primo. Escreva $U=P(B)$, $V=C(p)$ e $G=\gcd(2B+1,2t+1,2p+1)$. Divida os quatro fatores $(B-t,B+t+1,p-t,p+t+1)$ por $G$ e denote o resultado por $(h,J,D,E)$. Assim

\[
 hJ=2U/G^2,\qquad DE=2V/G^2,\qquad E-D=J-h,
 \qquad Q=UV/G^4=hJDE/4.
\]

**Se $h\ge3$, então $Q$ tem pelo menos três divisores primos distintos. Se $h>1$, então $Q$ tem pelo menos dois divisores primos ímpares.** Portanto qualquer segundo encontro com $G=1$ tem pelo menos três primos em $P(B)C(p)$. Mais geralmente, se houver apenas dois primos em $Q$, deve valer $G\ge(B-t)/2$. Se $Q$ tiver somente um primo ímpar, deve valer $G=B-t$. As afirmações valem sem limite de altura. O caso $h\le2$ permanece possível no argumento para a primeira conclusão. [Problema original](https://mathoverflow.net/questions/212985)

## A geometria comum aos casos

As duas fatorações têm um fator par e outro ímpar. Pelo máximo divisor comum, os quatro fatores são primitivos. Como $h+E=J+D$, nenhum primo divide três deles sem dividir os quatro. Assim cada primo aparece em no máximo dois fatores. No único triplo da faixa verificada, $Y=28$, temos $(h,J,D,E)=(2,17,4,19)$ e $Q=646=2\cdot17\cdot19$. Na faixa aberta, as estimativas anteriores para as duas somas genuínas dão, com $R=J/h$,

\[
 R>116,\qquad 2J<D<E,\qquad E/D<3/2,\qquad E/J<\sqrt R,
 \qquad F:=16hDE/J^3=1+\theta,\quad |\theta|\le3\log R/R.
\]

Aqui $D/J\ge\sqrt{R-4}/4-1/2>2$. Essas comparações usam o fato de $P(B),P(p)$ serem as somas primas verdadeiras nos extremos, e a última leva em conta a diferença dos dois logaritmos. [Cotas para os fatores e o produto](../../PrimePowerShare.md) · [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3) · [Cobertura contínua](../../ContinuousCoverage36200.md)

Escolha um dos fatores superiores $L\in\{D,E\}$ e chame o outro de $W$. Defina $\varepsilon=1$ se $L=E$ e $\varepsilon=-1$ se $L=D$. Ponha $x=L/J$ e $d=1-1/R$. Então $L-W=\varepsilon(J-h)$ e a expressão

\[
 M=(x-\varepsilon)\left(\frac{J^3}{hL^2}-16\right)
\]

satisfaz a identidade

\[
 M+16\varepsilon=\frac{16}{F}\left(\frac{\varepsilon}{R}+\frac d x+\theta(2\varepsilon-x)\right). \tag{1}
\]

Com efeito $F=16x(W/J)/R$ e $W/J=x-\varepsilon d$. Expandir $R/x^2-16$ usando essas identidades dá (1). Para $R\ge2^{16}$, temos $x\ge D/J\ge\sqrt{R-4}/4-1/2>\sqrt R/5$. Também $E/J=(d+\sqrt{d^2+RF/4})/2<1/2+\sqrt{R+3\log R+4}/4<\sqrt R/4+1$, pois $3\log R<4\sqrt R$. Como $F>999/1000$, segue

\[
 |M+16\varepsilon|<\frac{16000}{999}
 \left(\frac1R+\frac{5+(3/4)\log R}{\sqrt R}+\frac{9\log R}{R}\right).
\]

Todos os termos majorantes decrescem para $R\ge2^{16}$. Em $R=2^{16}$, a expressão do lado direito é menor que $1$. Em $R=2^{24}$, é menor que $1/8$. Para as comparações racionais use $\log R<0.7k$ em $R=2^k$, como no verificador. Também $16hL^2/J^3=F(L/W)<2$ para $R\ge2^{16}$, pois $E/D<3/2$ e $F<1.001$. Em particular $J^3/L^2>8h$ nessa faixa.

## Só um primo ímpar

Suponha que $Q$ tenha no máximo um primo ímpar e $h>1$. Todos os quatro fatores são maiores que $1$, e cada primo divide no máximo dois deles. Logo os dois fatores pares são potências de $2$ e os dois ímpares são potências de um mesmo primo $b\ge3$.

Se $h=b^\alpha$ e $J=2^\beta$, escolha $L=b^\gamma$ e $W=2^\delta$. Os fatores superiores são maiores que $2J$, então $n=\gamma-\alpha\ge1$ e $J\mid b^n\pm1$ pela igualdade entre as somas ou as diferenças e pela coprimalidade das bases. Para toda base ímpar $b$, vale $2^{v_2(b^n\pm1)}\le(b+1)n$ quando a potência da esquerda é definida. Para $n$ ímpar seguem $v_2(b^n\pm1)=v_2(b\pm1)$ da fatoração. Para $n$ par, o sinal positivo dá $v_2=1$ e o negativo dá $v_2(b-1)+v_2(b+1)+v_2(n)-1$, pela fatoração iterada de diferenças de quadrados. Assim $R=J/h\le(4/3)n$. Mas $b^n=L/h<R^{3/2}$ e $b\ge3$, logo $R<2\log R$, impossível para $R>116$.

Se $h=2^\alpha$ e $J=b^\beta$, escolha $L=b^\gamma$ e $W=2^\delta$. Ponha $n=\gamma-\beta\ge1$ e $k=\beta-2n$. Pela igualdade $L-\varepsilon J=W-\varepsilon h$,

\[
 u=\frac{b^n-\varepsilon}{h}=\frac{2^{\delta-\alpha}-\varepsilon}{J}
\]

é um inteiro positivo ímpar. Para $R\ge2^{16}$ temos $b^k=J^3/L^2>8h>1$, de modo que $M=u(b^k-16h)$ é um inteiro ímpar. Isso contradiz $|M+16\varepsilon|<1$. Para $116<R<2^{16}$, $h\le b^n+1<257$ e $b\le b^n<256$. O verificador não encontra forma primitiva nesse intervalo, por duas enumerações descritas abaixo.

## Dois primos ímpares com $Q$ ímpar

Resta a primeira conclusão quando $Q$ é ímpar e tem no máximo dois primos. Os dois fatores pares têm valuação diádica exatamente um. Como $h\ge3$, todos os quatro fatores têm parte ímpar maior que $1$. Cada primo ímpar aparece em no máximo dois fatores. Portanto cada parte ímpar é uma potência de um único primo, com cada um dos dois primos aparecendo duas vezes. Se a mesma base $b$ aparecesse em ambos os fatores superiores, a razão entre o fator par e o ímpar seria $2b^j$ com $j\in\mathbb Z$. Esse número é pelo menos $2$ ou no máximo $2/3$, contradizendo $E/D<3/2$. Assim cada base atravessa o corte inferior e o superior.

Use bases distintas $a,b$ e escreva $h=\eta a^\alpha$, $J=\zeta b^\beta$, $W=\eta' a^\delta$, $L=\zeta' b^\gamma$, onde $\{\eta,\zeta\}=\{\eta',\zeta'\}=\{1,2\}$. Aqui $n=\gamma-\beta\ge1$ e $m=\delta-\alpha\ge1$ porque $L,W>2J>2h$. Seja $k=\beta-2n$.

Quando $\eta'=\eta$ e $\zeta'=\zeta$, a igualdade $L-\varepsilon J=W-\varepsilon h$ dá

\[
 u=\frac{b^n-\varepsilon}{h}=\frac{a^m-\varepsilon}{J}\in\mathbb Z_{>0}.
\]

O inteiro $u$ é par porque um dos denominadores é ímpar e os numeradores são pares. Temos $J^3/L^2=\zeta b^k$ e $M=\zeta u(b^k-(16/\zeta)h)$. Para $R\ge2^{16}$, $k\ge1$ pois $\zeta b^k>8h$. Por (1), $M=-16\varepsilon$. O fator entre parênteses é ímpar, então vale $-\varepsilon$ e $\zeta u=16$. Agora $b^n=(16/\zeta)h+\varepsilon$ e $b^k=(16/\zeta)h-\varepsilon$ seriam potências positivas da mesma base ímpar diferindo por $2$, impossível.

Quando $\eta'=\zeta$ e $\zeta'=\eta$, a mesma igualdade dá o inteiro positivo ímpar

\[
 u=\frac{\eta b^n-\varepsilon\zeta}{a^\alpha}
   =\frac{\zeta a^m-\varepsilon\eta}{b^\beta}.
\]

Então $x-\varepsilon=hu/2$ e $J^3/L^2=(\zeta^3/\eta^2)b^k$. Se $h$ é par, obtemos $8M=u(b^k-64h)$. Para $R\ge2^{24}$, temos $k\ge1$ e $|8M+128\varepsilon|<1$, impossível para um inteiro ímpar. Se $h$ é ímpar, obtemos $M/4=u(b^k-2h)$. Para $R\ge2^{16}$, temos $k\ge1$ e $|M/4+4\varepsilon|<1/4$, de novo impossível. A enumeração exata cobre os intervalos restantes nas quatro escolhas de paridades.

## Enumeração finita

Em cada ramo seja $R<r_0^2$, com $r_0=256$ ou $4096$. As relações de divisibilidade acima dão $h\le r_0+1$ nas paridades preservadas e $h\le2(r_0+1)$ nas trocadas. Além disso $116h<J<r_0^2h$ e $b<r_0\zeta/\zeta'$, pois $b^n=(\zeta/\zeta')L/J$. Assim os candidatos inferiores $h,J$ são uma lista finita de potências com coeficientes $1$ ou $2$. Em cada par, primeiro enumere os fatores $L$ da base de $J$. Eles devem ser maiores que $2J$ e satisfazer $hL^2<J^3$. Recupere $W=L\pm(J-h)$ e aplique as mesmas desigualdades e o teste de potência para a base de $h$. Repetir começando de $W$ e recuperando $L$ dá a mesma lista vazia. O programa usa inteiros exatos.

| Ramo | Pares inferiores enumerados | Quádruplas restantes |
|---|---:|---:|
| $2$ e um ímpar, $h$ par | 682 | 0 |
| Dois ímpares, $h$ ímpar, mesmas paridades | 5.379 | 0 |
| Dois ímpares, $h$ par, mesmas paridades | 3.220 | 0 |
| Dois ímpares, $h$ ímpar, paridades trocadas | 14.123 | 0 |
| Dois ímpares, $h$ par, paridades trocadas | 377.699 | 0 |

Execute `node check_support.js` nesta pasta. A enumeração tem 401.103 pares inferiores. Ela usa limites necessários sobre os quatro fatores, sem testar somas primas em escalas artificiais. [Auditoria inteira](check_support.js)
