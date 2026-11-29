# Fator inferior misto e fator superior diádico

Sejam $U=P(B)$ e $V=C(p)$ num encontro genuíno $T(t)=P(p)=C(B)>0$. Depois de dividir os quatro fatores $B-t,B+t+1,p-t,p+t+1$ por $G=\gcd(2B+1,2t+1,2p+1)$, escreva os resultados como $h,J,D,E$. Considere $h=1$, e chame de $L$ o membro ímpar de $D,E$ e de $W$ o par. **Em nenhuma altura pode ocorrer a forma**

\[
 J=2^\beta q^\eta,\qquad W=2^\delta,\qquad L=q^\gamma,
 \qquad q\text{ primo ímpar},\quad \beta,\eta,\delta,\gamma\ge1.
\]

A base $q$ pode variar com a altura. O caso é distinto daquele em que os dois fatores superiores compartilham a base ímpar. [Outras configurações do suporte primo](../TresPrimosNoProduto.md)

## Desigualdades de um encontro genuíno

O único encontro na cobertura conhecida tem $h=2$. Acima dela, as cotas para as somas reais no extremo inferior $B$ e no extremo primo $p$ dão, para $h=1$,

\[
 J>116,\qquad 2J<L,W<J\sqrt J,\qquad
 \left|F-1\right|\le \frac{3\log J}{J},\qquad F=16LW/J^3.
\]

Também $F>1$. De fato, $s=T(t)/U=((J-1)^2-G^{-2})/(4J)\ge(J-2)/4$. Pelas cotas recíprocas no extremo inferior e no superior, $\Delta=V/T(t)-s>\log5-.02>3/2$. Como $LW=J s(s+\Delta)$, resulta $F>(J-2)(J+4)/J^2>1$. [Cotas geométricas e recíprocas](../../../PrimePowerShare.md) · [Cobertura contínua](../../../ContinuousCoverage36200.md)

Ponha $A=2^\beta$, $k=2\gamma-3\eta$ e $\varepsilon=1$ se $L=E$, ou $-1$ se $L=D$. A identidade aditiva dá

\[
 L-W=\varepsilon(J-1),\qquad q^\eta\mid(2^\delta-\varepsilon),
 \qquad q^\gamma+\varepsilon=2^\delta+\varepsilon J.
\]

Como $W>2J$, temos $\delta>\beta$ e, portanto, $2^\beta\mid q^\gamma+\varepsilon$. Segue

\[
 A\le(q+1)\gamma. \tag{1}
\]

Para $\gamma$ ímpar, $v_2(q^\gamma\pm1)=v_2(q\pm1)$ pela fatoração com cofator ímpar. Para $\gamma$ par, o sinal positivo dá valuação um e o negativo dá $v_2(q-1)+v_2(q+1)+v_2(\gamma)-1$. Um dos primeiros dois termos vale um; o outro fornece uma potência de dois de tamanho no máximo $q+1$. Isso prova (1) em todos os casos.

## Exclusão acima de $2^{22}$

Para $J\ge2^{16}$ a nota anterior prova $|M+16\varepsilon|<1$ para $M=(L/J-\varepsilon)(J^3/L^2-16)$. Como $L/J\ge\sqrt{J-4}/4-1/2>\sqrt J/4-3/4$, temos $L/J-\varepsilon>\sqrt J/5$. Logo

\[
 \left|\frac{A^3}{q^k}-16\right|=\left|J^3/L^2-16\right|<\frac{85}{\sqrt J}<\frac{100}{\sqrt J}. \tag{2}
\]

Se $k\le0$, o primeiro quociente de (2) é um inteiro diferente de 16. Para $k=0$, isso segue de $3\beta\ne4$; para $k<0$, segue do fator ímpar $q$. A distância de 16 em (2) é menor que um, logo $k\ge1$. Também $A^3/q^k>8$ e $|A^3-16q^k|\ge1$, então $\sqrt J<100q^k<100A^3/8$. Usando (1) e $q+1\le4q/3$,

\[
 q^{\gamma-9}<\frac{10^6}{512}(4\gamma/3)^9,
\]

pois $q^\gamma=L<J^{3/2}$. Para $\gamma=51$ a desigualdade falha mesmo com $q=3$. A razão $3^{\gamma-9}/\gamma^9$ cresce para $\gamma\ge51$, de modo que $\gamma\le50$ e $1\le k\le97$. [Identidade do inteiro próximo e cota explícita](../TresPrimosNoProduto.md)

Agora defina $v=W/L$ e $r=16L^2/J^3=q^k/2^{3\beta-4}$. Para $J\ge2^{16}$ valem

\[
 \frac{3}{\sqrt J}<|v-1|<\frac{5}{\sqrt J},\qquad |r-1|<\frac7{\sqrt J}.
\]

A primeira dupla desigualdade segue de $|v-1|=(J-1)/L$ e $\sqrt J/4-3/4<L/J<\sqrt J/4+1$. A segunda vem de (2), já que $J^3/L^2>15$. Pelo teorema do valor médio,

\[
 \frac{2.9}{\sqrt J}<|\log v|<\frac6{\sqrt J},\qquad |\log r|<\frac8{\sqrt J}.
\]

Mas $v^k r^\gamma=2^{k\delta-\gamma(3\beta-4)}$ é potência inteira de 2. Para $J\ge2^{22}$, seu logaritmo tem módulo menor que $(6\cdot97+8\cdot50)/\sqrt J\le982/2048<\log2$. Portanto $v^k r^\gamma=1$ e $F=vr=v^{1-k/\gamma}$. Se $k=\gamma$, isso dá $F=1$, impossível. Caso contrário, $1/50\le|1-k/\gamma|<1$, porque $k=2\gamma-3\eta$. Assim

\[
 |F-1|\ge (1-6/256)\frac{2.9}{50\sqrt J}>\frac1{20\sqrt J},
\]

usando $|e^z-1|\ge e^{-|z|}|z|$ com $z=(1-k/\gamma)\log v$. A cota superior $3\log J/J$ contradiz essa desigualdade, pois $60\log J<\sqrt J$ em $J\ge2^{22}$. A comparação vale no extremo inferior com $\log2<0.7$, e $\sqrt J/\log J$ cresce depois. Logo qualquer caso restante deve ter $116<J<2^{22}$.

## Verificação finita em duas ordens

Como $W<J^{3/2}<2^{33}$, basta $\delta\le32$. A primeira enumeração fatora os 64 ímpares $2^\delta-\varepsilon$, enumera os possíveis divisores $q^\eta$ e completa $J=2^\beta q^\eta$. Ela aplica $2J<L,W<J\sqrt J$ por comparações inteiras, com $L=W+\varepsilon(J-1)$. A segunda enumeração começa pelos primos $q$ até $2^{21}$, obtém $J$ e as potências $L=q^\gamma$, e testa se $W=L-\varepsilon(J-1)$ é potência de dois. Uma retém 543 tuplas de tamanho antes da condição de potência de $L$. A outra testa 331.717 fatores inferiores. Elas devolvem exatamente as mesmas duas formas.

| $q$ | $J$ | $L$ | $W$ | $F$ |
|---:|---:|---:|---:|---:|
| 19 | 152 | 361 | 512 | $16/19$ |
| 113 | 3.616 | 12.769 | 16.384 | $8/113$ |

Ambas têm $F<1$. Execute `node check_mixed.js mixed.json` nesta pasta para conferir as comparações racionais do teto e a lista exata nas duas ordens. [Verificador](check_mixed.js) · [Resultado JSON](mixed.json)
