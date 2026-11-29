# Altura efetiva para produto primitivo ímpar com dois primos

Seja $Y=T(t)=C(B)=P(p)$ uma coincidência genuína e $G$ o máximo divisor comum de $B-t,B+t+1,p-t,p+t+1$. Denote por $h,J,D,E$ os quatro fatores após dividir por $G$. Ponha $R=J/h$ e $Q=hJDE/4$. Suponha que $Q$ seja ímpar e tenha exatamente dois divisores primos distintos $a<b$. O argumento anterior exclui $h\ge3$. Para $h=1,2$, a prova abaixo dá um limite efetivo uniforme $\log R<10^{16}$. A enumeração inteira exclui a faixa $a\ge2^{23}$. Na outra faixa, frações contínuas dão $J<2^{48}$ quando $h=1$ e $J<2^{64}$ quando $h=2$. [Fatores e resultados anteriores](../TresPrimosNoProduto.md) · [Estimativas da altura](../../../PrimePowerShare.md)

## Eliminação de uma base

As duas fatorações $hJ$ e $DE$ têm exatamente um fator par cada, de valuação diádica um pois $Q$ é ímpar. As quatro coordenadas são primitivas e $h+E=J+D$, logo nenhum primo divide três delas. Além da cobertura finita, as estimativas para uma coincidência genuína dão

$$
 R>116,\qquad 2J<D<E<J\sqrt R,\qquad E-D=J-h,\qquad
 F=\frac{16hDE}{J^3},\quad |F-1|\le\frac{3\log R}{R}.
$$

Para $R\ge2^{16}$, vale também $D/J>\sqrt R/5$. Pondo $V=E/D$,

$$
 \frac{1-1/R}{\sqrt R}<\log V<\frac{5}{\sqrt R},\qquad
 |\log F|\le\frac{6\log R}{R},\qquad |\log F|<\log V. \tag{1}
$$

A cota inferior usa $\log(E/D)\ge(E-D)/E$. Para a última desigualdade, $12\log R/\sqrt R<1$ nessa faixa. [Estimativas geométricas](../TresPrimosNoProduto.md)

Para $c\in\{2,a,b\}$, sejam $v_c=\nu_c(V)$ e $f_c=\nu_c(F)$, usando valuações também para racionais positivos. Temos $v_2=\pm1$, e $f_2=2$ se $h=1$ ou $f_2=6$ se $h=2$. Elimine $b$ pela combinação

$$
 \Xi=f_b\log V-v_b\log F=n\log 2+m\log a,\qquad
 n=v_2 f_b-f_2 v_b,\quad m=v_a f_b-f_a v_b. \tag{2}
$$

Escreva $M=\log_2 J$ e $L_b=\log_2 b$. Se $j,d,e$ são as valuações em $b$ de $J,D,E$, então $0\le j\le M/L_b$ e $0\le d,e<3M/(2L_b)$. Como $f_b=d+e-3j$ e $v_b=e-d$, segue $|f_b|\le3M/L_b$ e $|v_b|\le3M/(2L_b)$. Se $h=1$, as duas possibilidades de $n$ são $3d-e-3j$ e $d-3e+3j$. Se $h=2$, são $7d-5e-3j$ e $5d-7e+3j$. Por isso

$$
 |n|\le\frac{M}{L_b}\begin{cases}9/2,&h=1,\\21/2,&h=2.\end{cases}
 \qquad |\Xi|<\frac{23M}{L_b\sqrt J}. \tag{3}
$$

Para a segunda cota, (1) dá $|\Xi|\le(M/L_b)(15/\sqrt R+9\log R/R)$. Usa-se $9\log R/\sqrt R<1$ para $R\ge2^{16}$ e $16\sqrt2<23$. As mesmas estimativas valem se trocarmos as duas bases ímpares.

A forma $\Xi$ é não nula. Com efeito, $\Xi=0$ implica $n=m=0$ por fatoração única. Se $v_b=0$, então $f_b=0$ e $e=d$, $2d=3j$. Ou os três expoentes são zero, caso em que $b\nmid Q$, ou os três são positivos, contrariando a primitividade. Se $v_b\ne0$, então $f_b/v_b=f_2/v_2$, e (2) dá $|\log F|=f_2\log V$, contra (1).

Toda forma não nula $n\log2+m\log a$ satisfaz $|n\log2+m\log a|\ge2^{-|n|-1}$. Se os sinais se opõem, inverta a razão se necessário para escrever o logaritmo, em módulo, como $|\log(A/2^{|n|})|$ com $A$ inteiro. O menor afastamento não nulo é pelo menos $\log(1+2^{-|n|})\ge2^{-|n|-1}$. Para sinais iguais ou um expoente nulo, basta $\log 2>1/2$.

Se $b\ge2^{23}$, (3) dá $|\Xi|<M2^{-M/2}$ e $|\Xi|\ge \tfrac12 2^{-21M/46}$. São incompatíveis para $M\ge230$, pois $2M<2^{M/23}$ em $M=230$ e o quociente da direita pela esquerda cresce após esse ponto. Assim $J<2^{230}$ quando $b\ge2^{23}$. Para $h=1$ a mesma comparação já exclui $M\ge23$, pois $2M<2^{7M/23}$ nessa faixa.

## Limiar uniforme para as bases restantes

Suponha $b<2^{23}$ e $R\ge2^{16}$. A estimativa real de Matveev, em $\mathbb Q$, aplica-se a $V-1=2^{v_2}a^{v_a}b^{v_b}-1>0$. Retire os termos com expoente zero. O produto das alturas logarítmicas é menor que $23^2$, pois $\log 2<1$ e $\log a,\log b<23$. As bases restantes são racionais positivas. Com $u=\log R$, todos os expoentes têm módulo menor que $4u$, pois $E<2R^{3/2}$ e $\log2>1/2$. Pode-se tomar $8\cdot10^{13}>1.4\cdot30^6\cdot3^{4.5}\cdot23^2$. Portanto

$$
 u/2-\log5<8\cdot10^{13}(1+\log(4u)).
$$

Em $u=10^{16}$ a desigualdade já falha, e a diferença entre esquerda e direita cresce a partir daí. Logo $u<10^{16}$. Para $b\ge2^{23}$ a seção anterior dá um limite muito menor. De $\log B-1.52<R/4$ obtém-se uma cota efetiva uniforme também para a altura original $B$. [Matveev, teorema original](https://www.mathnet.ru/eng/im314) · [Formulação multiplicativa, Teorema 2.1](https://doi.org/10.1016/j.jnt.2020.05.005)

## Enumeração quando as duas bases são grandes

Suponha $a,b\ge2^{23}$. A parte ímpar de $J$ é maior que um, logo $M>23$. Para $h=1$, (3) e a comparação já feita excluem esse caso. Para $h=2$ temos $23<M<230$. Elimine uma base por (2). A cota $|\Xi|<M2^{-M/2}$ implica que $n,m$ são não nulos e têm sinais opostos. Como $|n|<105$ e $a\ge2^{23}$, resulta $|m|\le4$. Escreva $k=|m|$ e $w=|n|$. A base $a$ está perto de $A=2^{w/k}$, pois $|\log(a/A)|<M2^{-M/2}/k$. Segue

$$
 |a-A|<\frac{2M}{k}2^{-M/2+21M/(46k)}.
$$

Para $k=1$ o lado direito é $2M2^{-M/23}<30$. Para $k\ge2$ é no máximo $M2^{-25M/92}<1$ para $M\ge23$. Basta gerar os ímpares com distância inferior a 30 a $2^w$ para $1\le w\le105$, e o piso e o teto de $2^{w/k}$ para $2\le k\le4$. Repetir a eliminação simetricamente dá a mesma lista para $b$.

O verificador gera essa lista por raízes inteiras, descarta candidatos abaixo do limiar ou com pequeno divisor primo e percorre todos os pares coprimos restantes. Pode manter candidatos compostos, pois o conjunto só precisa conter todas as bases possíveis. Para cada parte ímpar de $J<2^{230}$, a desigualdade necessária de $F$ com $\log R<0.7\operatorname{bitlen}(J)$ dá um intervalo inteiro de $D$ pela raiz de $D(D+J-h)$. O programa considera $D$ ímpar ou com valuação diádica um e recupera $E=D+J-h$. Há 473 possíveis bases, 111.549 pares coprimos e 1.433.903 escolhas de $J$. Em cada intervalo, a lista de inteiros $D$ cuja parte ímpar usa as duas bases permitidas ou um subconjunto delas é vazia. [Verificador](check_large_bases.py) · [Relatório](large-bases.json)

    python -B check_large_bases.py

## Redução da altura quando a menor base é pequena

Para cada primo ímpar $a<2^{23}$, calcule separadamente a separação de $n\log2+m\log a$. Começamos com $|n|\le10^{17}$, pela cota $\log R<10^{16}$, $\log b\ge\log5>1.5$ e (3), ou pela cota $M<230$ quando $b\ge2^{23}$. Seja $N$ a cota corrente para $|n|$, $\alpha=\log2/\log a$ e $C=10^{70}$. O logaritmo decimal, com 80 algarismos e arredondamento correto, dá um inteiro $s$ tal que $|s/C-\alpha|<2/C$ depois da divisão e do truncamento. Os logaritmos envolvidos estão entre $1/2$ e 23, de modo que o erro da divisão antes do truncamento é menor que $10^{-75}$. [Documentação de Decimal.ln](https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln)

O verificador busca uma fração reduzida $p/q$ entre os convergentes de $s/C$ e certifica, com inteiros,

$$
 q>N,\qquad 2N\bigl(|qs-pC|+2q\bigr)<C.
$$

Se $0<|n|\le N$, então $|np/q+m|\ge1/q$, pois $q\nmid n$. A segunda desigualdade garante que trocar $p/q$ por $\alpha$ custa menos que $1/(2q)$. Assim $|n\log2+m\log a|>1/(2q)$, pois $\log a>1$. Para $n=0$ segue o mesmo pela não nulidade. Ponha $k=\max(2,\lfloor\log_2 a\rfloor)\le L_b$. Um inteiro par $M_0\ge18$ com $46qM_0<k2^{M_0/2}$ contradiz (3) para todo $M\ge M_0$, pois $M2^{-M/2}$ decresce. A cota $M<M_0$ permite reduzir $N$ com (3), reiniciando a busca até estabilizar. O teste inteiro acima certifica cada aproximação usada, sem depender de uma hipótese sobre o tamanho dos quocientes parciais.

O replay cobre os 564.162 primos ímpares abaixo de $2^{23}$. O maior $M_0$ é 48 para $h=1$ e 64 para $h=2$. Para $J\ge2^{24}$, somente os pares $[a,M_0]$ do mapa com $M_0>24$ podem ocorrer. [Verificador de frações contínuas](check_small_base.py) · [Mapa dos limiares](height-exceptions.json)

## Ramo com a menor base sustentando o fator inferior

Suponha $a<2^{23}$, $J\ge2^{24}$, que a parte ímpar de $J$ seja uma potência de $a$, e que $b$ divida os dois fatores superiores. Um dos fatores superiores é puro em $b$, pois $a$ não pode dividir $J,D,E$. Se os dois fossem puros em $b$, a razão entre o fator superior par e o ímpar seria $2b^r$ para algum inteiro $r$. Ela seria pelo menos 2 ou no máximo $2/3$, incompatível com $1<E/D<3/2$. Portanto o outro fator superior contém ambas as bases. Para o fator puro $W=cb^w$ com $c\in\{1,2\}$, temos $b\mid E-D=J-h$. Isso força $w\ge2$, pois $cb\le2(J-h)<2J<W$.

Para cada $J$ permitido pelo teto adaptativo, calcule o intervalo inteiro de $D$ com a mesma raiz quadrática da enumeração anterior. Escolha $W=D$ ou $W=E$, dividindo seu intervalo pelo coeficiente diádico escolhido. Cada expoente $w\ge2$ dá um intervalo de bases inteiras por raízes $w$-ésimas exatas. Teste $b\mid J-h$, a paridade e se o outro fator superior tem somente os fatores exigidos. Manter bases $b$ compostas só amplia a lista. [Verificador](check_pure_lower.py) · [Relatório](pure-lower.json)

Para $h=1$, o replay percorre 158 escolhas de $J$ e encontra 38 bases inteiras nos intervalos de raiz. Para $h=2$, são 3.041 escolhas e 594 bases inteiras. Nenhuma dessas bases divide o $J-h$ correspondente.

    python -B check_pure_lower.py --write-exceptions height-exceptions.json
