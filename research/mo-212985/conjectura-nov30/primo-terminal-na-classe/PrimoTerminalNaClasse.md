# Quando o primo terminal divide a classe de duas formas quadradas

Seja \(S=P(p)=T(t)=C(B)\) um encontro triplo, com \(p\) primo e \(B\) o último não primo. Ponha \(g=\gcd(2t+1,2B+1)\), \(a=(2t+1)/g\), \(b=(2B+1)/g\), e considere
\[
A=2a^2-b^2,\qquad C=2b^2-a^2,\qquad H=9b^2-8a^2,\qquad d=\operatorname{sf}(ACH).
\]
**Se duas das três formas são quadradas e \(p\mid d\), então \(\log B>10^{259}\).** Há \(O(\sqrt{\log N})\) encontros triplos nesse ramo com \(p\le N\). As duas conclusões valem para \(d\) composto com qualquer número de fatores. [As três formas](../cinco-termos-reais/CincoTermos.md) · [Certificado das direções com duas formas quadradas](../quatro-quadrados-variaveis/ClassesPrimas.md)

## O fator primo terminal determina o corte

As formas \(A,C\) não podem ser ambas quadradas, pois \(A,a^2,b^2,C\) seriam quatro quadrados distintos em progressão aritmética. Assim \(H\) e exatamente uma de \(A,C\) são quadradas. Denote a forma restante por \(F\), com \(d=\operatorname{sf}(F)\). Para \(L=\log B>31.4\), valem \(p>5B\) e \(t>.98B\). Em particular \(a/b>49/50\), \(2B+1<(201/100)B\), e
\[
0<F\le C<\bigl(2-(49/50)^2\bigr)b^2<5B^2/g^2.
\]
Se \(p\mid d\), então \(F/p<B/g^2<p\). Logo \(p\) ocorre em \(F\) com expoente um e é seu maior fator primo. Todos os outros fatores primos de \(F\) são menores que \(B/g^2\), portanto entram no prefixo inferior genuíno \(P(B)\). Uma direção admissível \((a,b)\) determina \(p\) como o maior fator de \(F\). Uma vez conhecido \(p\), o valor \(P(p)\) fixa \(t\) e fixa \(B\) porque \(C(B)\) cresce estritamente nos cortes não primos. [Cotas explícitas para \(p,t,B\)](../divisores-nos-centros/DoisDivisoresNaTravessia.md#cotas-de-altura-usadas-no-critério-uniforme)

Nas duas curvas \(E_k:y^2=(x+2k)(x+k)(x+2)\), para \(k=9\) quando \(F=A\) e \(k=10\) quando \(F=C\), a abscissa da direção determina \(b/a\). Escreva \(Q=nG_k+T\), com \(T\in E_k[2]\). As alturas certificadas dão \(0.7n^2\le 2\log B+\log180+10/3\). Para \(p\le N\) isso deixa \(O(\sqrt{\log N})\) escolhas de \(n\), e duas curvas com quatro possibilidades de \(T\) cada. O fator primo máximo fixa no máximo um encontro por direção. O certificado geral cobre os cortes com \(L\le31.4\), onde o único encontro triplo é 28, com \(d=145337\) e \(p=11\nmid d\). [Geradores saturados e alturas](../quatro-quadrados-variaveis/AlturasDosGeradores.md) · [Certificado geral](../fronteira-328/FronteiraContinua.md)

Também há uma cota de altura na outra direção. De \(5B<p\le F<1.04b^2\) temos \(B<b^2\). Por coprimalidade, o denominador reduzido da abscissa \(18(b^2-a^2)/a^2\) para \(k=9\) é pelo menos \(a^2/18\). Para \(k=10\), o denominador reduzido de \(20(b^2-a^2)/A\) é pelo menos \(A/20\). Como \(a/b>49/50\), ambos são maiores que \(b^2/e^4\). Então \(h(x)>\log B-4\), e \(h(x)-17\le2\widehat h(Q)\) dá \(\log B<2\widehat h(G_k)n^2+21\). Em altura não limitada, \(\log B\asymp n^2\) nesse ramo. A estimativa real \(\|(n-1)\alpha_k\|\asymp1/\log B\) exige que \((n-1)^2\|(n-1)\alpha_k\|\) fique entre duas constantes positivas. [Aproximação pelo logaritmo elíptico real](../quatro-quadrados-variaveis/ClassesPrimas.md#alturas-além-do-certificado)

No intervalo \(31.4<L\le10^{259}\), a única direção de duas formas quadradas que sobrevive ao certificado é \((a,b)=(883119105289,888388693921)\), com \(F=C\). Mas
\[
 \frac{T(B)}{P(B)}=\frac{b^2-g^{-2}}{b^2-a^2}\ge\frac{b^2-1}{b^2-a^2}>80,
 \qquad C=798569588846876576934961<2^{80}.
\]
A cota \(T(B)/P(B)<L-.50\) implica \(B>e^{80}>2^{80}>F\). Logo \(p>5B\) não divide \(F\) nessa direção, o que prova a exclusão no intervalo inteiro. [Certificado das duas progressões](../quatro-quadrados-variaveis/ClassesPrimas.md#índices-pequenos) · [Cotas recíprocas da soma prima](../diagonal-das-somas/PassosEmPostosDistintos.md#as-médias-dos-blocos-primos)

## Duas condições de divisibilidade por quatro

Em \(E_k\), ponha \(Q_0=(0,2k)\) e \(G_k=(2-2k,2k-4)\). As três razões de quadrados da progressão dão a mesma classe de Kummer para \(Q\) e \(Q_0\). Logo \(Q-Q_0\in 2E_k(\mathbb Q)\), e o posto um certificado dá \(Q-Q_0=2mG_k\). Reduza módulo \(p\), com \(p\mid d\). Como \(p>5B\), os centros e os denominadores da progressão são unidades módulo \(p\) e a curva tem boa redução. Se \(Q-Q_0\in4E_k(\mathbb F_p)\), quaisquer metades de \(Q,Q_0\) diferem por um ponto de \(2E_k(\mathbb F_p)+E_k[2]\). Se a primeira coordenada de Kummer de toda a 2-torção é quadrada, as primeiras coordenadas das duas metades têm o mesmo caráter quadrático. [O cosseno das progressões](../quatro-quadrados-variaveis/PostosEJanelas.md) · [Bekker e Zarhin, fórmulas de divisão por dois](https://arxiv.org/abs/1702.02255)

Para calcular essa coordenada, escreva \(E:y^2=\prod_i(x-e_i)\) e escolha \(r_i^2=x(Q)-e_i\) com \(r_1r_2r_3=-y(Q)\). A abscissa de uma metade é \(x(Q)+\sum_{i<j}r_i r_j\), e sua primeira coordenada de Kummer é \((r_1+r_2)(r_1+r_3)\) quando esse produto é não nulo.

### Ramo \(F=A\)

As condições \(p\mid A\), \(C,H\) quadradas dão \((2/p)=(3/p)=(5/p)=1\). Suponha ainda \((-7/p)=1\). O ponto \(G_9\) tem coordenadas de Kummer \((2,-7,-14)\), todas quadradas, logo \(2mG_9\in4E_9(\mathbb F_p)\). A primeira coordenada para a 2-torção de abscissas \(-18,-9,-2\) é, respectivamente, \(144,9,16\), todas quadradas.

A condição \(A\equiv0\pmod p\) reduz \(Q\) a \(R=(18,\pm36\sqrt{15})\). Para a metade de \(Q_0\) use \((-3\sqrt2,3,\sqrt2)\). Para a metade de \(R\) use \((-6,3\sqrt3,2\sqrt5)\) com o sinal correspondente de \(y(R)\). Trocar o sinal das três raízes muda o sinal de \(y(R)\) e preserva a abscissa da metade. As duas coordenadas calculadas são \(6(2-\sqrt2)\) e \(6(2-\sqrt3)(3-\sqrt5)\). Os fatores \(2-\sqrt3\) e \(3-\sqrt5\) são os quadrados de \((\sqrt6-\sqrt2)/2\) e \((\sqrt{10}-\sqrt2)/2\). Resta a condição de que \(2-\sqrt2\) seja quadrado. Se \(\zeta\) tem ordem 16, os valores \(2\pm\sqrt2\) são os quadrados de \(\zeta+\zeta^{-1}\) e \(\zeta^3+\zeta^{-3}\), até a escolha do sinal de \(\sqrt2\). Portanto a condição equivale a **\(p\equiv\pm1\pmod{16}\)**. De fato, \(\zeta^p+\zeta^{-p}=\zeta+\zeta^{-1}\) equivale a \(\zeta^p\in\{\zeta,\zeta^{-1}\}\), e a mesma equivalência vale para \(\zeta^3\).

### Ramo \(F=C\)

Aqui \(p\mid C\), com \(A,H\) quadradas, dá \((2/p)=(3/p)=(-7/p)=1\). Suponha ainda \((5/p)=1\). As classes de Kummer de \(G_{10}\) e da 2-torção em \(-20\) são \((2,-8,-16)\) e \((180,-10,-18)\), iguais sobre \(\mathbb F_p\). Assim \(2mG_{10}\in4E_{10}(\mathbb F_p)\). As primeiras coordenadas da 2-torção são \(180,10,18\), todas quadradas.

O ponto \(Q\) reduz a \(R=(-20/3,\pm(20/9)\sqrt{-42})\). Para \(Q_0\) tome \((-2\sqrt5,\sqrt{10},\sqrt2)\). Para \(R\) tome \((-2\sqrt{30}/3,\sqrt{30}/3,\sqrt{-42}/3)\) com o sinal correspondente de \(y(R)\). As primeiras coordenadas das metades são \((2-\sqrt2)(10-\sqrt{10})\) e \((2/3)(10-\sqrt{-35})\), com as escolhas coerentes de radicais. A condição necessária é que **\((10-\sqrt{-35})(2-\sqrt2)(10-\sqrt{10})\) seja quadrado**. Os produtos de cada fator pelos seus conjugados são, respectivamente, \(135,2,90\), todos quadrados locais. Portanto a condição independe das escolhas de sinais. O primo 71 satisfaz as hipóteses elementares e falha nos dois ramos. O primo 239 satisfaz \(p\equiv-1\pmod{16}\) e falha no caráter do ramo \(F=C\). [Verificador dos resíduos](conferir_residuos.py)

A contagem usa \(p\mid d\) para recuperar \(p\) da direção. As duas condições de divisibilidade por quatro também valem para outros primos de boa redução que dividam a forma indicada. A hipótese de ramificação do terminal permanece adicional, assim como a hipótese das duas formas quadradas.
