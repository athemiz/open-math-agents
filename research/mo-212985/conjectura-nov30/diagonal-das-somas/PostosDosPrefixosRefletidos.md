# Postos dos prefixos primos refletidos na diagonal

Escreva \(T(n)=n(n+1)/2\), \(P(n)=\sum_{q\le n,\ q\text{ primo}}q\) e \(C(n)=T(n)-P(n)\). Suponha a diagonal genuína \(Y=P(p)=C(B)\), com \(p\) primo, \(B\) não primo e \(L=\log B>31.4\). Ponha \(U=P(B)\). Seja \(p_j\) o primo de posto \(\pi(p)+j\). A reflexão em massa fixa é \(P(p_j)\mapsto T(B)-P(p_j)\). No centro ela dá o prefixo primo genuíno \(U\).

**Na janela de postos \(|j|\le\lfloor(16/25)L^{5/4}\rfloor\), no máximo um posto além de zero tem um reflexo que também é prefixo primo.** Em particular, os postos imediatamente anterior e posterior não podem ambos ter reflexos primos. O resultado vale sem hipótese de que alguma das massas da diagonal seja triangular.

Mais precisamente, para \(0<|j|\le L^{5/4}\), suponha que exista primo \(r_j\) com \(P(r_j)=T(B)-P(p_j)\). Então \(a_j=|\pi(r_j)-\pi(B)|\) satisfaz

\[
 a_j\equiv |j|\pmod2,\qquad
 \left|\frac{a_j}{|j|}-\frac pB\right|<\frac{2.37}{L^{5/2}}.           \tag{1}
\]

Para \(j<0\), a razão é estritamente menor que \(p/B\), e para \(j>0\) é estritamente maior. Se dois postos distintos \(j,k\) têm reflexos primos, então

\[
                      \operatorname{lcm}(|j|,|k|)>.42L^{5/2}.           \tag{2}
\]

## As duas faixas de primos

Usamos \(5B<p<1.05B\sqrt L\), \(Y>.48B^2\) e \(U>B^2/(2L)\). Para \(v=\log s\ge30\), as cotas de Axler dão \(1/v<2P(s)/s^2<1.02/v\) e

\[
 v-.52<Z(s)<v-.50,\qquad
 |Z(s)-(v-.5-.25/v)|<1.01/v^2,\qquad Z(s)=T(s)/P(s).
\]

A última desigualdade vem de inverter as duas cotas de quatro termos de Axler. A prova anterior vale já em \(v=30\), pois \(.95+.7875/30+.33125/30^2<1\) e \(9!/30^6<.001\). [Axler, teoremas 1.1 e 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf) · [Cotas de altura](../divisores-nos-centros/DoisDivisoresNaTravessia.md) · [Inversão explícita](PassosEmPostosDistintos.md#as-médias-dos-blocos-primos)

Vale \(B>5000L^{23/4}\). De fato \(e^L/L^{23/4}\) é crescente para \(L\ge31\), e em 31 temos \(e^{31}>(8/3)^{31}>5000\cdot32^6>5000\cdot31^{23/4}\).

Para \(w=\log p<2L\), temos \(P(p/2)<.27P(p)\) e \(P(2p)>3P(p)\), pela cota simples de Axler. Logo \((p/2,p]\) e \((p,2p]\) contêm mais de \(.365p/w\) e \(p/(2w)\) primos, respectivamente. Ambas as contagens superam \(L^{5/4}\). Para \(|j|\le L^{5/4}\), segue \(p/2<p_j\le2p\) e, pondo \(\delta_j=P(p_j)-Y\),

\[
                  |\delta_j|\le2L^{5/4}p<2.1B L^{7/4}.                 \tag{3}
\]

Para \(d=\log(p_j/p)\), a identidade \(T(p_j)/T(p)=(1+\delta_j/Y)Z(p_j)/Z(p)\) implica

\[
 2|d|<1.001|d|/L+2.023/L^3,
 \qquad\text{logo}\qquad |\log(p_j/p)|<1.04/L^3.                       \tag{4}
\]

Com efeito, \(|\delta_j|/Y<.001/L^3\) por (3), \(Z(p_j),Z(p)>L\) e o recorte fino de \(Z\) dá \(|Z(p_j)-Z(p)|<1.001|d|+2.02/L^2\). O outro erro na comparação com \(2d\) vem de \(\log(1+1/p_j)-\log(1+1/p)\), de módulo menor que \(2/p<.001/L^3\).

No lado inferior, qualquer primo \(r\) que integre um dos blocos refletidos satisfaz \(|P(r)-U|\le|\delta_j|\). Como \(P(B/2)<.27U\), \(P(2B)>3U\) e \(|\delta_j|/U<4.2L^{11/4}/B<.001/L^3\), necessariamente \(B/2<r<2B\). Ponha \(d=\log(r/B)\). Agora \(\min(Z(r),Z(B))>.95L\), porque \(\log r>L-1\) e \(L-1.52>.95L\). O recorte fino e a derivada de \(v-.5-.25/v\) dão \(|Z(r)-Z(B)|<1.001|d|+2.02/(L-1)^2\). Aplicando logaritmos a \(T(r)/T(B)=(P(r)/U)Z(r)/Z(B)\), deduzimos

\[
 \left(2-\frac{1.001}{.95L}\right)|d|
 <\frac{1}{L^3}\left(\frac{2.02}{.95(1-1/L)^2}+.003\right).
\]

Aqui \(|\log(P(r)/U)|<.002/L^3\), e o termo devido a \((1+1/r)/(1+1/B)\) é menor que \(2/B<.001/L^3\). A razão entre o coeficiente à direita e o coeficiente de \(|d|\) é decrescente em \(L\) e menor que 1.2 em \(L=31.4\). Portanto todo primo nesses blocos inferiores pertence ao intervalo explícito

\[
                 B\exp(-1.2/L^3)<r<B\exp(1.2/L^3).                    \tag{5}
\]

## Ordem das razões e separação racional

O reflexo genuíno equivale à igualdade de blocos \(|P(r_j)-U|=|P(p_j)-Y|\), de comprimentos \(a_j,|j|\). Todos os termos são primos ímpares, logo os comprimentos têm a mesma paridade. A razão \(a_j/|j|\) é a média do bloco superior dividida pela média do inferior. Por (4)–(5), ela é \(p/B\) vezes um fator entre \(\exp(-2.24/L^3)\) e \(\exp(2.24/L^3)\). Como \(\exp(2.24/L^3)-1<2.25/L^3\) e \(p/B<1.05\sqrt L\), o erro em (1) é na verdade menor que \(2.3625/L^{5/2}\).

Essas razões são estritamente crescentes na lista de postos que têm reflexo. Em postos negativos, avançar \(j\) remove os menores primos do bloco superior e os maiores do inferior. A média superior aumenta e a inferior diminui. Em postos positivos, avançar \(j\) acrescenta os maiores primos no superior e os menores no inferior, com o mesmo efeito sobre as médias. Entre um posto negativo e um positivo, a razão do primeiro é menor que \(p/B\), pois sua média superior é no máximo \(p\) e sua média inferior é maior que \(B\). A do segundo é maior que \(p/B\), pois sua média superior é maior que \(p\) e a inferior é no máximo \(B\).

Se existem dois reflexos, as razões são distintas e ambas têm a forma \(1+2s/|j|\) com \(s\) inteiro. A separação mínima é então \(2/\operatorname{lcm}(|j|,|k|)\). Com a cota superior \(4.725/L^{5/2}\) para a distância entre as razões, isso dá (2), pois \(2/4.725>.42\). Na janela do enunciado o mínimo múltiplo comum é no máximo \((16/25)^2L^{5/2}<.42L^{5/2}\).

## O que acontece com um só primo

Os vizinhos imediatos não produzem a quadratura deslocada na coordenada com \(U\). Com efeito, \(P(p_{-1})+U=T(B)-p\) e \(P(p_1)+U=T(B)+p_1\). Ambas as massas são positivas e menores que \(T(2B)\), por \(p_1<2p<2.1B\sqrt L\). Se uma delas fosse \(T(b)\), teríamos \(|b-B|(b+B+1)=2p\) ou \(2p_1\), com ambos os fatores positivos e menores que \(5B<p\). Isso é impossível. Quando \(Y\) também é triangular, o mesmo argumento vale na coordenada sem \(U\), substituindo \(B\) pelo índice triangular de \(Y\). Assim a condição de quadratura deslocada só pode usar distâncias de pelo menos dois postos a partir de um triplo. [Diferenças primas entre triangulares](../../difference243_prime_power_differences.md)

## Um controle exato

Para \(Y=28\), \(p=11\), \(B=9\), \(U=17\), temos \(T(B)=45\). O predecessor superior \(7\) tem prefixo 17, cujo reflexo é 28. O sucessor \(13\) tem prefixo 41, cujo reflexo é 4, estritamente entre \(P(2)=2\) e \(P(3)=5\). A restrição analítica se refere às alturas \(L>31.4\), e o exemplo pequeno ilustra a distinção entre os dois lados. A prova limita os postos de reflexos genuínos e deixa em aberto se uma diagonal individual com massa triangular pode existir acima de 28. [Controle das somas e dos primos vizinhos](check_diagonal_examples.py)
