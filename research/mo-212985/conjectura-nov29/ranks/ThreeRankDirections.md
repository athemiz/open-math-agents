# Direções dos três índices na mesma escala de massa

Seja \(B_0=45\,500\,250\,000\,000\). Interpole as somas dos primeiros primos e dos primeiros não primos linearmente nos números de parcelas, começando cada soma em zero. Denote por \(i(y)\) e \(j(y)\) os inversos dessas interpolações no valor real \(y\), e ponha

\[
 A=\sqrt{8y+1},\qquad H_\lambda(y)=\frac{A-\lambda j(y)}{i(y)} .
\]

Sem hipótese sobre os zeros de zeta, em todo \(y\ge C(B_0)\) o quociente \(j(y)/i(y)\) é estritamente crescente. As funções \(H_\lambda\) são estritamente crescentes para \(\lambda\le1\) e estritamente decrescentes para \(\lambda\ge2\). Em particular, um encontro triplo nessa faixa é o único com qualquer um dos seus quocientes \((2t+1-j)/i\) ou \((2t+1-2j)/i\). Ao longo da faixa,

\[
 \frac{9}{10\sqrt{\log b}}<H_2(y)<\frac{6}{5\sqrt{\log b}},
 \qquad H_2(y)<\frac15 ,
\]

onde \(b\) é o primeiro não primo cuja soma alcança \(y\). A última desigualdade exige que uma fração reduzida \(a/d=H_2(y)\) de um encontro triplo tenha \(d>5a\), com \(a\) ímpar e positivo.

## Identidades nas células das verdadeiras somas

Em um intervalo aberto em que as duas interpolações estão nos mesmos segmentos, sejam \(q\) o primo ativo e \(b\) o não primo ativo. Escreva \(i=\pi(q)-\alpha\), \(j=b-\pi(b)-\beta\). Então

\[
 y=P(q)-\alpha q=C(b)-\beta b,\qquad
 0\le\alpha,\beta\le1,\qquad i'=\frac1q,\quad j'=\frac1b .
\]

Nos limites dos segmentos, as fórmulas para os índices dão os mesmos valores vindos dos dois lados. Com \(x=A/2\), \(z=x/b\) e \(u=qi/x^2-1\), ponha \(F=4qi/A-A\), \(G=qi/b-j\). O cálculo exato fornece

\[
\begin{aligned}
 H_\lambda'(y)&=\frac{F-\lambda G}{q i^2},&
 (j/i)'(y)&=\frac{G}{q i^2},\\
 F&=2bz u,&
 \frac Gb&=z^2u-J,\qquad J=\frac jb-z^2,\\
 \frac{F-2G}{2b}&=z(1-z)u+J,&
 \frac{F-G}{b}&=(2z-z^2)u+J .
\end{aligned}                                                     \tag{1}
\]

Para \(S(a)=a\pi(a)-2P(a)\), as fórmulas de \(y\) nas células também dão

\[
 u=\frac{S(q)+\alpha q-1/4}{2y+1/4},\qquad
 J=-\frac{S(b)}{b^2}+\frac{\beta-1}{b}-\frac1{4b^2},\qquad
 z^2=1-\frac{2P(b)}{b^2}+\frac{1-2\beta}{b}+\frac1{4b^2}.
                                                                    \tag{2}
\]

Assim, apenas as inclinações exatas das interpolações são diferenciadas. O cálculo usa os valores das somas e contagens nos próprios extremos dos segmentos, incluindo células vizinhas a lacunas.

## Sinal explícito a partir de \(B_0\)

Ponha \(L=\log b\), \(\ell=\log q\). Para \(y\ge C(B_0)\) tem-se \(b\ge B_0\) e \(q>b\). Para a segunda afirmação, \(y\ge C(b)-b>P(b)\), porque \(C(b)-b-P(b)=(b^2-b)/2-2P(b)>0\) nessa faixa pelas cotas de Axler. Logo \(P(q)\ge y>P(b)\) implica \(q>b\).

Para todo \(a\ge B_0\), com \(w=\log a>31\), as cotas de Axler usadas na nota de monotonicidade dão

\[
 \frac1w+\frac1{2w^2}<\frac{2P(a)}{a^2}<\frac{1.02}{w}-\frac1{800w^2},
 \qquad
 \frac1{2w^2}<\frac{S(a)}{a^2}<\frac1{2w^2}+\frac{1.8}{w^3}.
                                                                    \tag{3}
\]

A primeira cota superior segue de
\(\tfrac12+\tfrac1{2w}+\tfrac{53}{40w^2}+\tfrac1{800}<0.02w\) para \(w\ge31\). A segunda vem de subtrair os polinômios da contagem e da soma. Também \(e^w>200w^2\) pois \(w^5/120>200w^2\) para \(w\ge31\). [Cotas polinomiais e verificação de \(\log B_0>31.44\)](RankMonotonicity.md) · [Axler, contagem de primos](https://arxiv.org/pdf/1703.08032) · [Axler, soma dos primos](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Aplicando (3) às fórmulas (2), obtemos

\[
\begin{gathered}
 \frac1\ell<\frac{x^2}{q^2}<\frac{1.02}{\ell},
 \qquad \frac{0.48}{\ell}<u<\frac{0.60}{\ell},\\
 0.98<z<1,\qquad z(1-z)<\frac{0.52}{L},\qquad
 -\frac{0.57}{L^2}<J<-\frac{0.50}{L^2}.                            \tag{4}
\end{gathered}
\]

Para o primeiro par de cotas de \(x^2/q^2\), o numerador dividido por \(q^2\) é \(2P(q)/q^2-2\alpha/q+1/(4q^2)\). Use \(2/q<1/(100\ell^2)\) e \(1/(4q^2)<1/(800\ell^2)\). O numerador de \(u\) dividido por \(q^2\) é maior que \(0.49/\ell^2\) e menor que \((0.5+1.8/31+1/200)/\ell^2<0.60/\ell^2\). Isso prova o intervalo para \(u\), pois \(0.49/1.02>0.48\). A cota \(0.98<z<1\) segue de (2) e (3), e \(z(1-z)\le (1-z^2)/2\) uma vez que \(z<1\). Para a cota de \(J\) use \(1/b+1/(4b^2)<1/(160L^2)\), que resulta em \(0.5+1.8/31+1/160<0.57\).

As primeiras desigualdades de (4) dão \(q/b=z/(x/q)<\sqrt\ell\), logo \(\ell-L<\tfrac12\log\ell\) e \(\ell<2L\). Como \(2z-z^2>0.99\), as fórmulas (1) agora implicam

\[
\begin{aligned}
 &G>0,\qquad
 \frac{F-2G}{2b}<\frac{0.52\cdot0.60-0.50}{L^2}<0,\\
 &\frac{F-G}{b}>\frac{0.99\cdot0.48}{2L}-\frac{0.57}{L^2}>0 .
\end{aligned}
\]

Esses sinais valem em todos os segmentos sem exceção. Há um número finito de mudanças de segmento em qualquer faixa compacta de \(y\), porque os prefixos estritos têm valores inteiros. A continuidade e o sinal estrito em cada intervalo aberto dão a monotonicidade em toda a faixa, incluindo os pontos de mudança.

## Tamanho dos termos e das direções

Pelo teorema dos números primos com resto e por somação parcial, com \(w=\log a\),

\[
 2P(a)/a^2=w^{-1}+\tfrac12w^{-2}+\tfrac12w^{-3}+O(w^{-4}),
 \qquad
 \pi(a)/a=w^{-1}+w^{-2}+2w^{-3}+O(w^{-4}).
\]

Os termos de interpolação de (2) são \(O(1/b+1/q)\) nas razões normalizadas. Da igualdade das duas expressões de \(y\), \((q/b)^2=\ell(1+O(L^{-1}))\), daí \(\ell=L+\frac12\log L+O((\log L)/L)\). Em particular,

\[
\begin{aligned}
 u&=\frac1{2\ell}+\frac5{4\ell^2}+O(\ell^{-3}),\\
 z(1-z)&=\frac1{2L}+\frac1{8L^2}+O(L^{-3}),\\
 J&=-\frac1{2L^2}-\frac3{2L^3}+O(L^{-4}).
\end{aligned}
\]

Substituindo em (1), obtém-se

\[
\begin{aligned}
 F-2G&=-\frac b{2L^2}
        -\left(\frac{\log L}{4}+\frac{13}{8}\right)\frac b{L^3}
        +O\left(\frac{b(\log L)^2}{L^4}\right),\\
 G&=\frac b{2L}+\left(\frac54-\frac14\log L\right)\frac b{L^2}
        +O\left(\frac{b(\log L)^2}{L^3}\right).
\end{aligned}
\]

Portanto \(F/G=2-L^{-1}+O((\log L)/L^2)\). O termo decisivo em \(F-2G\) é da ordem de \(b/L^2\). O deslocamento entre os logaritmos dos dois extremos aparece um grau depois. [Axler, equações (1.2)–(1.4) da nota sobre a soma de primos](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf) · [Expansão da contagem](https://arxiv.org/pdf/1703.08032)

Para a outra cota explícita, \(q/b=z/(x/q)>0.97\sqrt\ell\), por (4). E \(q/b<\sqrt\ell\) implica \(\ell<L+\tfrac12\log(2L)<1.07L\), pois \(\log(2L)/L\) decresce para \(L\ge31\) e \(\log62<6\log2<4.2\). Pelos limites da contagem de primos,

\[
 \frac1\ell+\frac{199}{200\ell^2}<\frac iq<\frac{1.04}{\ell}.
\]

Por outro lado,
\(A-2j=2b(z(1-z)-J)\). Tem-se \(z(1-z)>(0.49/L)(1-1/(160L))\), usando \(z>0.98\) em \(z/(1+z)\) e a cota inferior para \(1-z^2\) de (2). Para cima, \(z(1-z)<(1.02+1/(200L))/(2L)\). Com (4) conclui-se

\[
 0.97 b/L<A-2j<1.057 b/L .
\]

Esses limites e \(0.97\sqrt\ell<q/b<\sqrt\ell\) dão
\(0.9/\sqrt L < H_2 <1.2/\sqrt L\). Ao calcular especificamente em \(y=C(B_0)\), escolha \(b=B_0\), permitido na extremidade da célula. Temos \(\log B_0<32\), pois \(B_0<2^{46}\) e \(\log2<0.694\), o que já decorre de somar até a quinta ordem a série de \(e^{0.694}\). Assim \(\ell<35\) e \(i/b>0.97(1+199/(200\cdot 35))/\sqrt\ell>0.997/\sqrt\ell\). Segue estritamente

\[
 H_2(C(B_0)) < \frac{1.057}{0.997}\sqrt{\frac{1.07}{31.44}}<\frac15 .
\]

A comparação final é racional após quadrar, e a monotonicidade estende \(H_2<1/5\) a toda a faixa posterior.

## Consequências para os encontros exatos

Se \(y=T(t)=P(p)=C(b)\), então \(A=2t+1\), \(i=\pi(p)\), \(j=b-\pi(b)\) são inteiros. Logo nenhuma das duas direções \((2t+1-j)/i\) e \((2(t-j)+1)/i\) pode reaparecer acima do fronte. O numerador da segunda é ímpar positivo e, após redução, permanece ímpar. As cotas de tamanho impõem \(d>5a\) para \(H_2=a/d\). As cotas também delimitam um intervalo finito de \(b\) para cada \(a/d>0\), pela desigualdade \(0.9d/a<\sqrt{\log b}<1.2d/a\).

É possível testar uma direção racional prescrita \(c\ge0\) para \(\lambda=1\) ou \(2\) por busca binária na massa inteira. O sinal de \(H_\lambda(y)-c\) é o de \(8y+1-(\lambda j(y)+c i(y))^2\), pois \(\lambda j(y)+c i(y)>0\). Os dois índices interpolados são racionais e podem ser calculados por busca das somas vizinhas genuínas. Se houver igualdade, verifique se ambos os índices são inteiros. Nesse caso \(A\) também é inteiro, pois é racional e seu quadrado é inteiro, e \(A\) é ímpar pela congruência módulo 8. Isso certifica a triangularidade. A monotonicidade permite fazer a busca sem supor regularidade dos saltos.

O trabalho anterior sobre \(t-j\) controla seus incrementos absolutos e os das contagens. O sinal de \(H_2'\) controla o quociente pelo número de parcelas primas e permite testar direções, inclusive quando há somente um encontro na direção. Uma coincidência em uma direção ainda sem teste permanece possível. [Monotonicidade anterior de \(t-j\) e rótulos inteiros](../../PivotCountLevels.md)
