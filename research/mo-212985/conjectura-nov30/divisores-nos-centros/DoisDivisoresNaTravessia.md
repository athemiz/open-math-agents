# Dois divisores dos discriminantes precedentes forçam um salto do candidato

Escreva \(T(t)=t(t+1)/2\), \(P(v)=\sum_{q\le v,\ q\ {\rm primo}}q\) e \(C(B)=T(B)-P(B)\). Parta de um encontro inferior genuíno \(Y=T(t)=C(B)\) com \(L=\log B>31.4\). Use \(p\), o primeiro primo cujo prefixo alcança \(Y\), e \(p^-\), seu predecessor. Ponha
\[
 U=P(B),\quad h=B-t,\quad x=2t+1,\quad y=2B+1,\quad
 \delta=Y-P(p-1)\in[1,p].
\]
Os dois discriminantes genuínos **do prefixo anterior** são
\[
 A_1=8P(p-1)+1=x^2-8\delta,\qquad
 A_2=A_1+8U=y^2-8\delta .
\]

**Critério efetivo.** Suponha que haja divisores inteiros positivos \(q\mid A_1,\ r\mid A_2\) e inteiros positivos \(a,b\) tais que
\[
 |x-aq|,\ |y-br|\le \sqrt{B/\sqrt L},
 \qquad M=\operatorname{lcm}(a,b)\le\frac7{20}\sqrt L .       \tag{1}
\]
Então \(\delta<0.27p<p^-\), e \(A(m)=m+P(m-1)\) salta estritamente sobre \(Y\). Isso exclui a tripla nesse corte inferior. Cada divisor pode ser composto, e o critério vale para quaisquer partes livres de quadrados de \(A_1,A_2\), inclusive quando o produto é não quadrado. [Redução ao alcance de \(A\)](../../conjectura-nov29/candidato-terminal/CandidatoTerminal.md)

## Duas frações próximas vindas das fatorações observadas

Ponha \(s=x-aq,\ w=y-br\) e \(u=x-s=aq,\ v=y-w=br\). A divisibilidade dá inteiros \(k,\ell\) definidos por
\[
 kq=8\delta-s^2,\qquad \ell r=8\delta-w^2.
\]
Logo
\[
 \frac{k}{a}-\frac{\ell}{b}
     =\frac{8\delta(v-u)}{uv}-\frac{s^2}{u}+\frac{w^2}{v}.    \tag{2}
\]
O termo comum \(8\delta\) cancela em primeira ordem. Como \(v-u=2h+s-w\) é muito menor que \(u,v\), o lado direito pode ser menor que a separação \(1/M\) das duas frações. Quando \(a=b\), a condição de (1) limita o próprio multiplicador \(a\) na escala \(\sqrt L\).

De fato, as estimativas explícitas abaixo dão
\[
1.95B<u<2.01B,\quad 1.99B<v<2.01B,\quad
0.99B/L<v-u<1.05B/L,\quad p<1.05B\sqrt L .
\]
O módulo da diferença dos termos quadráticos de (2) é no máximo \(\max(s^2/u,w^2/v)\), pois ambos são não negativos. Por (1), (2) e \(\delta\le p\),
\[
 \left|\frac{k}{a}-\frac{\ell}{b}\right|
  <\frac1{\sqrt L}\left(\frac{8(1.05)^2}{1.95\cdot1.99}
                              +\frac1{1.95}\right)
  <\frac{2.8}{\sqrt L}.
\]
Assim \(M|k/a-\ell/b|<2.8(7/20)<1\). Como \(M(k/a-\ell/b)\) é inteiro, as frações são iguais. A igualdade força
\[
 8\delta(v-u)=s^2v-w^2u,\qquad
 \delta\le \frac{s^2v}{8(v-u)}
      <\frac{2.01}{8(0.99)}B\sqrt L<0.27p,
\]
onde a última passagem usa \(p>0.95B\sqrt L\). Por Bertrand, \(p^->p/2\). Com \(V=P(p^-)=P(p-1)\), segue
\[
       A(p^-)=V<Y=V+\delta<V+p^-+1=A(p^-+1).
\]
A exclusão é um salto na imagem da função crescente \(A\), antes do teste da primalidade de um candidato.

É possível aplicar a mesma prova diretamente com inteiros de um corte, sem as janelas uniformes de (1). Basta \(v>u\) e
\[
 M\left(\frac{8p(v-u)}{uv}+\max\{s^2/u,w^2/v\}\right)<1,
 \qquad s^2v\le 8p^-(v-u).
\]
Essas desigualdades verificáveis forçam \(\delta\le p^-\), o que ainda dá \(Y<A(p^-+1)\). O lema formal usa diretamente o numerador inteiro de (2) depois da multiplicação pelo denominador comum. [Desigualdade do salto em Lean](SaltoPorDoisDivisores.lean)

## Cotas de altura usadas no critério uniforme

Para \(L>31.4\), Axler dá
\[
 \frac1{\log z}+\frac1{2\log^2z}<2P(z)/z^2<1.02/\log z
 \quad(z\ge B).
\]
A cota superior segue substituindo \(\log z\ge31.4\) nos três termos adicionais de seu polinômio. Em particular \(2Y/B^2>1-1.02/L>0.967\), enquanto \(2T(0.98B)/B^2=0.98^2+0.98/B<0.961\), logo \(t>0.98B\). A identidade \(2U=h(B+t+1)\) e as mesmas cotas dão \(B/(2L)<h<0.52B/L\). Para o limite inferior use \(B+t+1\le2B\), e para o superior \(B+t+1>1.98B\). [Axler, Teoremas 1.1–1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Temos \(p>5B\), pois \(2P(5B)/B^2<25(1.02)/L<0.82\). A cota superior de \(P(p)\), com \(P(p)\ge Y\) e \(\log p>L\), dá \(p>0.95B\sqrt L\). Para cima, tome \(z=\lfloor2B\sqrt L\rfloor>1.99B\sqrt L\). Como \(L+\log2+\tfrac12\log L<1.08L\), temos \(2P(z)>z^2/\log z>B(B+1)\), logo \(p\le z\). Depois \(P(p)=P(p-1)+p<Y+p\) e \(2Y\le B(B+1)\) dão
\[
    p^2<(B(B+1)+2p)\log p
        <1.001 B^2\cdot1.08L<(1.05B\sqrt L)^2 .
\]
Na penúltima cota basta \(B>1000(1+4\sqrt L)\), que segue do termo \(L^6/6!\) na série de \(e^L\). Essas estimativas também valem para cruzamentos com excesso positivo. [Estimativas anteriores na travessia canônica](../../conjectura-nov29/divisores-no-salto/DivisoresDoProduto.md)

O termo \((L/2)^8/8!\) na série de \(e^{L/2}\) dá \(e^{L/2}>1000L\) para \(L\ge31\). Daí \(\sqrt{B/\sqrt L}<B/(1000L)\), pois basta \(e^{L/2}>1000L^{3/4}\). As cotas para \(u,v,v-u\) seguem de \(u=2t+1-s,\ v=2B+1-w\).

## Comparação com o teste de caracteres

Num encontro em que \(\delta=p\), qualquer primo \(\ell\mid A_1A_2\) é distinto de \(p\), pois \(0<x,y<p\) e os discriminantes reduzem a \(x^2,y^2\) módulo \(p\). Para todo tal \(\ell\), \((2p/\ell)=1\). Por reciprocidade, qualquer divisor positivo \(D\mid A_1\) ou \(D\mid A_2\) satisfaz
\[
       \left(\frac Dp\right)=\left(\frac2D\right)
                      (-1)^{((D-1)/2)((p-1)/2)} ,
\]
com símbolos de Jacobi quando o denominador é composto. Nos discriminantes inteiros, ambos \(1\) módulo 8, a relação retorna o símbolo \(+1\). O critério dos dois divisores usa a antiga congruência com raízes prescritas \(x,y\) e ainda impõe a separação racional de (2). Continua aplicável quando os dois testes de símbolo em \(p\) coincidem. [Obstruções locais por caracteres](../../SharedTerminalNorms.md)

Este argumento exclui o corte sempre que os dois divisores observados estiverem nas janelas. A existência de divisores nessas janelas em todo encontro inferior posterior a 28, ou de uma obstrução que cubra o caso complementar, permanece em aberto.
