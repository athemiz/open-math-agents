# Contagem de repetições em raios de coincidências inferiores

Sejam \(T(t)=t(t+1)/2\), \(P(B)=\sum_{p\le B}p\) e \(C(B)=T(B)-P(B)\). Considere as coincidências \(T(t)=C(B)\) com último não primo \(B\in[X,2X)\). O denominador \(m\) é o do quociente \(r=(2B-2t-1)/B=k/m\) em forma reduzida. Usando o teorema de Riemann para a função zeta, o número de coincidências inferiores com \(m\le M\), para todo \(M\ge1\), é

\[
                         O\big((M^2+\sqrt X)(\log X)^C\big)
\]

com \(C\) absoluto. O argumento vale para os pontos da interseção tripla, que satisfazem a mesma igualdade inferior. [Segundo momento máximo e entrada de Riemann](../contagem/ThreeFifths.md)

## Restrições exatas dentro de um raio

Escreva \(g=\gcd(2t+1,B)\). Então \(B=mg\) e \(2t+1=(2m-k)g\), com \(g,k\) ímpares, \(0<k<2m\) e \(\gcd(k,2m)=1\). Em um raio, isto é, para \(r=k/m\) fixo, ponha \(v=r-r^2/4\). A identidade inferior dá

\[
 P(B)=\frac{v B^2}{2}+\frac B2+\frac18 .
\]

Para dois pontos do raio com \(h=B'-B>0\), escreva \(h=2md\) e \(n=\pi(B')-\pi(B)\). Subtraindo as identidades,

\[
 (B+h/2)(n-vh)=h/2-\sum_{B<q\le B',\ q\ {\rm primo}}(q-B-h/2).
\]

O módulo da soma é no máximo \(hn/2\). Logo \(|n-vh|\le(h^2+h)/(2B)\). Como \(vh=k(4m-k)d/(2m)\), a diferença é zero sempre que essa margem for menor que \(1/(2m)\). Nesse caso \(2m\mid d\) e \(4m^2\mid h\). A soma centrada é exatamente \(h/2\). Se \(m\) é par, \(B\) é par. Nesse caso a soma dos novos primos é congruente a \(n\) módulo 2 e, pela igualdade exata, é congruente a \(n B\), já que \(h/2\) é par. Segue que \(n\) é par. Como \(n=k(4m-k)\,h/(4m^2)\), obtém-se \(8m^2\mid h\).

Em particular, para \(m\asymp D\), todo par de pontos de um mesmo raio tem distância

\[
                  h\gg s_D=\min(D^2,\sqrt{X/D}).
\]

O primeiro termo vem da divisibilidade nas distâncias abaixo do limiar, e o segundo do próprio limiar.

## Sobreposição de raios distintos

Ponha \(L=\log X\) e \(I(y)=\int_2^y u/\log u\,du\). Escreva \(F(y)=2I(y)/y^2\). Pelo erro \(P(B)-I(B)=O(X^{3/2} L^{O(1)})\), todo ponto de um raio satisfaz \(|F(B)-v|\le\epsilon\) para \(\epsilon=X^{-1/2}L^{O(1)}\), com uma escolha uniforme do fator logarítmico. Na faixa, \(F'(y)\asymp -1/(X L^2)\) e \(F(y)=1/\log y+1/(2(\log y)^2)+O(L^{-3})\). Cada raio fica dentro de um intervalo de comprimento \(O(\sqrt X L^{O(1)})\).

Para \(D\le m<2D\), as frações reduzidas distintas \(k/m\) estão separadas por pelo menos \(1/(4D^2)\). Aqui \(r\asymp L^{-1}\) e a derivada de \(r-r^2/4\) está limitada inferiormente por uma constante positiva. Em qualquer altura \(y\) a multiplicidade dos intervalos dos raios é, portanto,

\[
                  R_D=O(1+D^2\epsilon).
\]

Além disso o número de raios possíveis é \(F_D=O(D+D^2/L^2)\). Para obter esse limite, fixe \(m\) e use que os possíveis \(r\) ficam num intervalo de comprimento \(O(L^{-2})\). Isso dá \(O(1+m/L^2)\) numeradores. O argumento de sobreposição também vale quando os intervalos de raios distintos se cruzam.

## Intervalos ricos em primos e o segundo momento máximo

Para dois pontos de um mesmo raio, o erro exato para \(n\), combinado com o comprimento do intervalo do raio, dá

\[
\frac{n}{h}= v+O((h+1)/X)
            =\frac{1}{\log B}+\frac{1}{2(\log B)^2}+O(L^{-3}).
\]

Consequentemente \(\psi(B')-\psi(B)-h\gg h/L\), já que cada primo novo contribui pelo menos \(\log B\) à soma de Mangoldt. O número \(n\) também fica limitado por \(O(h/L)\). Substituindo isso no limite exato \((hn+h)/(2B)\), o limiar de rigidez pode ser aumentado para uma constante pequena vezes \(\min(\sqrt{XL/m},X/m)\). Esse ganho altera apenas fatores logarítmicos nas estimativas abaixo.

Considere todos os intervalos entre pontos consecutivos de cada raio da faixa \(D\le m<2D\). Seus interiores são disjuntos dentro de um mesmo raio, e sua multiplicidade global é \(O(R_D)\). Podem ser repartidos em \(O(R_D)\) famílias com interiores disjuntos, ordenando os começos e reutilizando uma família assim que o intervalo anterior termina. Na classe de comprimentos \([H,2H)\), o segundo momento máximo dá

\[
             \#\{\text{intervalos da classe}\}
                         \ll XR_D H^{-2}L^{O(1)} .
\]

Somando geometricamente a partir de \(H\gg s_D\), o número de repetições, isto é, pontos depois do primeiro no próprio raio, é \(O(XR_Ds_D^{-2}L^{O(1)})\).

Pode-se também aplicar o mesmo argumento somente aos intervalos entre o primeiro e o último ponto de cada raio repetido. A quantidade de tais intervalos de comprimento na classe \([H,2H)\) é limitada por \(\min(F_D,XR_DH^{-2}L^{O(1)})\). A soma de seus comprimentos, dividindo as classes em torno de \(H=(XR_D/F_D)^{1/2}L^{O(1)}\), é \(O(\sqrt{XR_DF_D}\,L^{O(1)})\). Como cada repetição consome pelo menos uma distância \(s_D\), a contribuição da faixa de denominadores obedece

\[
                \ll F_D+L^{O(1)}
                   \min\left\{\frac{XR_D}{s_D^2},
                               \frac{\sqrt{XR_DF_D}}{s_D}\right\}.
\]

Para \(D<X^{1/5}\), tem-se \(R_D=O(1)\), \(s_D=D^2\). A segunda alternativa limita as repetições por \(O((\sqrt X/D)L^{O(1)})\). Para \(X^{1/5}\le D\le\sqrt X\), tem-se \(s_D=\sqrt{X/D}\), e a primeira alternativa dá \(O((D+D^3/\sqrt X)L^{O(1)})=O(D^2L^{O(1)})\). Somando sobre as faixas diádicas até \(M\), obtém-se o resultado. Para \(M>\sqrt X\), basta a contagem trivial de \(O(X)\) últimos não primos.

Um raio que contém apenas um ponto contribui somente ao termo \(F_D\). O segundo momento usado aqui controla repetições e deixa em aberto a existência de uma coincidência tripla isolada.
