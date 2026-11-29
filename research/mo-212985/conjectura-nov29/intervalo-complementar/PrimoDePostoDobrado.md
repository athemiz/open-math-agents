# O primo de posto \(2(B-t)\) no intervalo complementar

Para inteiros não negativos \(B,t\), escreva \(T(t)=t(t+1)/2\), \(P(B)\) para a soma dos primos até \(B\) e \(C(B)=T(B)-P(B)\). Ponha

\[
 g=B-t,\qquad L=\log B,\qquad m=(B+t)/2,\qquad
 A=\pi(t),\qquad N=\pi(B),\qquad H=N+A-4g.
\]

Suponha \(L\ge29\) e \(0\le C(B)-T(t)<B\). Isso inclui os encontros inferiores exatos e o primeiro corte não primo que alcança \(T(t)\). Seja \(v=p_{2g}\), o primo de posto \(2g\). Então

\[
 \boxed{t<m-\frac{2B}{L^2}< v < m-\frac{B}{2L^2}},
 \qquad
 \boxed{\frac{3B}{2L^3}<H<\frac{14B}{5L^3}}.                \tag{1}
\]

Portanto há exatamente \(2g-A\) primos em \((t,v]\) e \(N-2g\) em \((v,B]\). A segunda contagem excede a primeira por \(H\). Em particular, o primo de posto \(2g\) está abaixo tanto do ponto médio geométrico quanto da mediana dos postos do bloco. As constantes assintóticas são

\[
 m-v=\left(\frac{15}{16}+o(1)\right)\frac B{L^2},
 \qquad H=\left(\frac{15}{8}+o(1)\right)\frac B{L^3}.
\]

Nenhum possível segundo encontro triplo pertence às classes \(p_{2g}\ge m\) ou \(N+A\le4g\). A cobertura exata já exclui todos os segundos encontros com \(B\le4\cdot10^{12}\), pois \(C(B)\le T(B)\) nessa faixa e \(4\cdot10^{12}>e^{29}\). [Cobertura prévia](../cruzamentos-triangulares-primos/Range267.md)

No encontro em 28, temos \(B=9\), \(t=7\), \(A=N=2g=4\) e \(v=7\). O intervalo \((7,9]\) não contém primos.

## Implicações aritméticas da média

Num encontro inferior exato, \(P(B)=gM\), onde \(M=(B+t+1)/2\) é a média de todos os \(g\) inteiros de \((t,B]\). Se \(\mu=P(B)/N\) é a média dos primos até \(B\), então \(\mu/M=g/N\). A comparação \(N>2g\), que sai de (1), dá a desigualdade mais forte \(\mu<M/2<B/2\). Sua margem é

\[
 \frac M2-\mu=\frac{M(N-2g)}{2N}
             =\left(\frac18+o(1)\right)\frac B L.
\]

O denominador reduzido de \(\mu/M=g/N\) é maior que \(3L\). De fato \(0<N-2g< B/(3L^2)\) e \(N>B/L\), como nas cotas abaixo, e \(\gcd(g,N)\mid N-2g\). Assintoticamente o limite inferior é \((4+o(1))L\).

Há uma exclusão que depende apenas das contagens. Seja \(\sigma=(N-2g)/(N-A)\) a fração de primos do bloco à direita de \(v\). Como \(\gcd(N-2g,N-A)\mid H\), o denominador reduzido de \(\sigma\) excede \(L/6\). Com efeito, \(N-A>(7/15)B/L^2\) e \(H<(14/5)B/L^3\). Mais precisamente,

\[
 \sigma=\frac12+\frac{15}{8L}+O(L^{-2}),
 \qquad
 \operatorname{den}(\sigma)\ \ge\ \left(\frac4{15}+o(1)\right)L .
\]

Assim, se a contagem à direita for uma fração com denominador reduzido no máximo \(q\) da contagem do bloco, não há encontro para \(B\ge \exp(\max(29,6q))\). Uma divisão exatamente ao meio já está excluída em toda a faixa de (1).

## Estimativas explícitas

Ponha \(z=1/L\), \(d=g/B\), \(\epsilon=C(B)-T(t)\). Usaremos as cotas já registradas para \(V(x)=2P(x)/x^2\) e \(\pi(x)\), com \(u=1/\log x\) e \(\log x\ge28\):

\[
 u+\tfrac12u^2+\tfrac12u^3<V(x)<u+\tfrac12u^2+\tfrac12u^3+1.325u^4,\qquad
 u+u^2+2u^3<\pi(x)/x<u+u^2+2.334u^3.
\]

São os limites de Axler e Dusart usados no estudo anterior dos dois caudais. Aqui o termo cúbico é conservado até a diferença das contagens abaixo de \(B\). [Cotas explícitas e fontes](../../pivot244_tail_count_forms.md)

A igualdade \(d(2+1/B-d)=V(B)+2\epsilon/B^2\) fornece

\[
 d_-:=\frac z2+\frac{3z^2}{8}+\frac{21z^3}{50}
 < d <
 \frac z2+\frac{3z^2}{8}+\frac{z^3}{2}=:d_+ .                 \tag{2}
\]

O polinômio \(d\mapsto d(2+1/B-d)\) é crescente em \([0,1]\). Para \(d_-\), a parte \(2d_- -d_-^2\) fica abaixo de \(z+\tfrac12z^2+\tfrac{93}{200}z^3\). O termo restante é menor que \(z/B<120z^6\), e \(\tfrac{93}{200}+120/29^3<\tfrac12\). Para \(d_+\), a parte quadrática é

\[
 2d_+-d_+^2=z+\tfrac12z^2+\tfrac58z^3-\tfrac{41}{64}z^4-\tfrac38z^5-\tfrac14z^6 .
\]

Subtraia a cota superior de \(V(B)\) e \(2/B<80640z^8\). A diferença é positiva já substituindo \(z=1/29\) nos termos subtraídos depois de dividir por \(z^3\). As duas cotas para \(1/B\) vêm dos termos de ordem cinco e oito da exponencial.

Para a contagem em \(t=B(1-d)\), vale \(d<0.52z\). As desigualdades \(d\le-\log(1-d)\le d/(1-d)\) dão

\[
 z+\tfrac12z^3< 1/\log t<z+0.54z^3 .
\]

O limite superior segue de \(d/(1-d)<0.53z\). Para \(u\le z+cz^3\), o coeficiente cúbico, depois dos termos \(z+z^2\) na cota superior de \(\pi(x)/x\), é no máximo

\[
 c+(2c+c^2z^2)z+2.334(1+cz^2)^3 .
\]

Ele é menor que 3 para \(c=0.54,\ z\le1/29\). Multiplicar os limites resultantes para \(\pi(t)/t\) por \(1-d\) e usar (2) implica

\[
 z+\frac12z^2+
 z^3\left(\frac{13}8-\frac{17}8z-\frac{23}{16}z^2-\frac54z^3\right)
 <\frac{A}{B}<z+\frac12z^2+\frac{17}8z^3.                  \tag{3}
\]

O parêntese excede \(3/2\). Substituindo (2), (3) e os limites de \(N/B\) em \(H=N+A-4g\) obtém-se (1). As mesmas cotas dão \(N-A>(1/2-z/8)Bz^2>(7/15)Bz^2\) e \(0<N-2g<Bz^2(1/4+(2.334-0.84)z)<Bz^2/3\).

Para localizar \(v\), use \(x_-=m-2Bz^2\), \(x_+=m-Bz^2/2\). Os cortes \(t,x_-,x_+\) são maiores que \(0.98B\), então seus logaritmos excedem 28. Temos \(x_->t\) porque \(d/2-2z^2>z/4-2z^2>0\).

No corte \(x_-\), a perda relativa \(1-x_-/B=d/2+2z^2\) é menor que \(0.33z\), logo \(-\log(x_-/B)<0.34z\) e \(1/\log x_-<z+0.35z^3\). Com \(c=0.35\), o coeficiente cúbico da cota superior geral acima é menor que \(11/4\). Como \(x_-/B<1-z/4-35z^2/16\), multiplicamos e obtemos \(\pi(x_-)/B<z+\tfrac34z^2+\tfrac5{16}z^3<2d\).

No corte \(x_+\), a perda é maior que \(z/4\) e menor que \(z/4+11z^2/16+z^3/4\). Da primeira cota segue \(1/\log x_+>z+z^3/4\). Da segunda e da cota inferior da contagem segue

\[
 \frac{\pi(x_+)}B>
 (1-z/4-11z^2/16-z^3/4)(z+z^2+9z^3/4)
 >z+\tfrac34z^2+\tfrac54z^3>2d .
\]

No último produto, o coeficiente cúbico é \(21/16\) e os posteriores são \(-3/2,-115/64,-9/16\). A substituição \(z=1/29\) nas perdas justifica \(5/4\). Assim \(\pi(x_-)<2g<\pi(x_+)\), provando a localização em (1).

## Constantes assintóticas

Pela expansão de \(V(B)\) e pela equação de \(d\),
\[
 d=\tfrac12z+\tfrac38z^2+\tfrac7{16}z^3+O(z^4).
\]

O teorema dos números primos com resto e a expansão de \(\operatorname{li}(x)\) a erro \(O(x/\log^4x)\) dão

\[
 \frac{\pi(B)}B=z+z^2+2z^3+O(z^4),\quad
 \frac{\pi(t)}B=z+\tfrac12z^2+\tfrac{13}8z^3+O(z^4),\quad
 \frac{\pi(m)}B=z+\tfrac34z^2+\tfrac{29}{16}z^3+O(z^4).
\]

As duas últimas fórmulas usam \(t=B(1-d)\), \(m=B(1-d/2)\), de onde os recíprocos dos logaritmos são \(z+z^3/2+O(z^4)\) e \(z+z^3/4+O(z^4)\). Resulta \(H/B=\tfrac{15}8z^3+O(z^4)\) e \((\pi(m)-2g)/B=\tfrac{15}{16}z^3+O(z^4)\). Em (1), \(m-v=O(Bz^2)\), logo, usando o mesmo resto do teorema dos números primos, \(\pi(m)-\pi(v)=(m-v)z(1+o(1))+o(Bz^3)\). Isso dá a constante anunciada para \(m-v\). Enfim \((N-A)/B\sim z^2/2\) e \((N-2g)/B\sim z^2/4\), o que fornece as constantes da média e dos denominadores.

## Controles em cortes genuínos

Em \(B=19.124.668.901.030\), o corte triangular não primo documentado é \(t=18.804.014.192.964\). O primo de posto \(2g=641.309.416.132\) é \(18.941.659.424.423\), a distância \(22.682.122.574\) abaixo de \(m\). Os números de primos dos dois lados no bloco são \(4.502.821.428\) e \(5.985.184.896\), respectivamente. O verificador também examina os índices triangulares inferiores mais próximos de \(C(B)\) em três cortes entre \(4\cdot10^{12}\) e \(10^{14}\). Deléglise–Rivat calcula a soma prima, e Gourdon e Deléglise–Rivat conferem separadamente as contagens, inclusive nos dois lados do próprio primo selecionado. Os coeficientes da prova e as desigualdades numéricas são testados por frações exatas. [Catálogo](../../cobertura_36t.json) · [Verificador](check_middle.py) · [Controles](controls.json)

~~~text
python -B check_middle.py
python -B check_middle.py --primesum PATH_TO_PRIMESUM --primecount PATH_TO_PRIMECOUNT --check controls.json
~~~

Essas condições descrevem a distribuição interna do bloco inferior e excluem as classes indicadas. A prova vale antes de impor \(P(p)=T(t)\). A existência de um novo encontro triplo continua em aberto.
