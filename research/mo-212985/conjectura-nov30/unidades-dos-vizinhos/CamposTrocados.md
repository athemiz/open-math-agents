# O padrão trocado e a equação de Pell negativa

Considere um encontro \(Y=T(t)=C(B)=P(p)\) na faixa aberta \(L=\log B>31.4\). Use \(q\) para o primo seguinte, \(N=p+q\), \(U=P(B)\), \(x=2t+1\), \(y=2B+1\). Suponha que as partes livres de quadrados se troquem entre os dois centros. Escreva as quatro identidades na ordem

\[
 \begin{array}{ll}
 x^2-8p=a u^2,& y^2+8q=a v^2,\\
 x^2+8q=b z^2,& y^2-8p=b w^2 ,
 \end{array}
\]

com \(a,b\) livres de quadrados e \(u,v,z,w\) ímpares positivos. Ponha \(g=\gcd(a,b)\), \(d=ab/g^2\) e \(N=2^s m\), com \(m\) ímpar. Temos \(a,b\equiv1\bmod8\) e \(g\mid U,N\). Quando \(a=b\), os quatro radicandos têm a mesma classe, condição já excluída. A seguir tome \(a\ne b\), de modo que \(d>1\). [Separação das classes dos vizinhos](../norma-do-candidato/DoisVizinhos.md)

**Resultado.** Se cada primo ímpar \(\ell\mid N\) divide \(d\) ou satisfaz \((d/\ell)=-1\), o padrão trocado exige uma solução inteira de \(X^2-dY^2=-1\). Em particular isso vale quando \(p+q\) é potência de dois. Se apenas \(m\le1.8L\) é conhecido, ainda se obtém \(X^2-dY^2=-m^2\), com \(X>0\) múltiplo de 4 e \(Y>0\) ímpar, divisível por \(g\). Essas condições são mais fortes que a exigência de que \(d\) seja soma de dois quadrados.

## Determinante dos pares cruzados

Escreva \(\Delta=vz-uw\) e \(\Sigma=vz+uw\). Como os radicandos anteriores são positivos,

\[
 \sqrt{ab}\,\Delta
 =\sqrt{(x^2+8q)(y^2+8q)}-\sqrt{(x^2-8p)(y^2-8p)} .
\]

Em particular \(\Delta\) é positiva e par. Para \(-8p\le \xi\le8q\), a derivada de \(\sqrt{(x^2+\xi)(y^2+\xi)}\) é

\[
 1+\frac{(\sqrt{y^2+\xi}-\sqrt{x^2+\xi})^2}
         {2\sqrt{x^2+\xi}\sqrt{y^2+\xi}} .
\]

As duas raízes são maiores que \(1.95B\), e sua diferença é menor que \((4.08/3.90)B/L\), pois a diferença dos seus quadrados é \(8U<4.08B^2/L\). A parcela além de 1 é menor que \(.15/L^2\), já que \((4.08/3.90)^2/(2\cdot1.95^2)<.15\). Integrando, obtemos

\[
 8N < \sqrt{ab}\,\Delta < 8N\left(1+\frac{.15}{L^2}\right).
 \tag{1}
\]

Logo \(\sqrt{ab}<4N(1+.15/L^2)\). O coeficiente do produto vertical do centro \(x\), que é \(guz\), é então maior que \(.45gB/\sqrt L\), usando \(N<2.10B\sqrt L\) e \(\sqrt{(x^2-8p)(x^2+8q)}>(1.95B)^2\). Assim o coeficiente neste padrão já ultrapassa \(L^2/\log L\) na faixa aberta. [Limites de altura e denominadores dos produtos verticais](UnidadesDosVizinhos.md)

Subtraindo os quadrados dos dois produtos na diferença acima, temos exatamente

\[
        ab\,\Delta\Sigma=8N(x^2+y^2+8(q-p)).
 \tag{2}
\]

O segundo fator do lado direito é \(2\bmod8\). Como \(vz,uw\) são ímpares, uma entre \(\Delta,\Sigma\) tem valoração 1 em 2 e a outra tem valoração \(s+3\).

## As duas escolhas em 2

As duas identidades \(au^2-bz^2=-8N\) e \(av^2-bw^2=8N\) fornecem

\[
\begin{aligned}
 (bzw-auv)^2-ab\Delta^2 &= -(8N)^2,\\
 (auv+bzw)^2-ab\Sigma^2 &= -(8N)^2 .
\end{aligned}                                                     \tag{3}
\]

Cada identidade corresponde a um elemento de norma \(-1\) no próprio campo \(\mathbb Q(\sqrt d)\), dividindo o primeiro coeficiente e o coeficiente do radical por \(8N\). O primeiro elemento é a raiz quadrada positiva do quociente \(\gamma_y/\gamma_x\). O segundo é a raiz quadrada positiva do produto \(\gamma_y\gamma_x\), com a notação dos produtos verticais. Isso se verifica, respectivamente, pelo quociente e pelo produto das somas \(\sqrt a\,u+\sqrt b\,z\) e \(\sqrt a\,v+\sqrt b\,w\).

Quando \(v_2(\Delta)=s+3\), a primeira identidade de (3) também dá \(8\cdot2^s\mid bzw-auv\). Escreva \(k=\Delta/(8\cdot2^s)\) e \(X_-=\lvert bzw-auv\rvert/(8\cdot2^s)\). De (1),

\[
       0<X_-^2=ab k^2-m^2<.301\,m^2/L^2 .
\]

Em particular \(0<X_-<.55m/L\). Se \(m\le1.8L\), isso contradiz que \(X_-\) é inteiro. Sem restrição em \(m\), a primeira identidade ainda dá \(X_-^2-d(gk)^2=-m^2\).

Quando \(v_2(\Sigma)=s+3\), a segunda identidade dá \(8\cdot2^s\mid auv+bzw\). Defina

\[
           X=\frac{auv+bzw}{8\cdot2^s},\qquad
           Y=\frac{g\Sigma}{8\cdot2^s}.
\]

Então \(X^2-dY^2=-m^2\), com \(X,Y>0\) inteiros e \(Y\) ímpar divisível por \(g\). Como \(d\equiv1\bmod8\), segue \(X^2\equiv0\bmod8\), logo \(4\mid X\).

## Quando os primos ímpares de \(N\) não se decompõem

Independentemente do restante do suporte de \(N\), num primo ímpar \(\ell\) com \((d/\ell)=-1\) é necessário \(v_\ell(N/g)\) par. De fato, a igualdade \((a/g)u^2-(b/g)z^2=-8N/g\) tem coeficientes unidades em \(\ell\) cuja razão é não resíduo. Se os dois termos têm a mesma valoração, não há cancelamento na menor, então a valoração da diferença é par em todos os casos. Em particular, uma dessas bases com \(v_\ell(N)\) ímpar e \(\ell\nmid U\) já exclui o padrão, pois \(g\mid U\).

Para qualquer solução inteira \(X_0^2-dY_0^2=-m^2\), escreva \(e=v_\ell(m)\) num primo ímpar \(\ell\mid m\). Se \((d/\ell)=-1\), a redução módulo \(\ell\) implica \(\ell\mid X_0,Y_0\). Divida a equação por \(\ell^2\) e repita até obter \(\ell^e\mid X_0,Y_0\). Se \(\ell\mid d\), as valorações de \(X_0^2\) e \(dY_0^2\) têm paridades opostas porque \(d\) é livre de quadrados. A menor tem de ser \(2e\), de novo dando \(\ell^e\mid X_0,Y_0\). Isso também vale se uma coordenada é zero.

Sob a hipótese do resultado, portanto, \(m\mid X_0,Y_0\). O ramo \(\Delta\) exigiria um inteiro \(0<X_-/m<.55/L\), impossível, qualquer que seja o tamanho de \(m\). O ramo \(\Sigma\) dá a equação \( (X/m)^2-d(Y/m)^2=-1\), como desejado.

## Uma classe excluída em toda altura aberta

De \(a(u^2+v^2)=b(z^2+w^2)\) segue que todo primo de \(d\) é \(1\bmod4\). Com efeito, dividindo por \(g\), os cofatores coprimos \(a/g,b/g\) entram separadamente em duas somas de dois quadrados. Valuações nos primos \(3\bmod4\) são pares nas duas somas, então nenhum desses primos pode dividir apenas um cofator livre de quadrados.

Mesmo sob essa condição, a equação de Pell negativa pode ser insolúvel. Tome \(d=a(a j^2+1)\) livre de quadrados, com \(a>1,\ j\ge1,\ d\equiv1\bmod8\). Ponha \(h=aj\). Para \(1\le Y<2j\), o inteiro \(dY^2+1\) está estritamente entre \((hY)^2\) e \((hY+1)^2\). Em \(Y=2j\), a unidade positiva mínima de norma \(+1\) é

\[
             (2aj^2+1)+2j\sqrt d .
\]

As coordenadas dessas unidades são inteiras em \(1,\sqrt d\), pois a forma com as duas coordenadas ímpares no denominador 2 teria \(X^2-dY^2\equiv0\bmod8\), enquanto \(\pm4\equiv4\bmod8\). Entre as unidades de imagem real maior que 1, a menor gera todas as outras, dividindo qualquer unidade por potências dela até chegar em \([1,\varepsilon)\). A menor existe porque em todo intervalo real limitado há apenas finitas unidades de norma \(1\) ou \(-1\). Se houvesse norma \(-1\), a menor unidade teria esse sinal e seu quadrado seria a unidade mínima de norma \(+1\). Mas o traço do quadrado de uma unidade \(X+Y\sqrt d\) de norma \(-1\) é \(4X^2+2\), e a unidade exibida exigiria \(X^2=aj^2\), impossível.

Por exemplo, \(a=97,\ j=4\) dão \(b=1553\) e \(d=150641\), com \(a,b\) primos \(1\bmod8\). As condições de soma de dois quadrados nos cofatores valem. Ainda assim o padrão trocado é impossível para essas classes sempre que \(p+q=2^s3^k\), com \(k\ge0\), pois \(150641\equiv2\bmod3\). A afirmação também vale para os outros suportes do resultado.

Para as classes \(a=17,\ b=241\), a equação de Pell negativa tem a solução \(64^2-(17\cdot241)=-1\), e os dois cofatores também são primos \(1\bmod8\). Esse exemplo aritmético não afirma que exista um encontro para esses campos. O padrão trocado permanece aberto quando a equação negativa é solúvel ou quando primos ímpares de \(p+q\) se decompõem no campo comum.
