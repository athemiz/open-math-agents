# Uma obstrução de classe para restos grandes de duas somas primas genuínas

Escreva \(P(x)\) para a soma dos primos até \(x\), e \(C(x)=x(x+1)/2-P(x)\). Para cada diagonal genuína \(Y=P(p)=C(B)\), defina
\[
 U=P(B),\quad X=8Y+1,\quad G=\gcd(X,U),\quad E=(X-82U)/G.
\]
Em toda a altura em aberto, \(E>0\), pois \(Y/U=T(B)/U-1>\log B-1.52\) e \(\log B>31.4\). **Se \(Y\) for triangular e \(E\) for primo fora de \(2,3,5,41\), então \(E\) pertence a um conjunto de densidade \(1/16\) entre os primos racionais.** Esse conjunto é o dos primos representados pela forma \(a^2+43ab+b^2\). Os primos que passam em todas as congruências primitivas dessa mesma forma têm densidade \(1/8\). Essas densidades dizem respeito aos valores primos possíveis do resto, e não aos índices \(B\). Não se assume limite superior para \(E\) nem para o resto da divisão das duas somas primas. [Cota de altura](../diagonal-das-somas/PassosEmPostosDistintos.md).

Para \(E\) composto ou primo, o número de inteiros positivos \(E\le x\) que podem ocorrer numa tripla é \(O(x/\sqrt{\log x})\). O caso \(P(482593)=C(142511)=9260197734\) ilustra uma exclusão que os testes de congruência deixam passar. Temos \(U=894566082,\ G=1,\ E=727163149\) primo. Há soluções primitivas da equação de norma módulo todo inteiro, mas não há solução inteira. O resto bruto \(4Y-41U\) é 363581574.

Além da condição da classe de ideais, a razão entre as coordenadas vem da soma genuína \(P(B)\). Ela reduz as contagens dos valores até \(x\) a \(O(x/\log x)\) para todos os restos e \(O(x/(\log x)^2)\) para os primos. Assim a densidade \(1/16\) do critério algébrico cai a zero para os possíveis restos primos de encontros reais. [Contagem com a altura de \(B\)](QuantosRestosGrandes.md).

## A redução do primo de nove dígitos a 31

Em uma tripla, \(G=g^2\), onde \(g=\gcd(B-t,B+t+1)\) e \(T(t)=Y\). As coordenadas coprimas \(u=(B-t)/g,\ v=(B+t+1)/g\) satisfazem \(u^2+v^2-43uv=E\). Portanto \(E\) é a norma de \(u-\alpha v\) na ordem \(\mathcal O=\mathbb Z[\alpha]\), em que \(\alpha=(43+\sqrt{1845})/2\) tem norma um e traço 43. [Identidade primitiva](LacunaAposDivisao.md).

Mais geralmente, para \(n\ge3\) e \(\alpha_n=(n+\sqrt{n^2-4})/2\), **toda norma inteira positiva \(m<n+2\) na ordem \(\mathbb Z[\alpha_n]\) é quadrada**. Com efeito, se \(\mathrm N(\gamma)=m>0\), troque o sinal de \(\gamma\) e multiplique por uma potência da unidade positiva \(\alpha_n\) para ter \(\sqrt{m/\alpha_n}\le\gamma\le\sqrt{m\alpha_n}\). Então \(\gamma=a+b\alpha_n\) satisfaz
\[
 |b|=\frac{|\gamma-m/\gamma|}{\sqrt{n^2-4}}\le\sqrt{\frac{m}{n+2}} .
\]
Logo \(b=0\). Para \(n=43\), isso exclui a norma 31.

No entanto, uma multiplicação de dois inteiros grandes dá
\[
                 \mathrm N(8615+53053\alpha)=31\cdot727163149.
\]
Se \(E=727163149\) fosse a norma de \(\beta\), o ideal \((\beta)\) teria índice primo \(E\) e o quociente seria um corpo. De \(\beta\mid\gamma\bar\gamma=31E\), com \(\gamma=8615+53053\alpha\), segue \(\beta\mid\gamma\) ou \(\bar\beta\mid\gamma\). Dividir \(\gamma\) pelo fator correspondente produziria norma positiva 31, impossível. Este argumento elementar vale para qualquer traço \(n\), qualquer primo positivo \(E\) e qualquer inteiro positivo não quadrado \(c<n+2\) para o qual \(cE\) seja norma. A comparação direta das somas e os produtos inteiros constam do [verificador](check_large_norm_class.py).

Pode-se verificar o cancelamento apenas com inteiros. Escreva \(F(x,y)=x^2+43xy+y^2\), \(A=8615,\ B_0=53053\). Vale
\[
 (Ax-B_0y)(B_0x-Ay)=AB_0 F(x,y)-F(A,B_0)xy .
\]
Se \(F(x,y)=E\), o primo \(E\) divide ao menos um dos fatores. Se dividir o primeiro, também divide \(B_0x+(A+43B_0)y\): multiplicando essa segunda expressão por \(A\) e subtraindo \(B_0(Ax-B_0y)\), obtemos \(31Ey\). Se dividir o outro, também divide \(Ax+(43A+B_0)y\) pelo mesmo cálculo trocando \(A,B_0\). Nos dois casos a norma do par de múltiplos é \(31E^2\), pela multiplicação de normas. Dividir as coordenadas por \(E\) daria \(F=31\).

O arquivo Lean verifica a primalidade de 727163149 e as duas impossibilidades, para todos os pares de inteiros. Para um resto composto arbitrário, uma fração contínua determina um multiplicador pequeno para cada raiz modular e a órbita da unidade determina o corte. [Certificado Lean](NormGap.lean) · [Critério para restos de qualquer tamanho](UmConvergentePorRaiz.md).

## Quais obstruções sobrevivem a todas as congruências

**Restrição sem hipótese de primalidade.** Nenhum primo inerte em \(K=\mathbb Q(\sqrt{205})\) fora de \(2\cdot1845\) pode dividir \(E\): a redução da forma quadrática é anisotrópica nesse primo e exigiria dividir ambas as coordenadas primitivas. Daí a cota para o número de valores. De fato, seja \(f(m)\) o indicador de que \(m\) não tem nenhum desses fatores proibidos. Pelo produto de Mertens em progressões de módulo 205,
\[
        \sum_{m\le x} f(m)/m\ \le\
        \prod_{\substack{q\le x\\f(q)=1}}(1-1/q)^{-1}
          \ll \sqrt{\log x}.
\]
Aqui metade das classes reduzidas tem caráter quadrático \(+1\). Expandindo \(\log m\) em potências primas nos inteiros permitidos e invertendo as somas, a cota de Chebyshev \(\sum_{q^j\le y}\log q\ll y\) dá
\[
       \sum_{m\le x} f(m)\log m\ \ll\ x\sum_{a\le x}f(a)/a .
\]
Como \(\sum_{m\le x}\log(x/m)\ll x\), segue \(\sum_{m\le x}f(m)\ll x/\sqrt{\log x}\). O argumento conta valores inteiros distintos do resto normalizado. Uma coincidência individual ainda pode produzir um dos valores desse conjunto de densidade zero. [Williams, teorema de Mertens em progressões](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).

A ordem tem discriminante \(1845=3^2\cdot5\cdot41\). Para um primo positivo \(\ell\nmid 2\cdot1845\), a norma representa \(\ell\) primitivamente sobre todos os \(\mathbb Z_q\) se e somente se
\[
             (\ell/3)=(\ell/5)=(\ell/41)=1
\]
em símbolos de Legendre. Nos três primos do discriminante a forma reduz-se ao quadrado de uma forma linear. Uma raiz quadrada da unidade \(\ell\) levanta a todas as potências e fornece a recíproca local. No próprio \(\ell\), as condições em 5 e 41 e a reciprocidade quadrática dão \((205/\ell)=1\), logo a ordem local é o produto \(\mathbb Z_\ell\times\mathbb Z_\ell\); basta usar \((1,\ell)\) nesse produto. Em qualquer outro primo ímpar a norma da álgebra quadrática separável sobre o corpo residual assume toda unidade; uma solução não nula tem gradiente não nulo e levanta. Em 2, \((1,0)\) é solução módulo 2 com derivada ímpar na segunda coordenada. O teorema chinês dos restos dá a solução primitiva módulo cada inteiro. Os três caracteres independentes nos módulos coprimos dão densidade \(1/8\) pelo teorema de Dirichlet. Em \(E=727163149\), as raízes módulo \(3,5,41\) podem ser tomadas como \(1,2,8\), respectivamente.

Para representar o primo sobre os inteiros, um dos dois ideais sobre \(\ell\) precisa ser principal com gerador totalmente positivo. Isso também é suficiente. A norma de um gerador é então \(\ell\), e a coprimalidade dos coeficientes decorre da primalidade de \(\ell\). Seja \(h^+(\mathcal O)\) o número de classes estritas de ideais invertíveis. As classes são um quociente do grupo de classes de raio do condutor e dos dois lugares reais: longe do condutor, estende-se e contrai-se o ideal, e um gerador totalmente positivo congruente a 1 módulo o condutor é trivial no quociente. Pelo teorema de Chebotarev, os ideais primos do corpo se equidistribuem nessas classes. Os ideais de grau dois contribuem \(O(\sqrt x)\) até norma \(x\). Para a classe principal, os dois ideais de grau um sobre o mesmo primo racional contam juntos, logo a densidade entre os primos racionais é \(1/(2h^+(\mathcal O))\). Esse argumento vale para todo traço \(n\ge3\), com a ordem correspondente. [Ideais fora do condutor](https://kconrad.math.uconn.edu/blurbs/gradnumthy/conductor.pdf) · [Chebotarev e classes de raio](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec28.pdf).

Aqui \(K=\mathbb Q(\sqrt{205})\) tem número de classes ordinário 2 e unidade fundamental \(\alpha\), de norma positiva. Há também uma conta curta. A cota de Minkowski é \(\sqrt{205}/2<8\), e 2 é inerte. Os elementos \((15+\sqrt{205})/2,(13+\sqrt{205})/2,(11+\sqrt{205})/2\) têm normas \(5,-9,-21\). O primeiro torna principal o primo ramificado sobre 5. O segundo tem seu ideal apoiado em apenas um dos primos sobre 3; o terceiro relaciona as classes sobre 7 e 3. Não há norma \(\pm3\), pela redução módulo 5. Isso prova que o número de classes é 2. Se uma unidade \(1<z<\alpha\) existisse, escrevendo \(z=(x+y\sqrt{205})/2\) teríamos \(1\le y\le3\) pela conjugação \(z'=\pm1/z\). A única possibilidade entre \(x^2=205y^2\pm4\) nessa faixa é \(x=43,y=3\), que já dá \(\alpha\).

A ordem tem condutor 3 e contém todas as unidades maximais. Como 3 se decompõe em \(K\), a fórmula relativa do número de classes fornece o fator \(|(\mathcal O_K/3\mathcal O_K)^\times|/|(\mathbb Z/3)^\times|=4/2=2\). O número de classes ordinário na subordem é 4. Ambas as imersões de \(\alpha\) são positivas, portanto não há unidade de norma negativa, e \(h^+(\mathcal O)=8\). Segue a densidade anunciada \(1/16\). [Dados independentes do corpo](https://www.lmfdb.org/NumberField/2.2.205.1) · [Conta das classes de uma ordem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/conductor.pdf).

## Uma forma explícita para os primos excluídos e uma regra para produtos

O ideal \(\mathfrak q=(31,\alpha-8)\) tem norma 31. Sua classe estrita \(c\) tem ordem dois. A norma 31 é impossível e \(\mathrm N(3+7\alpha)=31^2\); os coeficientes são coprimos, e o elemento totalmente positivo pertence a apenas um dos ideais sobre 31. Assim o quadrado de uma das classes conjugadas é trivial. O elemento \(\gamma\) acima também é totalmente positivo e tem norma \(31E\), de modo que os dois ideais sobre \(E\) pertencem à mesma classe \(c=c^{-1}\).

Os primos positivos \(\ell\nmid 2\cdot31\cdot1845\) representados por
\[
                    31r^2+27rs-9s^2
\]
formam precisamente a classe \(c\) entre os primos decompostos: multiplicar por 31 dá \(\mathrm N(31r+(\alpha-8)s)\), e \(31,\alpha-8\) são uma base de \(\mathfrak q\). Reciprocamente, o produto de \(\mathfrak q\) com um ideal primo de classe \(c\) é principal com gerador totalmente positivo. Por ser uma classe de ordem dois, ela também tem densidade \(1/16\) entre os primos racionais. Todo primo dessa forma passa nas três condições locais: \(31\) é um quadrado não nulo nos corpos residuais de 3, 5 e 41, e \(31\ell\) é uma norma unitária nesses lugares. Para o primo do exemplo usam-se \(r=13969,s=53053\).

Para qualquer inteiro \(E'=31^a\,727163149^b\,139^d\,241^f\) de expoentes não negativos, **há uma representação inteira primitiva de norma \(E'\) se e somente se \(a+b\) é par**. Todos esses inteiros são normas primitivas em cada completamento. Os ideais sobre 139 e 241 são principais de classe estrita trivial, pois \(46-\alpha\) e \(48-\alpha\) são totalmente positivos com essas normas. Em cada um dos quatro primos, a primitividade exige concentrar toda a potência em apenas um dos dois ideais, ambos com a mesma classe nesse caso. A classe do produto é \(c^{a+b}\). Quando ela é trivial, um gerador totalmente positivo tem a norma pretendida, e não é divisível por inteiro primo algum. A solubilidade local vem dos três testes de unidades nos primos do discriminante, da decomposição nos quatro primos do suporte e da norma sobre as unidades nos demais lugares. A paridade ímpar exclui a tripla em qualquer altura que produza um desses restos normalizados. Falta uma obstrução obrigatória para os demais restos produzidos pelas duas somas genuínas.
