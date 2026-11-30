# Todos os cortes inferiores de um bloco no salto primo

Fixe um primo ímpar \(p\), escreva \(W=P(p-1)\) e \(S=W+p\), e considere os índices inteiros \(t\) com \(W<T(t)\le S\). Aqui \(T(t)=t(t+1)/2\), \(P(x)\) soma os primos até \(x\), e \(C(x)=T(x)-P(x)\). Para cada \(t\), seja \(b_t\) o primeiro corte não primo com \(C(b_t)\ge T(t)\). Além dos polinômios que testam o corte superior, agora usamos um polinômio para cada corte inferior distinto \(b_t\).

Para todo \(p\) suficientemente grande, podemos usar simultaneamente todos os índices e cortes de qualquer bloco de diâmetro até \((1/4-\varepsilon)\log\log p\), para \(0<\varepsilon<1/4\) fixo. Também podemos usar o salto completo sempre que todos os \(b_t\) estiverem na mesma lacuna prima. Em \([X,2X]\), essa última condição vale fora de um conjunto de \(O(X/(\log X)^{3/2})\) primos \(p\).

## Polinômios e escalas dos cortes

Para um conjunto de índices do salto, considere os polinômios

\[
 F_t(r)=r^2+2x_t r+A,\qquad G_b(r)=r^2+2y_b r+D_b,
\quad x_t=2t+1,\quad y_b=2b+1,\quad A=8W+1,\quad D_b=A+8P(b).
\]

O índice \(b\) percorre os valores distintos de \(b_t\) para os índices selecionados. Reduzidos módulo \(p\), \(F_t\) e \(G_b\) são quadrados exatamente quando \(T(t)=S\) e \(C(b)=S\), respectivamente. Com efeito,

\[
 A-x_t^2=8(W-T(t)),\qquad D_b-y_b^2=8(W-C(b)).
\]

Temos \(0<T(t)-W\le p\) e, pela minimalidade do corte, \(0<C(b)-W<p+b\). Para \(p\) grande, \(b<p\), de modo que o único múltiplo positivo de \(p\) em cada faixa é \(p\).

Escreva \(L=\log p\). Pelo teorema dos números primos e soma parcial, \(W,S\sim p^2/(2L)\). Segue, uniformemente no salto, que \(t\sim p/\sqrt L\) e \(b_t\sim p/\sqrt L\). Para a segunda equivalência usamos \(C(b_t)=T(t)+O(b_t)\) e \(C(b_t)\sim b_t^2/2\). Além disso, \(P(b_t)\sim p^2/(2L^2)\), logo \(P(b_t)>p\) para \(p\) grande. Portanto \(T(b_t)=C(b_t)+P(b_t)>S\) e **cada \(b_t\) é maior que todos os índices \(t\) do salto**. A diferença \(T(b_t)-T(t)=P(b_t)+O(b_t)\) também dá \(b_t-t=O(b_t/L)\). Como incrementos sucessivos de \(T\) têm tamanho \(\asymp p/\sqrt L\), há \(O(\sqrt L)\) índices no salto inteiro.

Retire os polinômios que são quadrados. Nos dois regimes, provaremos que o produto de qualquer subfamília não vazia dos restantes tem uma raiz não nula de multiplicidade ímpar em \(\overline{\mathbb F}_p\). A condição equivale a excluir produtos da forma \(c r^j\) vezes um quadrado em \(\mathbb F_p(r)\).

## O salto completo dentro de uma lacuna inferior

Quando todos os cortes \(b_t\) estão na mesma lacuna, o valor \(P(b)\) é constante, logo \(D_b=D\). Dentro de cada família, os suportes de raízes não nulas dos polinômios restantes são disjuntos. A subtração de dois de seus polinômios dá \(2(x_t-x_{t'})r\) ou \(2(y_b-y_{b'})r\), com coeficiente não nulo módulo \(p\).

Se \(A,D\ne0\), cada polinômio restante tem duas raízes distintas e não nulas, e cada família forma um emparelhamento sobre as raízes. Se todas as multiplicidades da união selecionada fossem pares, cada raiz presente pertenceria a uma aresta de cada família. Assim, as duas famílias selecionadas teriam o mesmo número \(m>0\) de polinômios e a mesma soma de raízes. Por Viète,

\[
 \sum_{b} y_b-\sum_t x_t\equiv0\pmod p.
\]

A diferença é positiva, pois cada \(b\) é maior que cada \(t\). Ela é \(o(p)\) porque \(m=O(\sqrt L)\) e todos os centros são \((2+o(1))p/\sqrt L\), uniformemente. Isso exclui a congruência.

Se exatamente um dos constantes \(A,D\) é zero, a respectiva família tem suportes unitários nas raízes \(-2x_t\) ou \(-2y_b\). Para que uma subfamília tenha multiplicidades pares, as duas raízes de qualquer par selecionado da outra família teriam de aparecer entre esses suportes unitários. Por Viète, o centro do par seria a soma dos dois centros correspondentes, módulo \(p\). Essa soma é maior que o centro do par e menor que \(p\), pela escala uniforme dos centros. Se \(A=D=0\), todos os suportes são unitários e distintos. Isso encerra os casos com coeficiente constante zero.

Para estimar as exceções, se um primo inferior \(q\) separa \(b_{t_1}<q<b_{t_2}\), então \(W<C(q)<S\). A primeira desigualdade segue de \(C(q)\ge T(t_1)>W\). Para a segunda, a minimalidade de \(b_{t_2}\) dá \(C(q)<T(t_2)\le S\), pois um valor alcançado em \(q\) já foi alcançado num corte não primo anterior. Os intervalos \((W,S)\) para primos superiores distintos são disjuntos. Cada \(q\) pode, portanto, certificar a exceção de um único \(p\). Para \(p\in[X,2X]\), os primos inferiores relevantes são \(O(X/\sqrt{\log X})\) em tamanho, e seu número é \(O(X/(\log X)^{3/2})\).

## Um bloco que pode atravessar lacunas inferiores

Tome um bloco não vazio de diâmetro inteiro no máximo \(K\), onde \(1\le K\le(1/4-\varepsilon)\log L\). Se o bloco tiver um só índice, use \(K=1\). Denote por \(b_0\) e \(b_1\) os menores e maiores cortes do bloco. Temos \(b_1-b_0\le2K\). De fato, a diferença dos alvos extremos é no máximo \(K t_{\max}<K b_0\). Nos primeiros \(2K\) passos após \(b_0\), os \(K\) inteiros pares, todos compostos, contribuem mais de \(K b_0\) para \(C\). Logo o maior alvo já foi alcançado nesse intervalo. Em particular, os centros do bloco satisfazem

\[
 x_t=2b_0+O(b_0/L+K),\qquad y_b=2b_0+O(K).
\tag{1}
\]

Uma raiz não nula comum a dois \(G_b,G_{b'}\), com \(b<b'\), tem o representante racional

\[
 \rho=-2\frac{P(b')-P(b)}{b'-b}\pmod p.
\tag{2}
\]

A diferença de prefixos no numerador é positiva. Se fosse zero, os dois polinômios teriam o mesmo coeficiente constante, com suportes disjuntos fora de zero. Como \(b,b'\) não são primos e há no máximo \(\lfloor(b'-b)/2\rfloor\) ímpares estritamente entre eles, temos

\[
 b_0/K\le -\rho\le b_1
\tag{3}
\]

para o representante racional de (2). A cota inferior usa pelo menos um primo intermediário e \(b'-b\le2K\).

Todos esses denominadores dividem \(M_K=\operatorname{mmc}(1,\ldots,2K)\). Pelo teorema dos números primos, \(\log M_K=\psi(2K)\), com \(\psi(u)\sim u\), e \(K M_K=o(\sqrt L)\) uniformemente na faixa escolhida. Como \(b_0\sim p/\sqrt L\), uma diferença racional de tamanho \(O(Kb_0)\) com denominador divisor de \(M_K\) que seja zero módulo \(p\) é zero em \(\mathbb Q\). De fato, ao multiplicar por \(M_K\), ela é um múltiplo inteiro de \(p\) com módulo menor que \(p\). Isso se aplica às comparações abaixo e garante que dois representantes de uma mesma raiz dados por (2) coincidem racionalmente.

### Caso \(A\ne0\)

Suponha que uma subfamília não vazia tenha todas as multiplicidades pares nas raízes não nulas. Para cada raiz \(v\), denote por \(f_v\in\{0,1\}\) e por \(g_v\ge0\) suas incidências entre os \(F_t\) e os \(G_b\) selecionados. O fato de \(f_v\le1\) usa o coeficiente constante comum \(A\ne0\). Se \(f_v=0\), então \(g_v\) é par e não negativo. Se \(f_v=1\), então \(g_v\) é ímpar e pelo menos um. Portanto

\[
 m_v=\frac{g_v-f_v}{2}\in\mathbb Z_{\ge0}.
\]

Sempre que \(m_v>0\), temos \(g_v\ge2\), de modo que \(v\) possui um representante racional \(\rho_v\) como em (2). Sejam \(n_F,n_G\) os números de polinômios selecionados e \(s_G\) o número de \(G_b\) selecionados com \(D_b=0\). Esses \(s_G\) polinômios contribuem uma única raiz não nula cada um. Assim, com \(d=n_G-n_F\), a contagem de incidências dá

\[
 \sum_v m_v=d-s_G/2\le d,\qquad d\ge0.
\tag{4}
\]

Somando os valores das raízes com multiplicidades, Viète dá

\[
 \sum_b y_b-\sum_t x_t\equiv-\sum_{m_v>0}m_v\rho_v\pmod p.
\tag{5}
\]

Omitir a raiz zero quando \(D_b=0\) não altera a soma das raízes. Em (5) a diferença é \(O(Kb_0)\), com denominador divisor de \(M_K\), logo temos uma igualdade racional. Se \(d>0\), por (1) seu lado esquerdo vale \(2d b_0+O(Kb_0/L+K^2)=2d b_0+o(b_0)\). Por (3) e (4), o direito é no máximo \(d b_1=d b_0+o(b_0)\), o que é impossível. Se \(d=0\), todos os \(m_v\) são zero. Os dois lados selecionaram o mesmo número positivo de polinômios, e todo \(y_b>x_t\), então o lado esquerdo é positivo e o direito é zero.

### Caso \(A=0\)

Cada \(F_t\) tem uma única raiz não nula, \(-2x_t\sim-4b_0\), e essas raízes são distintas. Nenhuma dessas raízes pode pertencer a dois \(G_b\), pois as raízes partilhadas por dois \(G_b\) têm representantes em \([-b_1,-b_0/K]\), por (3). A comparação se faz em \(\mathbb Q\) pelo limite para \(M_K\).

Em uma subfamília com multiplicidades pares, uma raiz não nula de um \(G_b\) deve ser uma raiz de um \(F_t\) selecionado ou uma raiz partilhada por pelo menos dois \(G_b\) selecionados. Um \(G_b\) com \(D_b=0\) tem como única raiz não nula \(-2y_b\), que não é de nenhum desses tipos. Se \(D_b\ne0\), duas raízes do primeiro tipo somariam \(-(8+o(1))b_0\), e duas do segundo somariam pelo menos \(-2b_1\). Nenhuma dessas somas pode ser \(-2y_b=-(4+o(1))b_0\), sequer módulo \(p\). Se há uma de cada tipo, Viète exige que a raiz partilhada valha \(-2(y_b-x_t)\), depois de passar à igualdade racional. Pela estimativa (1), seu módulo é \(O(b_0/L+K)=o(b_0/K)\), contrariando (3). Portanto a subfamília não contém nenhum \(G_b\). Como as raízes não nulas dos \(F_t\) são distintas, também não pode conter nenhum \(F_t\).

## Aplicação aos primos auxiliares

Em cada regime, se restarem \(k'\) polinômios, todo padrão de \(k'\) sinais de Legendre aparece nos primos auxiliares dos intervalos de [Padrões no salto](PadroesNoSalto.md), com proporção \(2^{-k'}(1+o(1))\). A expansão nos produtos de sinais usa somente caracteres quadráticos de polinômios com uma raiz não nula de multiplicidade ímpar. Os pesos são, portanto, não excepcionais para Fouvry–Kowalski–Michel, com condutor \(O(k')\) e \(k'=O(\sqrt L)\). Os zeros são retirados antes de contar os padrões. As coordenadas quadradas são positivas nas demais parcelas. Assim há primos auxiliares que dão sinal negativo simultaneamente a todos os testes falsos do bloco, ou a todos os testes falsos do salto quando os cortes inferiores estão na mesma lacuna. [Fouvry–Kowalski–Michel, Teorema 1.5 e Corolário 1.12](https://people.math.ethz.ch/~kowalski/weights-over-primes.pdf)
