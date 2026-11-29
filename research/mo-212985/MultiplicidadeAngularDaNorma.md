# Multiplicidade na janela de Axler para uma norma fixa

Fixe qualquer inteiro \(S>0\), escreva \(N=8S+1\) e considere os pares de inteiros \(0<t<b\) com \(2T(t)-T(b)=S\), onde \(T(n)=n(n+1)/2\). Se houver uma coincidência das três somas com \(S=P(p)-P(b)\), necessariamente \(T(b)-T(t)=P(b)\). Assim, para \(b\ge905238547\), o par deve passar pela janela
\[
 F_{3/10}(\log b)<R_N(b)<F_{53/40}(\log b),\qquad
 R_N(b)=\frac{T(b)-S}{b^2},\quad
 F_c(w)=\frac1w+\frac1{2w^2}+\frac1{2w^3}+\frac c{w^4}.
\tag{1}
\]
Todas as afirmações abaixo valem para essa janela e para qualquer \(S\), sem uma hipótese sobre o tipo de potência ou os primos que dividem \(S\). Os limites (1) vêm dos teoremas 1.1 e 1.2 de Axler. [Artigo de Axler](https://numdam.org/item/10.5802/jtnb.1081.pdf)

## Largura angular

Ponha \(h=b-t\), \(z=2h\) e \(u=2b-4h+1\). Então \(u^2-2z^2=N\), \(2t+1=u+z\), \(2b+1=u+2z\). Nos pares da janela, o ângulo \(\theta=\log((u+z\sqrt2)/\sqrt N)\) é positivo. Seja \(w_0\ge20\) um limite inferior para \(\log b\) dos pares considerados. Valem
\[
 0<\theta<\frac{6}{7w_0},\qquad
 |\theta_1-\theta_2|<\frac{7}{8w_0^4}.
\tag{2}
\]

De fato, \(F_{53/40}(20)<1/19\). Como \(R_N(b)=h(2b+1-h)/b^2\), segue \(a=h/b<1/19\) e \(r=z/u=a/(1-2a+1/(2b))<1/17\). Em particular \(u>0\). Se \(b_1\le b\le b_2\) e os dois extremos passam por (1), então \(T(b_2)<2S\), pois \(R_N(b_2)<1/19\). Logo \(dR_N/d\log b=2S/b^2-1/(2b)>0\). Agora \(R_N(b)\le R_N(b_2)<1/19\), e a mesma derivada é \(1+1/(2b)-2R_N(b)>17/19\). Os polinômios de (1) decrescem em \(w\). Portanto
\[
 \log(b_2/b_1)<\frac{41}{40}\frac{19}{17}\,w_0^{-4}.
\]
Ao escrever \(2b+1=\sqrt N(\cosh\theta+\sqrt2\sinh\theta)\), a derivada de \(\log(2b+1)\) em \(\theta\) vira \(\sqrt2(1+r)/(1+2r)\), maior que \(4/3\) para \(0\le r<1/17\). Multiplicar o limite anterior por \(3/4\) dá a segunda desigualdade de (2).

Para a primeira, \(wF_{53/40}(w)<103/100\) quando \(w\ge20\). De \(R_N=a(2+1/b-a)\) vem \(a<(103/100)(19/37)/w\) e \(r<(19/17)a<3/(5w)\). Logo \(x=\tanh\theta=\sqrt2 r<(297/350)/w<1/23\), usando \(\sqrt2<99/70\). A cota \(\operatorname{artanh} x\le x/(1-x^2)\) implica \(\theta<6/(7w)\). Para um único par, escreva \(g=\gcd(u,z)\). Como \(N\equiv1\pmod8\), \(u\) é ímpar e \(z/g\ge2\) é par. Em particular o denominador reduzido \(u/g\) de \(z/u\) excede \(10\log b/3\) e \(N/g^2>11(\log b)^2\). Assintoticamente \(z/u\sim1/(2\log b)\), o que melhora essas duas cotas para \((4-o(1))\log b\) e \((16-o(1))(\log b)^2\), respectivamente.

## Fatores que distinguem dois pares

Considere \(\alpha_i=u_i+z_i\sqrt2\), \(\alpha_j=u_j+z_j\sqrt2\) de dois pares distintos da janela e seus ângulos \(\theta_i,\theta_j\). A ordem \(\mathbb Z[\sqrt2]\) é euclidiana pela norma absoluta. Ao arredondar as duas coordenadas do quociente ao inteiro mais próximo, cada erro tem módulo no máximo \(1/2\), logo o erro de norma é no máximo \(1/2\). Seja \(D\) a norma absoluta de um MDC dos dois elementos e \(m_-=N/D\). Um gerador do MDC pode ter as duas imersões positivas, ajustando por \(-1\) e pela unidade de norma \(-1\), \(1+\sqrt2\). Se dividirmos por esse gerador, sobram dois elementos integrais de norma \(m_-\). O produto do primeiro pelo conjugado do segundo tem coordenada racional
\[
 A=m_-\cosh(\theta_i-\theta_j)
   =\frac{u_i u_j-2z_i z_j}{D}.
\]
Tanto \(A\) como \(m_-\) são ímpares. Portanto \(A-m_-\ge2\). Pela série de Taylor, \(\cosh x-1\le(24/47)x^2\) para \(|x|\le1/2\), pois os termos após o quadrático têm razão no máximo \(x^2/12\). Com (2), isso dá
\[
 m_->5w_0^8,\qquad D<N/(5w_0^8). \tag{3}
\]
O mesmo cálculo para \(\alpha_i,\overline{\alpha_j}\) usa \(\theta_i+\theta_j\), positivo e menor que \(12/(7w_0)\). Se \(m_+=N/|\mathrm N\gcd(\alpha_i,\overline{\alpha_j})|\), segue
\[
 m_+>\tfrac54 w_0^2. \tag{4}
\]
O numerador de \(\sinh(\theta_i-\theta_j)/\sqrt2\), na escala \(m_-\), é o determinante inteiro \((z_i u_j-u_i z_j)/D\). A diferença das duas representações tem norma \(-2D(A-m_-)\), uma forma equivalente de ver a separação quadrática. As cotas (3) e (4) crescem mesmo quando o MDC de coordenadas é grande.

Para descrever quais fatores mudam, seja \(\ell^e\parallel N\) um primo decomposto. Escreva \(i_\ell,j_\ell\) para as valorações de \(\alpha_i,\alpha_j\) em uma das duas orientações de \(\ell\). As outras são \(e-i_\ell,e-j_\ell\). Então
\[
 v_\ell(m_-)=|i_\ell-j_\ell|,\qquad v_\ell(m_+)=|i_\ell+j_\ell-e|.
\]
Os primos inertes não aparecem nesses quocientes. Se \(g_i=\gcd(u_i,z_i)\), \(g_j=\gcd(u_j,z_j)\) e \(g_0=\gcd(g_i,g_j)\), as duas identidades de valores absolutos dão
\[
 m_-m_+=N/g_0^2,
 \qquad \gcd(m_-,m_+)=g_i g_j/g_0^2. \tag{5}
\]
Com efeito, para \(c_i=\min(i_\ell,e-i_\ell)\) e \(c_j=\min(j_\ell,e-j_\ell)\), a soma dos dois valores absolutos é \(e-2\min(c_i,c_j)\), e o menor é \(|c_i-c_j|\).

Em particular, fixe \(g_i=g_j=g\). Nesse estrato os dois quocientes são divisores unitários coprimos de \(M=N/g^2\). Se \(M=\ell^e K\) com \(\ell\nmid K\) e \(K\le(5/4)w_0^2\), cabe **no máximo um** corte positivo nesse estrato. Para dois cortes, o quociente que não recebe \(\ell^e\) seria no máximo \(K\), contradizendo (3) ou (4). Se apenas \(K\le5w_0^8\), cabe **no máximo dois**, pois quaisquer dois devem diferir na escolha binária da orientação de \(\ell^e\), a fim de que esta potência participe de \(m_-\).

## Cotas de multiplicidade sem fixar o MDC

Cada escolha de orientações tem no máximo um representante na janela, pela largura em (2). A menor unidade totalmente positiva maior que um é \(3+2\sqrt2\): em \(u^2-2z^2=1\) o menor \(z>0\) que funciona é 2, e reduzir por potências dessa unidade mostra que ela gera as unidades totalmente positivas. Elementos da mesma classe modular unidades têm, portanto, separação angular ao menos \(\log(3+2\sqrt2)\), se forem distintos.

Sejam \(e_\ell=v_\ell(N)\) nos primos decompostos e \(H=\prod(e_\ell+1)\). Para qualquer divisor \(D_0\le5w_0^8\) da parte decomposta de \(N\), a multiplicidade é no máximo
\[
 \prod_\ell\left\lceil\frac{e_\ell+1}{v_\ell(D_0)+1}\right\rceil. \tag{6}
\]
Divida, em cada coordenada de alocação, o conjunto \(\{0,\ldots,e_\ell\}\) em blocos consecutivos de \(v_\ell(D_0)+1\) inteiros. Duas alocações na mesma caixa teriam \(m_-\mid D_0\), contrariando (3). Outra cota, por bolas disjuntas, é
\[
 \frac{H}{\#\{d:d\mid\prod_\ell \ell^{\lceil e_\ell/2\rceil},\ d\le\sqrt5\,w_0^4\}}. \tag{7}
\]
Na caixa de alocações, a distância multiplicativa entre dois vetores é \(\prod_\ell\ell^{|i_\ell-j_\ell|}\) e satisfaz a desigualdade triangular multiplicativa. As bolas de raio \(\sqrt5\,w_0^4\) em torno das alocações admitidas são disjuntas por (3). Em cada coordenada existe um sentido com pelo menos \(\lceil e_\ell/2\rceil\) passos disponíveis, o que dá a cota inferior do denominador para o número de pontos em cada bola. Em toda a janela, \(\log b=\tfrac12\log N-\log2+O(1/\log N)\), por (1) e pela definição de \(R_N\).

Mesmo se (6) e (7) usarem apenas o divisor 1, \(H\le\exp((\log 2+o(1))\log N/\log\log N)\). Para ver isso, ponha \(L=\log N\), separe os primos em \(\ell\le L/(\log L)^3\) e os maiores. Os primeiros contribuem \(O(L/(\log L)^2)\) a \(\log H\), contando os inteiros até o limiar e usando \(e_\ell\le L/\log2\). Para os demais, \(\log(e_\ell+1)\le e_\ell\log2\) e \(\sum e_\ell\log\ell\le L\).

## O corte determinado pelas somas verdadeiras

Nos compostos \(b\ge4\), a função inteira \(F(b)=T(b)-2P(b)\) é estritamente crescente. Dois compostos consecutivos na lista crescente distam 1 ou 2, pois todo par a partir de 4 é composto. Se distam 1, o incremento de \(F\) é o novo composto. Se distam 2, o único índice intermediário é primo, e o incremento é \(b_{\rm novo}-(b_{\rm novo}-1)=1\). Em particular, entre quaisquer dois compostos \(b<c\) nessa faixa, \(F(c)-F(b)\ge\lceil(c-b)/2\rceil\).

As corridas de inteiros consecutivos na imagem de \(F\) têm comprimento no máximo 3. Uma corrida de três vem exatamente de três compostos pares consecutivos separados por dois primos gêmeos. Uma corrida de quatro exigiria três primos da forma \(p,p+2,p+4\) com \(p\ge5\), um deles divisível por 3.

Assim cada \(S\) determina no máximo um corte composto real com \(S=F(B)\). O corte, quando existe, pode ser recuperado por busca binária só nos pares, pois \(F(4)=0\) e essa subsequência cresce sem limite. Encontre o maior \(2j\) com \(F(2j)\le S\). Se há igualdade, achou-se \(B\). Se \(F(2j)<S<F(2j+2)\), o único índice ainda possível é \(2j+1\). Se ele for composto, sua soma vale \(F(2j)+2j+1\). Um corte verdadeiro determina ainda \(Y=C(B)\) e, caso exista, um único primo terminal \(p\) com \(P(p)=Y\).

O núcleo do Lean verificou a monotonicidade e que dois acertos com a mesma soma de intervalo têm o mesmo \(B,t,p\). Para reproduzir em Mathlib 4.33.1, use o arquivo publicado VerifiedRange.lean com o nome de módulo BaseDaProva.lean e compile-o com o enunciado oficial disponível em OMAStatements.S_mo_212985. Em seguida compile CorteDaSomaDoIntervalo.lean. [Teoremas sobre o corte](CorteDaSomaDoIntervalo.lean) · [Prefixos utilizados](VerifiedRange.lean) · [Enunciado incorporado ao projeto](https://github.com/lefttosolve2/open-math-agents/pull/12158)

## Muitas representações dentro das estimativas

As estimativas permitem multiplicidade maior que qualquer potência fixa de \(\log N\). Para demonstrar isso com dados construídos, tome \(n\) ímpar grande e \(k=\lfloor\sqrt n/4\rfloor\). Use
\[
 \eta=n+2\sqrt2,\qquad \sigma_j=c_j+2\sqrt2,\qquad c_j=3^{j-1}n^5\quad(1\le j\le k).
\]
Multiplique \(\eta\) por uma escolha de \(\sigma_j\) ou de seu conjugado para cada \(j\). Os \(2^k\) produtos têm a mesma norma positiva \(N_0=(n^2-8)\prod(c_j^2-8)\). Têm ângulos distintos a distância \(O(n^{-5})\) do ângulo central \(\theta_0=\operatorname{artanh}(2\sqrt2/n)\). De fato, os ângulos \(\operatorname{artanh}(2\sqrt2/c_j)\) decrescem por fator maior que 3 a cada passo, e o primeiro sinal em que duas escolhas diferem domina a soma das diferenças posteriores. Todos são positivos para \(n\) grande.

Para um ângulo \(\theta\), defina \(r(\theta)=\tanh(\theta)/\sqrt2\),
\[
 Q(\theta)=1-\frac{(1+r(\theta))^2}{(1+2r(\theta))^2},\qquad
 H_0(\theta)=\cosh\theta+\sqrt2\sinh\theta.
\]
Escolha o único \(W>0\) com \(F_{13/16}(W)=Q(\theta_0)\). Então \(W\sim n/4\). Escale todos os produtos por um mesmo inteiro \(g\), escolhido a distância no máximo 2 de \((2e^W+1)/(\sqrt{N_0}H_0(\theta_0))\), na classe \(n\prod_j c_j\pmod4\). Essa classe é ímpar. Para todo produto, a coordenada \(u+2z\) antes da escala é \(n\prod_j c_j\pmod4\), pois as coordenadas de \(\sqrt2\) de todos os fatores são pares. Logo os \(b\) depois da escala são inteiros pares, compostos em altura grande. Também \(\log\sqrt{N_0}\le\log n+5k\log n+k(k-1)\log(3)/2<n/10\) para \(n\) suficientemente grande, de modo que o arredondamento de \(g\) tem erro relativo exponencialmente pequeno.

Na escala comum \(N=g^2N_0\equiv1\pmod8\), os cortes são distintos, pois \(H_0\) é estritamente crescente em \(\theta>0\). Cada corte tem \(\log b=W+O(n^{-5})\) e
\[
 \frac{T(b)-(N-1)/8}{b^2}
 =Q(\theta)\bigl(1-(g\sqrt{N_0}H_0(\theta))^{-1}\bigr)^{-2}
 =Q(\theta_0)+O(n^{-5}).
\]
Os erros são uniformes em todas as escolhas de sinais. A margem de \(F_{13/16}(W)\) a cada extremo de (1) é \((41/80)W^{-4}\), maior que esses erros para \(n\) grande. Assim todos os \(2^k\) cortes passam por (1), e \(\log N\sim n/2\). Isso dá multiplicidade ao menos \(\exp((\sqrt2\log2/4+o(1))\sqrt{\log N})\) para uma sequência de normas inteiras. Os cortes são sintéticos, e sua construção impõe a norma, as paridades, a composição de \(b\) e as estimativas para a soma inferior. A igualdade com os prefixos verdadeiros é uma condição adicional.

O filtro angular mais largo usado na enumeração diádica restringe cada corte isolado. Aqui a largura \(O((\log b)^{-4})\) vale para \(S\) fixo e a separação (3) vem da comparação entre dois cortes na própria janela de Axler. [Filtro angular diádico](DyadicPrimeIntervalBound.md), [Fatores em duas representações quando \(S=2r^4\)](QuartasPotenciasNaDiferenca.md)

## Controles exatos

O verificador produz dois exemplos sintéticos com, respectivamente, **16** e **64** cortes distintos, todos pares e compostos. Para cada exemplo usa um único inteiro \(g\) e confere por frações racionais a janela de Axler para todos os cortes. A escolha numérica de \(g\) só gera os dados do controle. As verificações usam o inteiro resultante. O algoritmo euclidiano em \(\mathbb Z[\sqrt2]\) confere as duas cotas de norma residual e as identidades (5) em todos os 2.136 pares dos dois exemplos. Dois controles menores exercitam os casos de MDCs de coordenadas iguais e diferentes. Um controle por divisão de teste até 1.500 reproduz o crescimento nos compostos e o comprimento máximo das corridas. [Verificador](verificar_multiplicidade_angular_da_norma.py), [Resultados](multiplicidade_angular_da_norma_controles.json)
