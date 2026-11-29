# Crivo cúbico e paridade da fatoração nos dois cortes

Seja \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\,q\text{ primo}}q\) e \(C(x)=T(x)-P(x)\). Escreva \(P^-(n)\) para o menor fator primo de \(n>1\). Para qualquer \(0<c<3/20\), as trocas do checkpoint 290 podem ser feitas de modo que toda parcela inserida seja um produto de três primos distintos e satisfaça

\[
P^-(n)>(1-2n^{-c})n^{1/3}.
\]

Em particular, todas as parcelas selecionadas têm \(\mu(n)=\lambda(n)=-1\). A construção mantém as janelas genuínas de pertinência nos três cortes, a contagem por classe módulo qualquer \(M\) fixado, e os erros globais \(O_M(1)\) na contagem e \(O_M(x)\) na soma. Resulta um conjunto auxiliar com encontros isolados arbitrariamente altos. Já havia construções de semiprimos com menor fator perto da raiz quadrada e de produtos de três primos com menor fator acima de potências fixas de expoente inferior a \(1/3\). [Checkpoint 290](../cortes-controle/TrocasBalanceadasNosCortes.md) · [Semiprimos quase quadrados](../../BalancedSemiprimesAtTheCutoffs.md) · [Trocas anteriores com três fatores](../../ThreePrimeFactorChanges.md)

A fronteira exata tem uma prova curta. Se \(\lambda(n)=-1\), um composto \(n\) tem pelo menos três fatores primos com multiplicidade. Logo \(P^-(n)\le n^{1/3}\). A mesma implicação vale com \(\mu(n)=-1\), que exige três fatores distintos no caso composto. Assim, para \(n>1\), combinar qualquer um desses sinais com a exclusão de todos os fatores até \(\lfloor n^{1/3}\rfloor\) caracteriza exatamente os primos. A construção mantém os dois sinais mesmo com a exclusão de divisores até uma distância aditiva \(O(n^{1/3-c})\) dessa fronteira.

## Três primos quase iguais em uma classe fixa

Fixe \(M\) par e \(11/20<\theta<1\). Para cada inteiro suficientemente grande \(N\equiv3\pmod M\), há pelo menos \(N^{2\theta-o(1)}\) representações ordenadas de \(N\) por três primos em \(1\bmod M\), com cada primo a distância \(O(N^\theta)\) de \(N/3\).

Para obter a versão em progressões, adaptamos a prova do Teorema 2.1 de Matomäki, Maynard e Shao. Tome \(v=N/3\), \(W_0=\prod_{\ell\le0.1\log\log v}\ell\), onde \(\ell\) percorre os primos, e \(W=\operatorname{lcm}(M,W_0)\). Escolha classes reduzidas \(b_1,b_2,b_3\) módulo \(W\), todas \(1\bmod M\), cuja soma seja \(N\bmod W\). Isso é possível pelo teorema chinês dos restos. Nos primos que dividem \(M\) as três classes ficam fixadas. Em cada outro primo ímpar \(\ell\), escolha \(b_1=1\) e evite \(0,N-1\) para \(b_2\), de modo que \(b_3=N-1-b_2\) também seja não nulo. [Matomäki, Maynard e Shao, Teorema 2.1 e Proposição 3.1](https://arxiv.org/html/1610.02017#S3)

As três hipóteses de transferência continuam válidas com esse \(W\). Para a densidade, qualquer progressão usada na Proposição 3.1 com pelo menos \(\eta\) vezes o comprimento total tem passo \(j\le1/\eta\) nas coordenadas reescaladas. O passo original \(jW\) é menor que \(\log v\) em altura suficiente, e \(jW/\varphi(jW)=W/\varphi(W)\), pois todo primo divisor de \(j\) já divide \(W\). Aplica-se a condição (2) do Teorema 2.1 com \(\alpha^-=0.99\). Para o majorante, faça \(k=W/W_0\), constante em altura suficiente. Na progressão \(n\equiv b_i\pmod{W_0}\), o indicador da classe mais fina \(n\equiv b_i\pmod W\) é

\[
\frac1k\sum_{h=0}^{k-1}\exp(2\pi i h(n-b_i)/W).
\]

Portanto a estimativa original na condição (1) do Teorema 2.1 se transfere a \(W\) por média sobre essas \(k\) frequências deslocadas. Como \(W_0,W\) têm os mesmos fatores primos, \(W_0/\varphi(W_0)=W/\varphi(W)\) e \(\varphi(W)=k\varphi(W_0)\). Aplicar a estimativa original com tolerância \(\eta/k\) basta para a tolerância \(\eta\) no módulo \(W\), com a mesma constante \(\alpha^+<2.9\). Isso inclui as potências de primos que ocorrem em \(M\). A terceira hipótese de transferência, a estimativa de restrição da nota 2 na prova do Teorema 2.1, aplica-se às mesmas formas lineares com passo polilogarítmico. [Majorante de crivo](https://arxiv.org/html/1610.02017#S5)

A convolução tem cota inferior de ordem \((v^\theta/W)^2\), e cada fator do peso é \(O(\log v)\). Dividindo pelo cubo desse máximo obtém-se a quantidade afirmada. Se \(F\) primos forem proibidos, há \(O((F+1)N^\theta)\) representações que os usam ou repetem algum primo. Fixar um termo proibido, ou impor a coincidência de dois termos, deixa no máximo um termo livre. Portanto qualquer quantidade limitada de exclusões permite escolher três primos distintos e novos. A condição (2) do Teorema 2.1 também dá a existência de pelo menos dois primos em \(1\bmod M\) num intervalo de comprimento \(V^{\beta}\) a altura \(V\) para qualquer \(\beta>11/20\). Basta escolher o expoente da condição estritamente abaixo de \(\beta\).

## Realizar um deslocamento numa célula

Fixe \(17/20<\alpha<1\). Na escala \(X\), use \(H=\lfloor X^\alpha\rfloor\) e uma célula \((m-H/2,m+H/2)\) com \(m\asymp X\). Seja \(e\in M\mathbb Z\), \(|e|\le H/16\), o deslocamento desejado. Escolha

\[
11/20<\theta_2<\min(3\alpha-2,1-3c),\qquad
11/20<\theta_1<\alpha.
\]

Ponha \(v=m^{1/3}\) e \(\delta=m^{-c}\). Selecione dois primos distintos \(r<s\) em classe \(1\bmod M\) na faixa \(((1-\delta)v,(1-\delta/2)v)\). A largura é \(v^{1-3c}/2\), acima do expoente de existência anterior. Seja \(d=rs\) e escolha \(U\equiv3\pmod M\) com \(|dU-3m|\le Md/2\). O inteiro \(U\) é ímpar e \(dU-e\equiv3\pmod M\).

Represente \(U\) por três primos distintos \(u_i\equiv1\pmod M\), cada um a distância \(O(v^{\theta_2})\) de \(U/3\). Como \(U/3=m/d+O_M(1)\) e \(m/d\ge v/(1-\delta/2)^2\), temos \(u_i>v\) em altura suficiente. Aqui \(v^{\theta_2}=o(\delta v)\). Insira os três produtos \(n_i=du_i\), todos em classe \(1\bmod M\). Cada produto difere de \(m\) por \(O_M(X^{(2+\theta_2)/3})=o(H)\), e \(n_i^{1/3}=v(1+o(\delta))\). Logo o menor fator \(r\) excede \((1-2n_i^{-c})n_i^{1/3}\).

Represente \(dU-e\) por três primos distintos em classe \(1\bmod M\) a distância \(O(X^{\theta_1})\) de \((dU-e)/3\), e retire esses primos. Como \(dU-3m=O_M(X^{2/3})\) e \(|e|\le H/16\), todos estão na mesma célula. As duas triplas dão diferença \(e\) exatamente, com a mesma contagem por classe antes e depois da célula. Para fazer um número limitado de deslocamentos na mesma célula, só é preciso excluir as escolhas anteriores em cada representação, mantendo \(r,s\) fixos.

## Compensar os deslocamentos nas bandas

Uma banda de comprimento fixo proporcional a \(X\) e a distância \(\asymp X\) da origem comporta \(\asymp X/H\) células disjuntas. Qualquer \(E\in M\mathbb Z\) com \(|E|\le KX\) pode ser dividido em \(O(1+|E|/H)\) deslocamentos de um único sinal, cada um múltiplo de \(M\) com módulo no máximo \(H/16\). Basta tomar repetidamente o maior múltiplo de \(M\) até \(H/16\), com o sinal de \(E\), e acrescentar o resto. Distribua os deslocamentos pelas células, com \(O_K(1)\) em cada. Num prefixo interno à banda, os erros de contagem vêm só de uma célula, e o erro de soma é a soma acumulada de módulo até \(|E|\), mais \(O_K(X)\) da célula ativa. Após a banda a contagem foi restaurada e a soma difere da genuína por \(E\).

Use os pares de bandas \([21x/40,17x/20]\), \([23x/20,59x/40]\) para cada \(x=b,p\). Substitua o módulo fixado por seu mínimo múltiplo comum com 2. Aplique \(+E_C,-E_C\) nas bandas de \(b\) e \(-E_P,+E_P\) nas bandas de \(p\), com \(E_C=C(b)-T(t)\) e \(E_P=P(p)-T(t)\) positivos e divisíveis por \(M\). A proposição dos restos simultâneos produz tais triplas em altura arbitrária, com \(E_C<E_P\), \(b\sim t\sim p/\sqrt{\log p}\). A classe de cada alteração é \(1\bmod M\). Cada par de bandas volta à soma original e as janelas em torno dos três cortes permanecem genuínas, como no checkpoint 290. Separando suficientemente os estágios, o conjunto resultante tem os erros globais declarados e os encontros são isolados até distância \(\lfloor p/(4t)\rfloor\) em índice triangular. De fato os prefixos selecionados adjacentes ao valor comum distam pelo menos \(p\), enquanto os respectivos incrementos triangulares nessa faixa têm módulo menor que \(p\) em altura suficiente. [Restos simultâneos](../contagem/TwoCanonicalOvershoots.md)

## Identidade ponderada que distingue as trocas

Use \(S(x)=\sum_{n\in S,n\le x}n\) quando \(S\) denota um conjunto de parcelas e ponha, para \(z\ge2\),

\[
R^-_z(x)=\sum_{\substack{2\le n\le x\\P^-(n)>z,\ \lambda(n)=-1}}n,\qquad
D_{3,S}(x,z)=\sum_{\substack{a,b,d\in S\\z<a\le b\le d,\ abd\le x}}abd.
\]

Se \((z+1)^5>x\), todo termo de \(R^-_z(x)\) tem um ou três fatores primos, com multiplicidade. A fatoração única, ordenada, prova a identidade

\[
P(x)=P(z)+R^-_z(x)-D_{3,\mathbb P}(x,z)\quad(z\le x).
\]

Os produtos podem ser computados só com prefixos em pequenos quocientes. Sua expressão para um conjunto \(S\) é

\[
D_{3,S}(x,z)=
\sum_{\substack{a\in S\\z<a,\ a^3\le x}} a
\sum_{\substack{b\in S\\a\le b,\ ab^2\le x}}b\left[S(\lfloor x/(ab)\rfloor)-S(b-1)\right].
\]

A maior parcela consultada em \(D_{3,S}\) é no máximo \(\lfloor x/(z+1)^2\rfloor\). O restante da avaliação é independente dos rótulos de \(S\). Para \(Q=\prod_{\ell\le z,\ell\text{ primo}}\ell\), escreva

\[
\begin{aligned}
\Phi_z(x)&=\sum_{d\mid Q}\mu(d)d\,T(\lfloor x/d\rfloor),\\
L_z(x)&=\sum_{\substack{a\le\sqrt{x}\\(a,Q)=1}}a^2
   \sum_{\substack{m\le x/a^2\\(m,Q)=1}}m\mu(m),\\
R^-_z(x)&=\frac{\Phi_z(x)-L_z(x)}2.
\end{aligned}
\]

As duas primeiras fórmulas seguem da inclusão-exclusão dos divisores de \(Q\) e da identidade \(\lambda(n)=\sum_{a^2\mid n}\mu(n/a^2)\). O termo \(n=1\) elimina-se na diferença. Há outra forma exata com \(\mu(n)=-1\) no papel de \(\lambda(n)=-1\). Nesse caso, o peso dos sobreviventes é

\[
R^{\mu,-}_z(x)=\frac12\left(
  \sum_{\substack{a\le\sqrt{x}\\(a,Q)=1}}\mu(a)a^2\Phi_z(\lfloor x/a^2\rfloor)
  -\sum_{\substack{m\le x\\(m,Q)=1}}m\mu(m)\right).
\]

A identidade \(\mu(n)^2=\sum_{a^2\mid n}\mu(a)\) mostra que o primeiro somatório pesa os inteiros livres de quadrados. Subtrair o segundo e dividir por dois seleciona exatamente os termos com \(\mu(n)=-1\). Na correção \(D_{3,S}\), as ordenações agora são estritas, com \(a<b<d\). Assim a fórmula recupera \(P(x)\) com pesos diferentes e os mesmos pequenos cortes para os prefixos.

Nos cortes \(x=b,p\), tome \(z_x=\lfloor x^{1/3}/2\rfloor\). Em altura suficiente \((z_x+1)^5>x\). As trocas do estágio corrente ficam acima de \(\lfloor x/(z_x+1)^2\rfloor=O(x^{1/3})\), inclusive para \(x=p\), pois \(b\sim p/\sqrt{\log p}\). Os estágios anteriores podem ficar inteiramente abaixo de ambos os \(z_x\), com as somas já restauradas ali. Assim \(S(z_x)=P(z_x)\) e \(D_{3,S}(x,z_x)=D_{3,\mathbb P}(x,z_x)\) para \(S\) auxiliar. Em contraste, o resíduo ponderado em cada igualdade é

\[
S(z_b)+R^-_{z_b}(b)-D_{3,S}(b,z_b)-S(b)=-E_C,
\qquad
S(z_p)+R^-_{z_p}(p)-D_{3,S}(p,z_p)-S(p)=E_P.
\]

O resíduo conjunto é estritamente positivo, \(E_P-E_C\). Essa identidade usa os fatores dos próprios inteiros, além dos sinais nos rótulos escolhidos. O controle por quocientes corrige exatamente os compostos com três fatores. A identidade permite testar a conjectura nos dois cortes por outra via, mas ainda exige a avaliação do somatório aritmético \(R^-_z\) em altura variável.

## Controle inteiro no encontro auxiliar do checkpoint 290

Para \((t,b,p)=(22\,226,23\,487,72\,701)\) e \(M=30\), o verificador constrói o baixo e o alto com 31 trocas, somando 62 rótulos alterados. Cada inserção é produto de três primos distintos e tem menor fator superior a \(3n^{1/3}/5\), verificado com a desigualdade inteira \(125(P^-(n))^3>27n\). Os resíduos por troca são iguais módulo 30 e os totais das bandas são \(+47\,310,-47\,310,-71\,010,+71\,010\). O encontro auxiliar ocorre em \(247\,008\,651\), e a interseção das três sequências auxiliares até \(1\,709\,600\,813\) é \(\{28,247\,008\,651\}\).

| Corte \(x\) | \(z\) | \(P(z)\) | \(R^-_z(x)\) | \(D_{3,S}(x,z)\) | \(R^{\mu,-}_z(x)\) | Correção com fatores distintos | \(P(x)\) recuperado | Resíduo do conjunto auxiliar |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 23.487 | 14 | 41 | 30.116.353 | 1.341.027 | 29.476.992 | 701.666 | 28.775.367 | −47.310 |
| 72.701 | 20 | 77 | 256.198.074 | 9.118.490 | 252.677.709 | 5.598.125 | 247.079.661 | +71.010 |

Os cálculos de cada peso usam inclusão-exclusão e um crivo de Möbius, e os dois resultados recuperam as mesmas somas genuínas. Uma enumeração independente por divisão de cada inteiro confirmou as seis colunas aritméticas, incluindo as duas correções. A soma dos resíduos é \(23\,700\). Para reproduzir no diretório da nota, execute `node conferir_crivo_cubico.js`. [Verificador](conferir_crivo_cubico.js)
