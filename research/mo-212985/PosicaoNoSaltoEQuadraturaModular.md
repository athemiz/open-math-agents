# Resíduos verdadeiros e posição no salto triangular

Escreva \(A=A(P(p))=\min\{a:T(a)\ge P(p)\}\), \(B=B(P(p))=\min\{b:C(b)\ge P(p)\}\), \(Y=P(p)\), \(U=P(B)\) e \(e_T=T(A)-Y,\ e_C=C(B)-Y\). O termo \(p\) é de fato primo e \(Y\) é o prefixo exato, incluindo \(p\).

## Uma família infinita de falsos positivos para os dois testes finitos

Fixe um módulo ímpar \(M\), um inteiro \(N\ge1\), uma classe \(s\bmod N\), e um intervalo aberto não vazio \(I\subset(0,1)\). Existe uma sequência \(H_n\to\infty\) e, para cada \(n\) suficientemente grande, pelo menos \(c_{M,N,I}H_n/\log H_n\) primos \(p\le H_n\) tais que
\[
 A\equiv s\pmod N,\qquad e_T/A\in I,\qquad
 8Y+1,\ 8(Y+U)+1\ \text{são quadrados módulo }M.
\]
Além disso pode-se exigir simultaneamente \(\kappa<e_C/B<1-\kappa\), para algum \(\kappa>0\) que depende só de \(I\). Em particular nenhum desses \(p\) dá uma coincidência, embora ambos os testes quadráticos finitos sejam aprovados. O intervalo \(I\) pode ser escolhido tão próximo de zero quanto se deseje, desde que seja fixo. Para os fatores de potência de \(2\) vale a quadratura automática dos discriminantes congruentes a \(1\) módulo \(8\).

Escolha um irracional fixo \(\theta\in(0,1)\). Tome
\[
 \sqrt{\log H_n}=Nn+N\theta/M.
\]
Aplica-se Maynard a uma quantidade fixa, mas suficientemente grande, \(m+1\) de primos consecutivos \(p_0,\ldots,p_m\equiv1\bmod M\), começando abaixo de \(H_n/2\) e com largura \(O(\log H_n)\). Há \(\gg H_n/\log H_n\) inícios. Descarte os menores que \(cH_n\), para uma constante positiva \(c\) suficientemente pequena em função dos parâmetros fixos. Descarte os que mudam \(U\) dentro do bloco. Os índices \(B(P(p_j))\) de primos distintos na faixa estão separados por \(\gg_c\sqrt{\log H_n}\) e um bloco de \(m+1\) desliza \(O_{m,c}(\sqrt{\log H_n})\) no índice inferior. Cada primo inferior elimina \(O_{m,c}(1)\) inícios. Os \(O(H_n/(\log H_n)^{3/2})\) primos inferiores eliminam \(o(H_n/\log H_n)\) inícios. [Maynard, Teorema 3.3](https://arxiv.org/pdf/1405.2593)

Com \(U\) fixo no bloco, imponha \(8Y+1\equiv((8U-1)/2)^2\bmod M\). O outro discriminante fica automaticamente congruente a \(((8U+1)/2)^2\). Ao mudar de primo no bloco, \(Y\) avança exatamente \(1\bmod M\), logo a condição equivale a escolher uma classe \(j\bmod M\) de posições no bloco.

Escreva \(a_j=T^{-1}(P(p_j))\). A identidade
\[
 a_{j+1}-a_j=\frac{2p_{j+1}}{a_{j+1}+a_j+1}
   =\sqrt{\log H_n}+O_{c}((\log H_n)^{-1/2})
\]
vale uniformemente. Para a última igualdade use \(P(p)=p^2/(2\log p)(1+O(1/\log p))\), \(p_j\asymp_c H_n\) e a largura \(O(\log H_n)\) da sequência. Restritas à classe \(j\bmod M\) escolhida, as fases \(a_j/N\bmod1\) avançam por \(\theta+o(1)\). Para qualquer resolução fixa, um número fixo de termos da rotação por \(\theta\) dá uma rede com essa resolução, a partir de qualquer fase inicial. Escolha \(m\) grande o bastante para haver tantos termos em todas as classes \(j\bmod M\). O erro acumulado é \(o(1)\), pois o número de passos é fixo. [Axler, Teoremas 1.1 e 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf)

Seja \(I'\) um intervalo fechado contido no interior de \(I\), de comprimento \(\ell>0\), e procure \(a_j\bmod N\in s-I'\). Isso força \(A\equiv s\bmod N\) e \(A-a_j\in I'\). Como \(e_T/A=A-a_j+O(1/A)\), a margem de \(I'\) dá \(e_T/A\in I\).

Pode-se reservar uma margem para o segundo excesso. Ponha \(b_j=T^{-1}(P(p_j)+U)\). Pela definição do corte canônico, \(B=\lceil b_j\rceil\). As diferenças \(\delta_j=b_j-a_j\) são constantes até \(o(1)\) no bloco. Com \(U\) fixo, a derivada de \(b\) em relação a \(a\) é \((2a+1)/(2b+1)=1+O(1/\log H_n)\) e o deslocamento total de \(a\) em um bloco é \(O_m(\sqrt{\log H_n})\). Para qualquer \(\delta_0\), retire da faixa \(s-I'\) os valores \(a\) com distância de \(a+\delta_0\) a um inteiro menor que \(4\kappa\), onde \(\kappa=\ell/16\). O comprimento retirado é no máximo \(\ell/2\), e resta um subintervalo de comprimento pelo menos \(\ell/4\). Escolha a resolução da rede menor que \(\ell/(16N)\), com margem adicional para o erro \(o(1)\). Então \(e_C/B=\lceil b_j\rceil-b_j+o(1)\) pertence a \((\kappa,1-\kappa)\).

Um primo produzido desse modo aparece em no máximo \(m+1\) blocos de origem. Assim a contagem inferior anunciada vale ao longo dos \(H_n\). O resultado combina os testes modularmente verdadeiros com uma posição prescrita no salto da soma triangular, duas condições separadas no crivo modular da seção 134 e na distribuição geométrica da seção 153. A prova não condiciona a amostra a um cruzamento exato \(T(t)=C(B)\). Também não fornece duas tolerâncias simultaneamente arbitrariamente pequenas, pois a fase \(\delta_0\bmod1\) pode impedir essa combinação.
