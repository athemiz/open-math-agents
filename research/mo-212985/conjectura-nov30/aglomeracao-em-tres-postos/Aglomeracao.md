# Limite para coincidências próximas na mesma direção de postos

Escreva \(P(p)=\sum_{q\le p,\ q\text{ primo}}q\), \(T(t)=t(t+1)/2\) e \(C(B)=T(B)-P(B)\). Uma coincidência tripla tem \(P(p)=T(t)=C(B)\), com \(p\) primo e \(B\) o último não primo da soma. Considere \(r\ge3\) coincidências cujos pontos \((\pi(p),t,B-\pi(B))\) sejam colineares. Tome a primeira como origem, com cortes \(p_0,t_0,B_0\) e \(p_0>2\). Escreva os deslocamentos como \(c_i(k,m,n)\), em que \((k,m,n)\) é a direção inteira primitiva e \(0=c_0<c_1<\cdots<c_{r-1}\). Os multiplicadores são inteiros por Bézout. Ponha

\[
\delta_i=c_i-c_{i-1},\qquad
\Lambda=\sum_{i=1}^{r-2}(\delta_i+\delta_{i+1}),\qquad
Q=\pi(B_{r-1})-\pi(B_0),\quad A=p_{r-1}-p_0.
\]

Então \(m>n\) e valem as duas cotas exatas

\[
\boxed{\quad Q\ \ge\ \frac{m^2-n^2}{2n}\Lambda\ >\ (m-n)\Lambda,
 \qquad A\ \ge\ \frac{m^2}{2k}\Lambda+k(\delta_1+\delta_{r-1}).\quad} \tag{1}
\]

Sempre \(\Lambda\ge2(r-2)\). Se \(m\) for ímpar, ou se \(m\) for par e \(m/2-k\) for ímpar, a paridade da soma prima dá \(\Lambda\ge4(r-2)\). Em particular, com \(\nu=4\) nesses dois casos e \(\nu=2\) nos demais,

\[
 r\le 2+\left\lfloor\frac{Q-1}{\nu(m-n)}\right\rfloor .          \tag{2}
\]

Assim, por exemplo, um bloco que cruza no máximo quatro primos inferiores contém no máximo duas coincidências colineares quando \(\nu=4\). As cotas usam somente coincidências exatas nos extremos dos blocos considerados.

## Prova pelas médias dos três incrementos

Em cada intervalo entre coincidências consecutivas da lista, o avanço triangular é \(m\delta_i\) e o avanço do posto não primo é \(n\delta_i\). Como \(t_0<B_0\) e o \(j\)-ésimo não primo após \(B_0\) vale pelo menos \(B_0+j\), a igualdade dos incrementos entre a primeira e a segunda coincidências exige \(m>n\).

O incremento comum no bloco \(i\) é
\[
S_i=T(t_0+mc_i)-T(t_0+mc_{i-1})
    =m\delta_i\left(t_0+\tfrac12+\tfrac m2(c_{i-1}+c_i)\right). \tag{3}
\]
Dividir \(S_i\) por \(k\delta_i\) ou por \(n\delta_i\) dá as médias dos novos primos superiores ou dos novos não primos, respectivamente. A diferença entre as médias do último e do primeiro bloco usa \(c_{r-2}+c_{r-1}-c_1=\Lambda\).

Cada não primo \(b\) vale seu posto \(b-\pi(b)\) mais \(\pi(b)\). Os postos no bloco são consecutivos. As médias dos postos do último e do primeiro blocos diferem por \(n\Lambda/2\). Subtraindo essa diferença da diferença \(m^2\Lambda/(2n)\) entre as médias dos termos, obtemos
\[
  \overline{\pi(b)}_{r-1}-\overline{\pi(b)}_1=\frac{m^2-n^2}{2n}\Lambda.
\]
Cada valor de \(\pi(b)\) fica entre \(\pi(B_0)\) e \(\pi(B_{r-1})\). Isso dá a primeira cota de (1), pois \((m^2-n^2)/(2n)=(m-n)+(m-n)^2/(2n)\). No lado superior, a diferença das médias é \(m^2\Lambda/(2k)\). Como os primos acrescentados são ímpares distintos, o primeiro bloco tem média pelo menos \(p_0+k\delta_1+1\) e o último tem média no máximo \(p_{r-1}-k\delta_{r-1}+1\). Segue a outra cota de (1).

Para a restrição de paridade, a soma superior acumulada até o multiplicador \(c\) soma \(ck\) primos ímpares. Pela fatoração do incremento triangular,
\[
 cm(2t_0+1+cm)\equiv 2ck\pmod4.                                      \tag{4}
\]
Se \(m\) é ímpar, \(c=2\bmod4\) é impossível. Entre os ímpares, dividir por \(c\) e usar \(m^{-1}\equiv m\pmod4\) dá a única classe \(c\equiv m(2k-2t_0-1)\pmod4\). Resta também \(c=0\bmod4\). Logo três multiplicadores admissíveis têm amplitude pelo menos quatro. Se \(m\) é par, (4) equivale a \(c(m/2-k)\equiv0\pmod2\), e no caso restrito três multiplicadores pares também têm amplitude pelo menos quatro. Some essas amplitudes para os \(r-2\) grupos vizinhos de três multiplicadores para obter a cota de \(\Lambda\), e use que \(Q\) é inteiro para deduzir (2).

## Ganho logarítmico nas duas extremidades superiores

Ponha \(N_1=k\delta_1\) e \(N_h=k\delta_{r-1}\). Para \(j\ge3\) defina
\[
 f(j)=\max\!\left\{2j,\,\frac j2(\log j+\log\log j-\log2)\right\},
\qquad f(1)=2,\quad f(2)=4.
\]
A distância do \(j\)-ésimo primo estritamente à direita de \(p_0\), ou estritamente à esquerda de \(p_{r-1}\) dentro do último bloco, é pelo menos \(f(j)\). De fato, a distância \(d_j\) é pelo menos \(2j\). À direita, o intervalo \((p_0,p_0+d_j]\) contém \(j\) primos. À esquerda, use \((p_{r-1}-d_j-1,p_{r-1}-1]\), também de comprimento \(d_j\). Brun–Titchmarsh dá \(d_j\ge(j/2)\log d_j\). Substitua \(d_j\ge j\) no logaritmo para obter \(d_j\ge(j/2)\log j\), e substitua essa cota mais uma vez. [Montgomery e Vaughan, equação (1.12)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)

Assim a cota para o vão superior em (1) se refina para
\[
 A\ \ge\ \frac{m^2}{2k}\Lambda+
 \frac1{N_1}\sum_{j=1}^{N_1} f(j)+\frac1{N_h}\sum_{j=1}^{N_h-1}f(j). \tag{5}
\]
A última soma é vazia se \(N_h=1\), pois o bloco inclui \(p_{r-1}\), de distância zero. Cada média em (5) é ao menos \(N(\log N+\log\log N)/4-O(N)\) quando seu tamanho \(N\) cresce, com constante absoluta. Para o termo \(\log j\), basta somar por comparação com a integral de \(x\log x\). Para \(\log\log j\), os índices \(j\ge\sqrt N\) têm \(\log\log j\ge\log\log N-\log2\), e os menores têm peso total \(O(N)\) antes da divisão por \(N\). A fórmula finita cobre também os tamanhos pequenos e recupera o termo \(N_1+N_h\) usando \(f(j)\ge2j\). A mesma estimativa de médias já aparece para dois blocos que cobrem todo o intervalo, no caso de contagem fixa de primos. Aqui ela se aplica aos dois blocos extremos de uma lista de qualquer tamanho. [Caso dos dois blocos](../../SlidingPrimeIntervalAtFixedCount.md)

## Multiplicadores numa mesma classe inferior

Considere apenas encontros com o mesmo valor de \(\pi(B_c)\bmod4\) e tome o primeiro deles como origem. Escreva \(Q_c=\pi(B_c)-\pi(B_0)\), \(\epsilon_B=B_0\bmod2\) e \(s=n-2k\bmod4\). Entre os \(cn\) novos não primos, a quantidade de termos pares é \(\lfloor(\epsilon_B+cn+Q_c)/2\rfloor\). Subtrair esse número de \(cn\) dá a paridade da soma inferior, que deve valer \(ck\bmod2\). Portanto
\[
 Q_c\equiv cs-\epsilon_B\quad\text{ou}\quad cs-\epsilon_B+1\pmod4. \tag{6}
\]
A classe escolhida dá \(Q_c\equiv0\). Para \(s=2\), os multiplicadores são pares. Para \(s\) ímpar, pertencem a \(\{0,(2\epsilon_B-1)s^{-1}\}\bmod4\). Ambos os casos permitem tomar \(\nu=4\) em (2) mesmo quando (4) admite todos os multiplicadores. Intersecte essas classes com as de (4). Se a interseção for apenas \(0\bmod4\), pode-se tomar \(\nu=8\). Isso acontece, por exemplo, quando \(m\) é ímpar e \(s=2\). Se \(s=0\), (6) não restringe os multiplicadores nessa classe. A conclusão se aplica a cada sublista com a classe inferior fixa. [Congruência inferior nos postos](../../exact242_rank_lines.md)

## Região em que a cota vale para todos os encontros do bloco

Para todo \(0<\epsilon<\sqrt8\) e \(p_0\) suficientemente grande, a colinearidade está demonstrada para os encontros nos próximos \((\sqrt8-\epsilon)p_0^{19/80}(\log p_0)^{1/4}\) postos primos a partir da primeira coincidência. O mesmo argumento de colinearidade também dá janelas mais largas sob uma cota para o vão físico dos primos. [Região incondicional e condição nas janelas maiores](../../exact242_rank_lines.md)

Em qualquer bloco nessa região, tome a primeira e a última coincidências, e denote por \(K\) a diferença de seus postos primos. Há no máximo \(1+\lfloor K/k\rfloor\) posições na reta. Para três ou mais coincidências, o vão superior de (1) dá ainda \(r\le2+\lfloor 2k(A-2k)/(\nu m^2)\rfloor\). Pode-se usar o menor desses limites e (2). Como \(m-n\ge1\), sem fixar a direção vale sempre
\[
 r\le 2+\max\left(0,\left\lfloor\frac{Q-1}{2}\right\rfloor\right).
\]
A cota com \(Q\) é mais informativa nos blocos que atravessam poucos primos inferiores. As cotas deixam possível um encontro isolado ou um par sem outro encontro nas proximidades.

## Controle aritmético

Para \((k,m,n)=(2,9,8)\) e \(t_0=17\), a condição (4) permite \(c\equiv0,1\pmod4\). Os multiplicadores \(0,1,4,5,8\) dão \(\Lambda=12=4(r-2)\), atingindo o limite combinatório de paridade. Os incrementos triangulares acumulados são \(0,198,1278,1800,3852\), verificados em inteiros. Os postos inferiores do primeiro e do último blocos crescem 8 e 24. Assim as médias dos não primos teriam diferença \(2052/24-198/8=243/4\), enquanto as médias dos postos difeririam por 48. A diferença exigida entre as médias de \(\pi(b)\) seria \(51/4\), o que requer ao menos 13 primos inferiores atravessados. Esse controle ilustra a condição necessária para as posições na reta.
