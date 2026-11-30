# Quantos encontros admitem um resto pequeno nas somas primas

Escreva \(Y=T(t)=C(B)\), \(U=P(B)>0\), \(L=\log B\). Os cortes \(B\) são inteiros não primos, e \(P\) é a soma dos primos até o argumento. Quando \(Y=P(p)\), as duas massas no teste a seguir são somas genuínas de primos. 

**Teorema.** Fixe \(0\le\beta<2\), \(C>0\) e \(\varepsilon>0\). Para \(H\) grande, conte os cortes distintos \(H\le L\le2H\) para os quais existe um inteiro \(k\) com
\[
                         R=4Y-kU,\qquad |R|\le C H^\beta.
\]
A contagem é \(O_{\beta,C,\varepsilon}(H^{\beta/2+\varepsilon})\). Se excluirmos os cortes em que
\[
                   2R+1=\gcd(B-t,B+t+1)^2 ,
\]
a contagem melhora para \(O_{\beta,C,\varepsilon}(H^{\max(\beta-1,0)+\varepsilon})\). Em particular, o segundo limite vale para todos os restos negativos. Para \(\beta<1\), todo corte suficientemente alto sujeito à cota do teorema tem a igualdade com o quadrado do máximo divisor comum.

O fator 4 permite tratar razões entre as massas próximas de qualquer múltiplo de \(1/4\). No teste centrado em 28, ponha \(M=Y-28,\ A=U-17\). Para \(M-mA=s,\ |s|\le m\), temos \(4Y-4mU=112-68m+4s<0\) em toda altura suficientemente grande, e \(m\asymp L\). Portanto em \(B\le X\) há **\(O_\varepsilon((\log X)^\varepsilon)\)** encontros desse tipo, para todo \(\varepsilon>0\). A mesma contagem vale para um resto fixo ao redor de 136 ou 153 nos ramos determinados pela descida. A soma sobre faixas diádicas de \(\log B\) conserva o expoente. [Lista exata dos três ramos](JanelaDesde28.md).

## Sementes inteiras, incluindo as de sinais opostos

Ponha \(n=k+2\), \(h=B-t,\ J=B+t+1\). Então
\[
             Q=h^2+J^2-nhJ=2R+1,\qquad
             Z(B)=T(B)/U=(n+2)/4+R/(4U).
\]
Pelo teorema dos números primos e soma parcial, \(Z(B)\sim L,\ U\sim B^2/(2L)\). Portanto \(n\asymp H\). A equação e o máximo divisor comum são preservados por \((a,b)\mapsto(b,nb-a)\) e por permutação. Para \(Q<0\), a descida em inteiros positivos termina em \(a\le b\le na/2\), como na prova da janela desde 28. Assim \((n/2-1)ab\le |Q|\). Para \(Q>0\) e um par positivo \(a\le b\), a outra raiz \(a'=na-b=(a^2-Q)/b\) é estritamente menor que \(a\). Enquanto positiva, diminui a menor coordenada. Quando \(a'\le0\), tomamos a semente \((a',a)\). Com coordenadas de sinais opostos, \(Q\ge n|a'a|\); com uma coordenada zero, a outra tem módulo \(\sqrt Q\). A descida é finita em ambos os casos. A única alternativa com algum zero exige \(Q=\gcd(h,J)^2\); reciprocamente, quando há essa igualdade, dividindo as coordenadas pelo máximo divisor comum obtemos a equação com termo constante 1, cujo ramo terminal de sinais estritamente opostos é impossível.

As sementes com duas coordenadas não nulas verificam \(|ab|\ll H^{\beta-1}\), portanto há \(O_\varepsilon(H^{\max(\beta-1,0)+\varepsilon})\) opções inteiras de sinais e valores, somando os divisores de cada produto. Para \(\beta<1\) não há nenhuma em altura suficientemente grande. As sementes com zero dão \(O(H^{\beta/2})\) opções. Para concluir basta provar que **cada semente**, uniformemente nas opções da faixa, produz \(O_\varepsilon(H^\varepsilon)\) cortes. A uniformidade é importante, pois os valores das coordenadas permitidas crescem com \(H\).

## O índice da recorrência perto de uma função suave

Para uma semente fixa \((a,b)\), a sequência \(X_0=a,X_1=b,X_{i+1}=nX_i-X_{i-1}\) cobre a órbita inteira, permitindo \(i\in\mathbb Z\) e permutação das coordenadas consecutivas. Com \(\alpha=(n+\sqrt{n^2-4})/2\) temos exatamente
\[
 B+\tfrac12=b_+(n)\alpha^i+b_-(n)\alpha^{-i},\quad
 b_+=\frac{b\alpha-a}{2(\alpha-1)},\qquad
 b_-=\frac{a\alpha-b}{2(\alpha-1)} .
\]
Se \(i<0\), troque os coeficientes e use \(j=|i|\). Os coeficientes crescem no máximo polinomialmente em \(H\). Como \(B\ge e^H\), o coeficiente \(b_*\) do termo crescente é positivo no corte e
\[
      j=\frac{L-\log |b_*(n)|}{\log\alpha}+O(e^{-H/2}).
\]
Com efeito, o termo que contém \(\alpha^{-j}\) é no máximo polinomial antes mesmo de usar uma cota para \(j\), e dividir a identidade por \(B\) dá o erro exponencial para os logaritmos.

Para cada inteiro fixo \(m\) existe um polinômio de Laurent \(W_m(n)=n/4+1+O(1/n)\), com coeficientes independentes da semente, tal que \(L=W_m(n)+O_m(H^{-m})\) uniformemente. De fato a soma parcial no teorema dos números primos dá, para todo \(r\) fixo,
\[
 P(B)=\frac{B^2}{2L}\left(\sum_{s=0}^{r}\frac{s!}{(2L)^s}+O_r(L^{-r-1})\right).
\]
Isso também segue de \(P(B)=\operatorname{li}(B^2)+O_r(B^2/L^{r+2})\) por integrações por partes. Logo \(Z(B)=L-1/2+O(1/L)\) com expansão a toda ordem. Como \(R/U\) é exponencialmente pequeno, basta inverter a série termo a termo: a aproximação inicial \(n/4+1\) elimina o termo constante; acrescentar um termo de ordem \(n^{-s}\) elimina o erro dessa ordem, pois o coeficiente líder do termo linear em \(L\) é um. A estimativa de erro pode ser aplicada às séries finitas pela derivada \(1+O(L^{-2})\) da expressão truncada. [Estimativas para a soma prima e termo de erro no teorema dos números primos, Axler](https://www.numdam.org/item/10.5802/jtnb.1081.pdf).

Em cada uma das duas orientações, trabalhamos com a curva suave
\[
                  F(n)=\frac{W_m(n)-\log|b_*(n)|}{\log\alpha(n)} .
\]
O índice inteiro \(j\) está a distância \(O_m(H^{-m})\) de \(F(n)\). Para \(H\) grande há no máximo um tal \(j\) em cada \(n\), por semente e orientação. Cada \(j\) determina \(B\) pela recorrência.

## Determinante dos monômios

Segue uma prova do limite por semente usando o método do determinante. O controle inferior evita o caso de muitos pontos quase pertencentes a uma curva algébrica de grau baixo. [Método de postulação geométrica, Pila](https://people.maths.ox.ac.uk/pila/Conics.pdf).

Fixe o grau \(d\ge1\), ponha \(D=(d+1)(d+2)/2\) e ordene os monômios \(n^{l-j}F(n)^j\) por \(0\le l\le d\), depois por \(0\le j\le l\). Use \(v=\log n\) nas derivadas; \(n\) está em um intervalo \([cH,c'H]\) com \(0<c<c'\) absolutos. Para cada ordem fixa de derivação, nessa faixa
\[
             F(e^v)=\frac{e^v}{4v}+E(v),
        \qquad |E^{(r)}(v)|\ll_{m,r,\beta,C} (1+v)^{O_r(1)} .
\]
De fato \(\log\alpha(e^v)=v+O(e^{-2v})\) com o mesmo erro sob derivadas de ordem fixa. Quando ambas as coordenadas são não nulas, a maior é \(O(H^{\beta-1})=o(H)\) em módulo. Na expressão \(b\alpha-a\), o termo \(b\alpha\) domina uniformemente e \(|a/(b\alpha)|=O(H^{\beta-2})\). A fatoração \(b\alpha(1-a/(b\alpha))\) controla o logaritmo e todas as derivadas. A mesma conta vale com \(a,b\) permutados. Com uma coordenada zero, o coeficiente é um múltiplo de \(\alpha/(\alpha-1)\) ou de \(1/(\alpha-1)\), e o multiplicador constante tem logaritmo \(O(\log H)\). Em ambos os casos \(\log|b_*|\) e suas derivadas satisfazem os limites requeridos. Não há necessidade de diferenciar a soma prima em argumento inteiro.

Portanto, após extrair de cada coluna o fator \(4^{-j}e^{lv}v^{-j}\), suas derivadas diferem das derivadas normalizadas do modelo \(e^{lv}v^{-j}\) por \(O_{m,d}(e^{-v}(1+v)^{O_d(1)})\), uniformemente nas sementes. Escreva \(W_s\) para o Wronskiano dos primeiros \(s\) monômios, \(W_0=1\). Para um prefixo da lista, denote por \(m_l\) sua multiplicidade no grau \(l\). Então
\[
 W_s(v)=(c_s+O_{m,d}(1/v))\,
          \exp\!\left(v\sum l\right)\,
          v^{-\sum j-\sum_l\binom{m_l}{2}},\qquad c_s\ne0. 
\]
Para ver o coeficiente, a derivada de ordem \(r\) do modelo, após normalização, tem entradas \(\sum_{a=0}^r\binom ra l^{r-a}(-j)_{\underline a}v^{-a}\). Duas colunas do mesmo \(l\) que escolham o mesmo \(a\) contribuem zero. A menor potência total de \(v^{-1}\) exige \(a=0,\ldots,m_l-1\) em cada bloco. O determinante dos fatoriais decrescentes nos distintos \(-j\) é o Vandermonde desse bloco. O outro determinante tem entradas \(\binom ra l^{r-a}\), um Vandermonde confluente nos graus distintos \(l\). É invertível porque um polinômio de grau menor que \(s\) que se anula com essas multiplicidades é zero. Os erros exponencialmente pequenos não afetam esse coeficiente.

Em particular, os sinais de todos os \(W_s\) são constantes no intervalo inteiro, para \(H\) suficientemente grande, uniformemente. Pode-se trocar o sinal de colunas sucessivas para tornar todos positivos. Os pivôs
\[
                   w_1=W_1,\qquad
                   w_s=W_s W_{s-2}/W_{s-1}^2\quad(s\ge2)
\]
são então positivos e \(\ge H^{-1}\) para \(H\) grande. De fato a potência de \(e^v\) na razão é a diferença entre os graus consecutivos, não negativa; potências fixas de \(v\) custam menos que \(H\).

Para \(D\) inteiros distintos \(n_i\) ordenados, os \(v_i=\log n_i\) têm separação \(\gg1/H\). O determinante de avaliação dos monômios tem, em módulo, limite inferior \(H^{-D^2-1}\) em toda a faixa. Eis os detalhes. Divida cada linha pela primeira função \(f_1(v_i)\), tome diferenças de linhas consecutivas de baixo para cima e expanda sobre a primeira coluna. O determinante restante é a integral, nos intervalos \([v_i,v_{i+1}]\), de um determinante das funções \((f_j/f_1)'\). Repita a transformação. As primeiras funções em cada nova etapa são os pivôs \(w_s\), pela identidade
\[
 W((f_2/f_1)',\ldots,(f_r/f_1)')=W(f_1,\ldots,f_r)/f_1^r ,
\]
obtida pela regra de Leibniz e expansão da coluna constante. Todos os integrandos têm o mesmo sinal pelo mesmo processo até dimensão um. Restrinja cada integral ao terço central de seu intervalo. Os novos pontos continuam separados por pelo menos um terço da separação anterior. Há \(D(D-1)/2\) integrações sobre intervalos de comprimento \(\gg_d1/H\) e \(D(D+1)/2\) fatores de pivô \(\ge H^{-1}\). Isso dá a cota anunciada, absorvendo as constantes em mais uma potência de \(H\). O expoente dessa cota é independente de \(m\).

Agora restrinja os inteiros \(n_i\) a um intervalo de comprimento \(H^{1-\eta}\), com \(0<\eta<1\) fixo. Os \(v_i\) ficam em um intervalo de comprimento \(O(H^{-\eta})\). As diferenças divididas nas linhas, ou o teorema do valor médio para interpolação, dão a cota superior
\[
           O_{m,d}\!\left(H^{\sum l-\eta D(D-1)/2}\right).
\]
Com efeito, extrai-se o produto de todas as diferenças \(v_j-v_i\); cada entrada da coluna restante de grau \(l\) é limitada por uma derivada de ordem no máximo \(D-1\), de tamanho \(O_{m,d}(H^l)\). Aqui \(\sum l= d(d+1)(d+2)/3\). Escolha \(d\) tão grande que \(\eta D(D-1)/2>\sum l+1\).

Se esses \(D\) pontos viessem de cortes genuínos, substituir \(F(n_i)\) pelos respectivos índices inteiros da recorrência produziria um determinante inteiro. O erro absoluto da substituição é \(O_{m,d}(H^{dD-m})\), por multilinearidade e pelo limite \(|F|+|j|\ll H\). Escolha \(m>dD+D^2+3\). A cota inferior mantém o inteiro diferente de zero; a superior dá módulo menor que um. A contradição mostra que cada intervalo tem menos de \(D\) pontos. Há \(O(H^\eta)\) intervalos, em cada uma das duas orientações e para cada semente. Escolhendo \(\eta\) menor que o \(\varepsilon\) disponível e combinando com a contagem das sementes, obtemos o teorema.

Essa demonstração controla os cortes com \(4P(p)\) muito próximo de um múltiplo de \(P(B)\). A conjectura também exige excluir o caso em que o menor resto é grande. As estimativas não provam que tal resto pequeno seja obrigatório em um novo encontro triplo.
