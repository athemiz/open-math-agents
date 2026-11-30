# A busca finita na classe de 28

A descida elíptica posterior demonstrou que a única direção primitiva em toda altura é \((15,19)\). A exclusão de seus outros múltiplos está no fim desta nota. [Demonstração da unicidade na classe de 28](../descida-da-classe-28/ChabautyDaClasseDe28.md)

Em \(28=P(11)=T(7)=C(9)\), a parte livre de quadrados dos [três fatores da diagonal](CincoTermos.md) é \(d=145\,337=23\cdot71\cdot89\). **Em toda altura, uma segunda solução com esse mesmo \(d\) teria de satisfazer**
\[
       \frac{2B+1}{\gcd(2B+1,2t+1)}>1\,000\,000\,000.
\]
O limite é para o maior dos dois centros depois de reduzir a fração. Ele também se aplica a um eventual encontro inferior \(C(B)=T(t)\) na mesma classe quando \(8T(t)+1>8P(B)\).

Escreva \(a=(2t+1)/g,\ b=(2B+1)/g\) com \(g=\gcd(2t+1,2B+1)\). As formas e seus fatores livres de quadrados são
\[
 A=2a^2-b^2=d_A h^2,\quad C=2b^2-a^2=d_C k^2,\quad H=9b^2-8a^2=d_H s^2 .
\]
A coprimalidade demonstrada na nota anterior deixa \(3^3\) maneiras de distribuir \(23,71,89\) e a opção de incluir 7 nas duas últimas classes. Cada parte livre de quadrados tem de valer 1 módulo 8. Para cada \(q=23,71,89\), a classe que o recebe determina as duas outras linhas do teste

| O primo divide | Classes exigidas por redução módulo \(q\) |
|---|---|
| \(d_A\) | \((d_C/q)=(3/q),\quad(d_H/q)=(10/q)\) |
| \(d_C\) | \((d_A/q)=(3/q),\quad(d_H/q)=(-7/q)\) |
| \(d_H\) | \((d_A/q)=(10/q),\quad(d_C/q)=(7/q)\) |

A última linha usa \(9b^2=8a^2\bmod q\) e o fato de 9 ser quadrado. Das 54 opções, só \((d_A,d_C,d_H)=(89,497,161)\) passa. Essa partição é obrigatória em qualquer altura. Módulo 3 e módulo 5, testar \(b/a\) quando \(a\) é unidade não dá solução para as três equações, de modo que \(15\mid a\).

## Enumeração exata das direções

Em \(7,23,71,89\), a razão \(b/a\) deve satisfazer, respectivamente, \(2r^2=1,\ 9r^2=8,\ 2r^2=1,\ r^2=2\). O denominador é unidade nesses primos pela coprimalidade de \(a,b\). Nos primos \(53,61,41,37,31\), o programa enumera todas as classes \(r\) nas quais os três valores \(d_i L_i(1,r)\) são quadrados, incluindo zero. Também verifica que a direção de denominador zero falha em cada um deles. A combinação por restos chineses dá 69.120 resíduos \(c\) módulo \(M=154\,677\,523\,693\,469\).

Para cada \(c\), os pares \((a,b)\) com \(15\mid a,\ b\equiv ca\bmod M\) formam uma rede de base \((15,15c\bmod M),(0,M)\). O verificador reduz a base por operações inteiras reversíveis, obtendo \(u,v\) com \(\det(u,v)=15M\). Em \(w=i u+j v\) vale \(j=\det(u,w)/(15M)\). Os três vértices de \(0\le a\le b\le10^9\) dão as cotas exatas para esse coeficiente. Para cada \(j\ne0\) no intervalo, as três desigualdades \(1\le a,b,b-a\le10^9\) dão um intervalo inteiro para \(i\). Para \(j=0\) basta testar \(\pm u\), pois múltiplos maiores não são primitivos. O teste final exige paridade ímpar, coprimalidade, \(b^2<2a^2\) e os três quadrados inteiros. A enumeração retorna apenas \((15,19)\). O programa também compara a enumeração das redes com força bruta em todos os resíduos de três módulos menores. [Verificador em Python, apenas biblioteca padrão](direcao_de_28.py).

## Excluir outros múltiplos da mesma direção

Na direção \((15,19)\), a identidade necessária é \(P(B)=17g^2\) com \(2B+1=19g\). Para \(B\ge100\) temos
\[
       P(B)\le (B+5)^2/6+4 < 17(2B+1)^2/361 .
\]
Para a primeira desigualdade, complete até o próximo múltiplo de 6. Até \(6m\) a soma dos inteiros nas classes 1 e 5 módulo 6 vale \(6m^2\); retire o 1 e acrescente os primos 2 e 3. A segunda desigualdade equivale a \(47B^2-3202B-17587>0\), que vale em 100 e cresce daí em diante. Os únicos \(g\) ímpares positivos restantes são \(1,3,5,7,9\). Nos cinco cortes \(B=9,28,47,66,85\), as somas dos primos são \(17,100,328,501,874\), respectivamente. Só \(g=1\) satisfaz a igualdade. Logo o único múltiplo dessa direção que realiza o encontro inferior é o de 28.
