# Exceções com fator inferior primitivo 1 ou 2

Use a notação \(h,J,D,E,Q,R,F\) da prova dos três primos. Acima da fronteira verificada, \(R=J/h>116\), os dois fatores superiores estão entre \(2J\) e \(J\sqrt R\), sua razão é menor que \(3/2\), e \(|F-1|\le3\log R/R\) para \(F=16hDE/J^3\). Para o único encontro conhecido \(28\), temos \(h=2\) e \(Q=646\), que tem três divisores primos. [Prova anterior e margens explícitas](../TresPrimosNoProduto.md)

As conclusões abaixo valem para encontros isolados.

- Se \(h=1\) e \(J\) é potência de \(2\), então \(Q\) tem pelo menos dois divisores primos ímpares. A parte finita admite todas as bases ímpares possíveis.
- Se \(h=2\) e \(Q\) é ímpar com exatamente dois divisores primos, ao menos um de \(J,D,E\) tem parte ímpar divisível por ambos os primos. Os dois casos em que cada parte ímpar é potência de um só primo ficam excluídos em toda altura.
- Nas colocações mistas com \(h=2\) e \(R\ge2^{16}\), as desigualdades abaixo excluem fatores muito desequilibrados, em particular cada componente fixo acima de uma altura efetiva.

## \(h=1\), com \(J\) potência de \(2\)

Denote por \(L\) o fator superior ímpar e por \(W\) o fator superior par. Então \(L-W=\varepsilon(J-1)\) para \(\varepsilon=\pm1\). Como \(L>1\) é ímpar e divide \(Q\), \(Q\) tem pelo menos um primo ímpar. Se houver apenas um, escreva \(L=b^\gamma\), \(J=2^\beta\), \(W=2^\delta b^\eta\) com \(b\ge3\) primo e \(\eta\ge0\).

Se \(\eta=0\), o número \(16W^2/J^3\) é uma potência inteira de \(2\). A igualdade \(F=(16W^2/J^3)(L/W)\), com \(3/4<F<5/4\) e \(2/3<L/W<3/2\), força \(16W^2/J^3=1\). Isso vale para quaisquer fatores ímpares de \(L\). Logo
\[
 |F-1|=(J-1)/W=\frac{4(J-1)}{J\sqrt J}>\frac{3\log J}{J}.
\]
A última desigualdade vale em \(J=116\), pois \(\sqrt{116}<11\) e \(\log116<5\), e a diferença \(4\sqrt J-4/\sqrt J-3\log J\) cresce nessa faixa. É uma contradição.

Considere \(\eta\ge1\). A razão dos fatores superiores força \(\gamma>\eta\), pois para \(\gamma\le\eta\) teríamos \(W/L\ge2\). Pela equação de diferença, \(b^\eta\mid J-1\) e \(2^{\min(\beta,\delta)}\mid b^\gamma+\varepsilon\). A cota diádica por LTE dá \(2^{v_2(b^\gamma+\varepsilon)}\le(b+1)\gamma\). Se \(\delta\ge\beta\), obteríamos \(J\le(b+1)\gamma\). Mas \(b^\gamma<J^{3/2}\) e \(\gamma\ge2\) dão
\[
 (b+1)\gamma\le \tfrac43\gamma J^{3/(2\gamma)}\le\tfrac83J^{3/4}.
\]
Para a segunda desigualdade, \(\gamma J^{3/(2\gamma)}\) decresce de \(2\) até o máximo admissível \((3/2)\log J/\log3\), pois \(\log3>1\). Isso forçaria \(J\le(8/3)^4<116\), portanto \(\delta<\beta\).

Para \(J\ge2^{38}\), usamos \(W>J^{3/2}/5\). Como \(b^\eta\le J-1\), segue
\[
\sqrt J/5<2^\delta\le(b+1)\gamma.
\]
Se \(\gamma\ge4\), o mesmo argumento de monotonicidade dá \((b+1)\gamma\le(16/3)J^{3/8}\), logo \(J<(80/3)^8<2^{38}\), impossível. Também \(E/D<1+5/\sqrt J<5/4\). Restam os casos seguintes.

- \(\gamma=2\) implica \(\eta=1\). O sinal \(\varepsilon=1\) daria \(2^\delta\mid b^2+1\), que tem valoração 1 em 2, em contradição com \(2^\delta>\sqrt J/5\). Logo \(\varepsilon=-1\). Agora \(2^\delta\mid b^2-1\), e um dos consecutivos pares \(b-1,b+1\) tem valoração 1. Então \(2^{\delta-1}\mid b-1\) ou \(b+1\). A razão \(4/5<b/2^\delta<5/4\) deixa somente \(b=2^\delta\pm1\). Com o sinal negativo, \(b=2^\delta-1\), e \(J-1=W-L=b\) dá \(J=2^\delta\), contra \(\delta<\beta\).
- \(\gamma=3\) implica \(2^\delta\mid b+\varepsilon\), pois o expoente é ímpar. Se \(\eta=1\), então \(L/W=b^2/2^\delta\ge b^2/(b+1)>3/2\). Se \(\eta=2\), a razão \(4/5<b/2^\delta<5/4\) e a congruência dão \(b=2^\delta-\varepsilon\). Isso atribui a \(L-W=b^2(b-2^\delta)\) sinal oposto ao de \(\varepsilon(J-1)\).

Para \(116<J<2^{38}\), enumeram-se \(\beta=7,\ldots,37\) e os divisores primos de \(2^\beta-1\). São 103 ocorrências de bases. Para cada base existe no máximo uma potência \(L=b^\gamma\) na faixa necessária \(J^3<32L^2<4J^3\), pois \(F\in(3/4,5/4)\), \(L/W\in(2/3,3/2)\), e potências consecutivas de \(b\) multiplicam \(L^2\) por pelo menos 9. O programa recupera \(W=L\pm(J-1)\) e aplica as condições inteiras, sem sobreviventes. Uma segunda enumeração começa pelos \(W=2^\delta b^\eta\) com \(b^\eta\mid J-1\). Ela verifica 466 candidatos \(W\) na faixa geométrica e também termina sem sobreviventes. [Certificado](exceptions.json)

Se \(h=1\) e \(Q\) é ímpar com só um divisor primo ímpar, a impossibilidade independe de \(J\) ser potência de dois. Os dois fatores pares têm valoração exatamente 1 em 2. Como \(J,W/2,L>1\), o único primo ímpar dividiria três fatores, contrariando a primitividade.

## \(h=2\), com as três partes ímpares puras

Suponha \(Q\) ímpar com dois primos distintos \(a,b\). Então \(J\) é ímpar e o fator superior par tem valoração 1 em 2. Se cada parte ímpar for potência de um único primo, as duas bases superiores são distintas. De outro modo a razão do fator par para o ímpar seria \(2b^j\) para \(j\) inteiro, fora de \((2/3,3/2)\). Portanto escolhemos o fator superior \(L=\zeta b^\gamma\) que compartilha a base de \(J=b^\beta\), com \(\zeta=1\) ou \(2\). O outro fator é \(W=(3-\zeta)a^\delta\). Ponha \(n=\gamma-\beta\ge1\), \(j=\beta-2n\), e \(\varepsilon=1\) se \(L=E\), ou \(-1\) se \(L=D\).

Se \(\zeta=1\), então \(u=(b^n-\varepsilon)/2=(a^\delta-\varepsilon)/J\) é inteiro positivo e
\[
 M=(L/J-\varepsilon)(J^3/(2L^2)-16)=u(b^j-32).
\]
Para \(R\ge2^{16}\), \(J^3/L^2>16\) implica \(j>0\). A cota anterior \(|M+16\varepsilon|<1\) força \(M=-16\varepsilon\). Como \(b^j-32\) é ímpar, segue \(u=16\) e \(b^j=32-\varepsilon\), enquanto \(b^n=32+\varepsilon\). O primo \(b\) não pode dividir a diferença 2.

Se \(\zeta=2\), o inteiro \(u=2b^n-\varepsilon\) é ímpar e
\[
 8M=u(b^j-128).
\]
Para \(R\ge2^{24}\), \(j>0\) pela mesma cota, de modo que \(8M\) é ímpar. Isso contradiz \(|8M+128\varepsilon|<1\).

Nos casos finitos \(R<2^{16}\) e \(R<2^{24}\), respectivamente, use \(232<J<2R_{\max}\), \(b<\sqrt{R_{\max}}/\zeta\) e \(2J<\zeta b^\gamma<J\sqrt R\). O programa enumera 81 e 676 potências inferiores e 47 e 168 potências superiores antes dos últimos filtros. Recupera \(W=L\pm(J-2)\), verifica a razão, a massa normalizada e a segunda base prima, sem sobreviventes. [Verificador](check_exceptions.py)

## \(h=2\), com uma parte ímpar mista

As condições \(R\ge2^{16}\), \(D/J>\sqrt R/5\), e \(0.999<F<1.001\) dão \(E/D<51/50\) e, para qualquer escolha superior \(L\),
\[
 15<\frac{J^3}{2L^2}<17,\qquad
 |M+16\varepsilon|<\frac{21\log R}{\sqrt R}.
\]
A primeira cota vem de \(J^3/(2L^2)=16(W/L)/F\). Para a segunda, na margem anterior de \(M\) use \(1/\sqrt R\le1/256\) e \(\log R>10\). Se \(Q\) tem duas bases ímpares e algum fator é misto, há exatamente um fator misto, pois cada base divide no máximo dois fatores e as três partes ímpares são maiores que 1.

**Com \(J=A B_1=a^\alpha b^\beta\) misto**, escolha \(L=\zeta a^\gamma\) e \(W=(3-\zeta)b^\delta\). Temos \(n=\gamma-\alpha\ge1\), \(t_1=a^n\), \(H=a^{\max(0,2n-\alpha)}\) e \(S=a^{\max(0,\alpha-2n)}\). Por expansão,
\[
 2\zeta^2 B_1 H(M+16\varepsilon)
 =(\zeta t_1-\varepsilon B_1)(B_1^3 S-32\zeta^2 H)
      +32\zeta^2B_1H\varepsilon .
\]
Esse inteiro é não nulo. Para \(\zeta=2\), é ímpar. Para \(\zeta=1\) e \(H>1\), é \(-\varepsilon B_1^4\bmod a\), e para \(\zeta=1\) e \(S>1\), é \(64\varepsilon B_1\bmod a\). O outro caso \(H=S=1,\ \zeta=1\) daria \(J^3/(2L^2)=B_1^3/2\), fora de \((15,17)\) para todo \(B_1\) ímpar maior que 1. Quando \(H>1\), temos \(H<B_1^3/(16\zeta^2)\) pela cota de \(J^3/L^2\). Quando \(H=1\), temos \(2\zeta^2\le8<B_1^3\). Portanto o multiplicador é no máximo \(B_1^4\), e
\[
 21 B_1^4 \log R \le\sqrt R
\]
força um inteiro não nulo com módulo menor que 1. Pela troca das bases, a condição exclui um encontro se valer para o menor dos dois componentes de \(J\).

**Com um fator superior misto**, escreva \(J=a^\beta,\ L=\zeta a^\gamma A,\ A=b^\eta,\ W=(3-\zeta)b^\delta\). Ponha \(C=a^{\max(0,\beta-\gamma)}\), \(T=a^{\max(0,\gamma-\beta)}\) e \(j=3\beta-2\gamma\). A cota \(L>2J\) dá \(C\le A\). A cota \(J^3/L^2>16\) dá \(a^j>16\zeta^2 A^2\), logo \(j>0\). Agora
\[
 2\zeta^2 A^2 C(M+16\varepsilon)
 =(\zeta A T-\varepsilon C)(a^j-32\zeta^2 A^2)
      +32\zeta^2 A^2 C\varepsilon .
\]
Esse inteiro é \(-\varepsilon C a^j\bmod b\), que é não nulo. O multiplicador é no máximo \(8A^3\), portanto \(168A^3\log R\le\sqrt R\) também exclui o encontro. Restam os casos mistos que violam essas desigualdades e os casos mistos abaixo de \(2^{16}\).

```text
python -B check_exceptions.py
```
