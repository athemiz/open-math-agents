# O bloco primo inferior entre 9 e o corte de um encontro

Escreva \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\text{ primo}}q\) e \(C(B)=T(B)-P(B)\). Suponha um encontro \(Y=P(p)=C(B)=T(t)>28\), com \(p\) primo e \(B\) não primo. Desde a ponta real \(T(7)=P(11)=C(9)=28\), considere as diferenças de blocos

\[
 A=P(B)-P(9)=P(B)-17,\qquad
 M=P(p)-P(11)=C(B)-C(9)=Y-28.
\]

**Se \(A\mid M\), então \(\log B>450\) e \(A\) tem ao menos quatro divisores primos distintos.** A afirmação exclui a família mesmo quando o encontro acima de 28 seria isolado. Usa a divisibilidade do bloco primo a partir de 9, que tem massa diferente de \(P(B)\). [Restrição anterior para a divisibilidade por \(P(B)\)](../../excesso-zero-nov29/fatores-distintos/DivisibilityByTheLowerPrimeSum.md)

## Descida a partir dos blocos exatos

O bloco de inteiros consecutivos entre 9 e \(B\) tem massa \(A+M=T(B)-45\). Assim, com \(m=M/A\ge1\), temos

\[
 T(t)-28=mA,\qquad T(B)-45=(m+1)A.
\tag{1}
\]

Ponha \(U=P(B)=A+17\), \(L=\log B\), \(h=B-t\), \(J=B+t+1\), \(n=4m+2\). A cobertura anterior dá \(B>47.7\cdot 10^{12}\), logo \(L>31.4\). As cotas para \(Z(B)=T(B)/P(B)\) dão \(L-.52<Z(B)<L-.50\) e \(U>B^2/(2L)\). Na identidade \(Z(B)=m+1+(28-17m)/U\), o caso \(m=1\) daria \(Z(B)<3\). Para \(m\ge2\), temos \(m>L-1.52\) e, portanto, \(m\ge30\), \(n\ge122\). A mesma identidade escrita como \(m(1-17/U)=Z(B)-1-28/U\) dá \(m<2L\), pois \(U>34\). Assim \(0<(17m-28)/U<68L^2/B^2<.001\), usando \(B>1000L\), que já segue de \(e^L>L^4/24\). Em particular,

\[
                 m+1.499<L<m+1.52.                              \tag{2}
\]

[Fronteira contínua](../../conjectura-nov29/cruzamentos-triangulares-primos/Range2684.md) · [Cotas recíprocas](../../PrimitiveCofactor.md) · [Axler, teoremas 1.1 e 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf)

Como \(hJ=2U\) e \((J-h)^2=225+8mA\), segue a equação simétrica

\[
                   h^2+J^2-293=n(hJ-34).                        \tag{3}
\]

No par real da ponta, \((h,J)=(2,17)\), valem \(hJ=34\) e \(h^2+J^2=293\). Para qualquer par positivo ordenado \(h<J\) de paridades opostas, a outra raiz \(J'=nh-J\) da equação em \(J\) é positiva, pois \(JJ'=h^2+34n-293>0\). Ao encontrar \(J'<h\), substituímos o par por \((J',h)\). Isso preserva (3) e as paridades opostas e diminui o maior termo. No fim, as duas raízes \(J,J'\) são maiores que \(h\). O valor do polinômio em \(h\) é então positivo, ou seja, \((n-2)h^2<34n-293\), e por isso \(h\le5\). Escolha \(r=\min(J,J')\). A outra raiz é pelo menos \(nh/2\), enquanto o produto é inferior a \(34n\), logo \(hr<68\).

Se \(hr=34\), a equação \(h^2+r^2=293\) dá a semente \((2,17)\). Se \(hr\ne34\), os limites \(1\le h\le5\), \(h<r\), \(hr<68\), a paridade oposta e \(n=(h^2+r^2-293)/(hr-34)\ge122\), \(n\equiv2\pmod4\), deixam quatro sementes \((n,h,r)=(134,1,52),(138,1,50),(218,1,40),(502,1,36)\). Para cada semente, invertemos a descida nas duas direções, começando por \((h,r)\) e \((h,nh-r)\) e aplicando \((x,y)\mapsto(y,ny-x)\). Os cortes \((x+y-1)/2\) aumentam em cada raio. Os oito raios excepcionais saltam por cima da janela (2), por comparações inteiras com limites racionais das exponenciais. [Verificador dos raios](check_lower_block_seeds.py)

Portanto, todo corte admissível tem \(\{h,J\}=\{X_k,X_{k+1}\}\), onde \(X_0=2\), \(X_1=17\) e \(X_{k+1}=nX_k-X_{k-1}\) para todo índice inteiro. O raio direto tem \(k\ge0\), e o raio reverso tem \(k\le-1\), começando pelo par com \(X_{-1}=2n-17\).

## A exclusão dos 60 primeiros índices de cada raio

Em ambos os sentidos, \(B<20n^{|k|}\). No raio direto, \(X_{k+1}\le17n^k\); no reverso, \(X_{-s}<2n^s\) para \(s\ge1\), por indução. Como (2) implica \(\log B>n/4\), se \(|k|\le60\) então \(n<2048\). A desigualdade \(n/4>\log20+60\log n\) vale em \(n=2048\) e a diferença é crescente daí em diante.

O primeiro teste racional de (2) deixa os pares \((274,12),(502,20),(1162,41),(1218,-43),(1462,50)\) para \((n,k)\). Para cada um, calcule exatamente \(Z=B(B+1)/(hJ)\) no corte da órbita e use a cota mais fina

\[
             \left|Z-\left(L-.5-\frac{.25}{L}\right)\right|<\frac{1.01}{L^2}.
\]

Com \(L_-=m+1.499\), \(L_+=m+1.52\), isso obriga \(L\) ao intervalo

\[
 \left(Z+.5+\frac{.25}{L_+}-\frac{1.01}{L_-^2},\quad
       Z+.5+\frac{.25}{L_-}+\frac{1.01}{L_-^2}\right).
\]

As comparações exatas com suas exponenciais excluem os cinco pares. O programa avalia a série de \(e^u\) até grau 60 com resto limitado pela série geométrica a partir do próximo termo, arredonda os extremos para fora e usa \(e^{m+u}=e^m e^u\). Assim \(|k|>60\), sem nova varredura de somas primas. [Cota fina](../diagonal-das-somas/PassosEmPostosDistintos.md#as-médias-dos-blocos-primos) · [Verificador](check_lower_block_seeds.py)

Nos dois raios, o termo maior cresce por fator maior que \(n-1\) em cada passo. No reverso, \(X_{-1}>n-1\). Logo \(B>(n-1)^{|k|}/2\). Por (2), \(n-1>4L-5.08\), de modo que \(L>61\log(4L-5.08)-1\). Isso é impossível para \(31.4<L\le450\). A diferença do lado direito e \(L\) é côncava e positiva nas duas pontas. Para a ponta maior basta \(e^{7.4}<(11/4)^7(3/2)<1794.92\).

## Divisores primitivos e fatores do bloco

Defina \(F_0=0\), \(F_1=1\), \(F_{k+1}=nF_k-F_{k-1}\) nos índices inteiros. Temos \(X_k=17F_k-2F_{k-1}\) e \(F_k^2-F_{k-1}F_{k+1}=1\), portanto

\[
 2A=X_kX_{k+1}-34=F_k R_k,
 \qquad R_k=289F_{k+1}-68F_k+4F_{k-1}=17X_{k+1}-2X_k.             \tag{4}
\]

Temos \(\gcd(F_k,R_k)\mid285=3\cdot5\cdot19\), pois \(R_k\equiv-285F_{k-1}\pmod{F_k}\), e dois termos consecutivos de \(F\) são coprimos. Os dois fatores de (4) têm paridades opostas, pois \(F_k\equiv k\pmod2\) e \(R_k\equiv F_{k+1}\pmod2\). Chamemos \(F^*,R^*\) aos valores absolutos com divisão por 2 no fator par, de modo que \(A=F^*R^*\).

As duas fatorações de (1) obrigam \(A\) a dividir \((t-7)(t+8)/2\) e \((B-9)(B+10)/2\). Os elementos de cada par diferem por 15 ou 19, respectivamente. Para toda potência prima ímpar \(\ell^e\mid A\), a valoração completa aparece num fator de cada par, salvo perda de no máximo um expoente quando \(\ell\mid15\cdot19\). A perda só pode ocorrer num dos pares, porque \(\gcd(15,19)=1\) e ambos são livres de quadrados. Logo \(\ell^e\), ou \(\ell^{e-1}\) no ramo excepcional, divide uma das diferenças \(h-2,h+2,h-17,h+17\). Para 2, a potência \(2^{e+1}\) aparece inteira em um fator de cada par. Como \(h=2U/J>B/(2L)>17\), toda potência prima em \(A\) é no máximo \(19(h+17)\).

Na órbita direta, \(|R_k|/2>7.5J\), pois \(h=X_k<J=X_{k+1}\). No reverso, \(|R_k|/2=J-8.5h\), pois \(J=X_k,h=X_{k+1}\) e \(J/h>n/2\). De fato, \(J/h>n/2\) nos dois raios fora de \(k=0\): começa acima desse limite no primeiro par de cada raio e cresce na etapa seguinte para \(n-h/J>n-1\). Segue \(R^*>52h>19(h+17)\), logo \(R^*\) tem pelo menos dois primos distintos.

Para \(F^*\), ponha \(s=|k|>60\) e \(\lambda=(n+\sqrt{n^2-4})/2>1\). Então \(F_s=(\lambda^s-\lambda^{-s})/(\lambda-\lambda^{-1})\), uma sequência de Lucas com soma das raízes \(n\) e produto 1. Se \(s\) for par, Bilu, Hanrot e Voutier dão um divisor primitivo em \(F_s\) e outro em \(F_{s/2}\). Eles são distintos e dividem \(F_s\), pois \(F_{2u}=F_u(\lambda^u+\lambda^{-u})\). Se \(s=2u+1\) for ímpar, use

\[
 F_{2u+1}=(F_{u+1}+F_u)(F_{u+1}-F_u).
\]

Os dois fatores ímpares são coprimos e são, respectivamente, os termos de índice \(s\) dos pares de Lehmer \((\sqrt\lambda,\sqrt{\lambda^{-1}})\) e \((\sqrt\lambda,-\sqrt{\lambda^{-1}})\). Em ambos, o produto é \(1\) ou \(-1\), o quadrado da soma é \(n+2\) ou \(n-2\), os dois números do par são inteiros algébricos e a razão não é raiz da unidade. Logo cada fator tem seu divisor primitivo. [Bilu, Hanrot e Voutier, Teorema 1.4](https://doi.org/10.1515/crll.2001.080)

Em todos os casos, um divisor primitivo \(\ell\) de índice \(i>30\) é ímpar e não divide \(n^2-4\), pela definição de divisor primitivo. Reduza as raízes de \(X^2-nX+1\) módulo \(\ell\). No caso decomposto, a ordem da razão relevante divide \(\ell-1\). No caso irredutível, as raízes são conjugadas e inversas, e a ordem divide \(\ell+1\). A razão relevante é \(\lambda^2\) para Lucas e é \(\pm\lambda\) para os dois pares de Lehmer, todas de norma 1 no caso irredutível. A ordem é exatamente \(i\), porque o denominador da fórmula do termo é não nulo na redução e uma ordem menor faria \(\ell\) dividir um termo anterior. Logo \(\ell\equiv\pm1\pmod i\) e \(\ell>19\). Assim os dois primos encontrados em \(F_s\) sobrevivem à normalização por 2 e nenhum deles divide \(R^*\), pelo máximo divisor comum de (4). Junto com os dois primos distintos de \(R^*\), isso prova a cota de quatro.

O argumento deixa em aberto os encontros com \(A\nmid M\) e o ramo divisível acima do limite de altura quando o bloco tem quatro ou mais divisores primos distintos.
