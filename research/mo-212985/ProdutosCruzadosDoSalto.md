# Produtos cruzados no salto do último primo

Seja \(P(n)\) a soma dos primos até \(n\), \(T(n)=n(n+1)/2\) e \(C(n)=T(n)-P(n)\). Em uma coincidência \(Y=P(p)=C(B)=T(t)\), com \(p\) primo, defina
\[
U=P(B),\quad W=P(p-1)=Y-p,\quad V=Y-U,
\qquad A=Y(V-p),\quad D=WV.
\]
Assim \(V\) e \(V-p\) são as somas verdadeiras dos primos nos intervalos \((B,p]\) e \((B,p)\). Em uma coincidência além de 28, ambas são positivas.

**As classes quadráticas positivas de \(A,D\) são distintas se \(U\) é uma potência de primo ou se \(U\mid W\).** Para um critério mais geral ponha
\[
D_0=\gcd(U,Y),\quad G_0=\gcd(U,W),\quad R_0=U/(D_0G_0),\quad q=\gcd(V,p).
\]
Se \(R_0\le p\) tiver cofator de no máximo 4 depois de retirar a potência de algum primo, as classes também são distintas. Se forem iguais e \(q=1\), todo cofator de \(R_0\) obtido dessa forma é \(\gg \log B/\log\log B\). Se forem iguais e \(q=p\), todo cofator de \(U\) desse tipo é \(\gg(\log B/\log\log B)^{1/5}\). As cotas assintóticas usam constantes absolutas e as exclusões acima valem em toda a faixa das possíveis segundas coincidências.

## Os dois casos do primo terminal

Escreva \(h=B-t\) e \(J=B+t+1\). Então \(0<h<J\), \(hJ=2U\) e \(J-h=2t+1\). A separação \(p>5B\) dá \(p\nmid UY\), pois \(2U=hJ\), \(2Y=t(t+1)\) e cada fator está estritamente entre 0 e \(p\). Logo também \(p\nmid W\). Em particular, \(D_0,G_0\) são coprimos e \(R_0\) é inteiro. A identidade e o MDC exatos são
\[
D-A=pU,\qquad \gcd(A,D)=D_0G_0q. \tag{1}
\]
Para conferir o MDC, um primo diferente de \(p\) pode ocorrer em apenas um dos pares \((Y,V)\) e \((V-p,W)\), que têm MDCs \(D_0,G_0\); os pares \((Y,W)\) e \((V-p,V)\) só podem compartilhar \(p\). Se \(p\mid V\), então \(p\) é coprimo aos outros dois fatores \(Y,W\) e \(\gcd(V,V-p)=p\). Isso demonstra também as valorações exatas em (1).

Se as classes coincidirem, divida os dois produtos por \(g=D_0G_0q\). Há inteiros coprimos positivos \(x,y\), com \(y>x\), tais que \(A=gx^2,D=gy^2\). Define-se o número real
\[
\rho=\frac{(\sqrt A+\sqrt D)^2}{p^2U}.
\]
As estimativas abaixo dão \(7/4<\rho<2\) e \(\sqrt A>U\). De \(D-A=pU\) obtemos \(\rho=(y+x)/(p(y-x))\) e \(y-x=pU/[\sqrt g(\sqrt A+\sqrt D)]<p\). Se \(q=1\), de \((y-x)(y+x)=pR_0\) segue \(p\mid y+x\). Tome \(a=(y+x)/p\) e \(b=y-x\). Então \(ab=R_0\) e \(a/b=\rho\). Se \(q=p\), tome \(a=y+x\) e \(b=y-x\). Agora \(ab=R_0\) e \(a/b=p\rho\), de modo que \(R_0>p\). Em ambos os casos \(\gcd(a,b)\mid2\) pela coprimalidade de \(x,y\).

No primeiro caso, fixe um primo \(\ell\), escreva \(a=a_0\ell^i,b=b_0\ell^j\) e retire todas as potências de \(\ell\) de \(R_0\), obtendo o cofator \(K_0=a_0b_0\). Se \(i\ge j\), o denominador reduzido de \(\rho\) é no máximo \(b_0\le K_0\). Se \(i<j\), é no máximo \(b_0\ell^{j-i}<a_0\le K_0\), já que \(\rho>1\). Como \(\rho<2\), segue \(K_0\ge 1/(2-\rho)>4\). Se \(U\mid W\), vale \(R_0=1\). A condição \(R_0\le p\) exclui o segundo caso diretamente.

Ainda no primeiro caso, \(2b-a\ge1\) dá \(b\ge1/(2-\rho)>4\), logo \(a\ge9\) e \(R_0\ge45\). A estimativa assintótica de \(2-\rho\) mostra \(R_0\gg (\log B/\log\log B)^2\). Ambas as cotas valem também no segundo caso por \(R_0>p\).

Em ambos os casos, \(\gcd(a,b)\mid2\) garante \(K_0\ge b/2\). Para \(\ell\) ímpar, ele só pode ocorrer em um fator; para \(\ell=2\), o menor dos dois fatores de potência de dois é no máximo dois. Como \(a/b<2q\), segue \(K_0>\sqrt{R_0/(8q)}\), uma restrição adicional quando \(R_0\) é grande.

## Desigualdades em toda a faixa restante

Ponha \(w=\log B\), \(s=Y/U\), \(z=T(p)/Y\) e \(\epsilon=p/U\). A cobertura dá \(B>36\cdot10^{12}\) e \(w>31\). Os limites explícitos para \(T(n)/P(n)\) dão
\[
w-1.52<s<w-1.50,\qquad w-0.52<z<13w/12,
\qquad p+1<(21/20)B\sqrt w.
\]
Aqui \(p>B\) segue de \(T(B)/P(B)>2\). Da identidade \(p(p+1)=B(B+1)(1-1/(s+1))z\), obtém-se \((p/B)^2>29\), e portanto \(p>5B\). Também \(U>B^2/(2w)\), logo \(\epsilon<(21/10)w^{3/2}e^{-w}<1/100\), usando \(e^w>w^4/24\) e \(31^5>5040^2\). Como \(A/U^2=s(s-1-\epsilon)>1\), \(\sqrt A>U\). [Cobertura](ContinuousCoverage.md), [Limites de Axler usados aqui](PrimitiveCofactor.md), [Cota de \(p\) e cálculo das constantes](AnteriorCofactors.md)

Entre \(4A/(p^2U)\) e \(4D/(p^2U)\) obtemos
\[
\frac{2(s-1-\epsilon)(1+1/p)}{z}<\rho<\frac{2(s-1)(1+1/p)}{z}. \tag{2}
\]
Para o limite inferior, \(z<\log p-1/2<w+\tfrac12\log w-0.45\) pela cota de \(p\) e por \(\log(21/20)<1/20\). Agora \(2(w-2.53)>(7/4)(w+\tfrac12\log w-0.45)\). A diferença é crescente para \(w>31\) e positiva em 31 usando \(\log31<3.5\). O superior de (2) é menor que dois, pois \(z-(s-1)>1.98\) e \((s-1)/p<1\). Para a ordem assintótica, \(p/B\sim\sqrt w\) segue da identidade do parágrafo anterior, usando \(\log p=w+O(\log w)\). Consequentemente \(z-s=\tfrac12\log w+O(1)\). De (2), \(2-\rho=(\log w+O(1))/w\).

## O caso em que \(p\) divide a soma do bloco

Suponha \(q=p\), de modo que \(a/b=p\rho\). Tome \(\lambda=J/h\) e
\[
F=\frac{4h a^2}{J^3 b^2}=\frac{4sz\rho^2}{(1+1/p)\lambda^2}.
\]
Pois \(J^3/h=2U\lambda^2\) e \(p^2(1+1/p)=2Yz\). De \((J-h)^2-1=8Y\) segue \(4s+1<\lambda<4s+3\). Substituindo (2), segue
\[
\frac{s}{z}\left(\frac{s-1-\epsilon}{s+3/4}\right)^2<F<1 . \tag{3}
\]
Para o limite superior, use \(\lambda>4s\), \(z>s\) e \((1-1/s)^2(1+1/p)<1\), pois \(1<s<p\). Para o limite inferior, \((\tfrac12\log w-0.45)/w\) decresce a partir de 31 e vale menos que \(13/310\) nesse ponto. Logo \(z/w<1+13/310\), \(s/w>19/20\) e \(1-(7/4+\epsilon)/(s+3/4)>47/50\). Portanto (3) dá
\[
 F>\frac{19/20}{1+13/310}\left(\frac{47}{50}\right)^2>\frac45. \tag{4}
\]
Para \(w\ge90\), temos \(z/w<31/30\) por \(\log90<5\) e pelo decréscimo de \((\log w)/w\). Também \(s/w>49/50\), e \(s+3/4>88\) dá \(1-(7/4+\epsilon)/(s+3/4)>49/50\). Assim \(F>(30/31)(49/50)^3>9/10\) nessa faixa. O mesmo cálculo assintótico de (2) dá \(1-F=(\tfrac12\log w+O(1))/w\).

Se \(K=U/\ell^{v_\ell(U)}\), retire potências de \(\ell\) de cada inteiro \(h,J,a,b\). Denote os quatro cofatores por \(h_0,J_0,a_0,b_0\). Valem \(h_0J_0\le2K\) e \(a_0b_0\le K\), pois \(hJ=2U\) e \(ab\mid U\). Escreva \(F=\ell^E A_0/B_0\) com \(A_0=4h_0a_0^2\le8K^3\), \(B_0=J_0^3b_0^2\le8K^5\). Se \(E\ge0\), o denominador reduzido não excede \(B_0\). Se \(E<0\), ele não excede \(\ell^{-E}B_0<2A_0\), pois \(F>1/2\). Em ambos os casos o denominador é no máximo \(16K^5\). Portanto \(K^5\ge 1/[16(1-F)]\).

Se \(U=\ell^e\), então \(h\ge U/B>B/(2w)>2\), pois \(J\le2B\). Os dois fatores \(h,J\) têm paridades opostas, logo \(\ell\) é ímpar. Como \(a,b\) são potências de \(\ell\) e \(\{h_0,J_0\}=\{1,2\}\), segue \(F=\ell^E/2\) ou \(F=8\ell^E\). A primeira opção exigiria \(8/5<\ell^E<2\), impossível. Na segunda, (4) dá \(8<\ell^{-E}<10\), logo \(\ell=3\), \(E=-2\) e \(F=8/9\).

Nessa segunda orientação, \(h=2\cdot3^i\) e \(J=3^j\). Escrevendo \(a/b=3^d\) para um inteiro \(d\), temos \(E=i+2d-3j=-2\), portanto \(j-i\) é par. Como \(\lambda=3^{j-i}/2>4s+1>118\), segue \(\lambda\ge729/2\). Por outro lado \(\lambda<4s+3<4w-3\), de modo que \(w>735/8>90\). Então \(F>9/10\), em contradição com \(F=8/9\). Isso exclui \(U\) potência prima também no caso \(q=p\).

## Relação com as outras restrições

O teste usa as quatro somas reais \(Y,W,V,V-p\) e toma classes dos produtos sem deslocamento por 1. Os estudos relacionados tratam dos discriminantes anteriores, da parte de potência prima em \(P(B)C(p)/g^4\) e de classes dos centros ou de outros pares de somas. O cofator \(R_0\) é \(R=U/\gcd(U,W)\) dividido ainda por \(\gcd(U,Y)\). Uma possível segunda coincidência de classes distintas satisfaz a restrição. [Discriminantes anteriores](EqualClassesBeforeTheJump.md), [Potências primas](PrimePowerShare.md), [Classes dos centros](SquareClassesAtTheLastPrime.md), [Produtos com somas complementares](centros_separados_pelo_primo.md), [Cofatores de \(W\)](AnteriorCofactors.md)

## Controles exatos

Em \(p=11\), o crivo recupera \(Y=C(9)=T(7)=28\), \(U=W=17\), \(V=p\) e \(A=0\). A positividade necessária ao critério fica assim explicitamente testada. Para \(p=181\) os dados reais dão \(R_0=107<p\), \(q=1\) e classes distintas. Em \(p=1187\), \(U=P(505)=22039\) é primo e as classes são distintas. No ramo \(q=p\), os primos reais 97 e 3257 dão classes distintas. No total, dos 183.072 primos até 2.500.000, 183.065 têm os dois produtos positivos e nenhum tem classes iguais. Entre os 183.062 extremos com produtos positivos e \(p\nmid UY\), só 97 e 3257 têm \(p\mid V\). Os três minimizadores da frente de 910.815.110 primos, com somas confirmadas separadamente, também têm classes distintas e satisfazem as desigualdades inteiras suficientes \(16A>7p^2U\) e \(4D<2p^2U\).

Há dois controles algébricos de classes iguais com valores de prefixo sintéticos. Com \((p,Y,U)=(61,453,90)\) temos \(q=1\), \(R_0=15\), \(a=5,b=3\), e a cota do cofator é atingida ao retirar 5. Com \((23,98,29)\) temos \(q=23\), \(R_0=29\), \(a=29,b=1\). Esses controles testam a extração aritmética em cada ramo. [Verificador](verificar_produtos_cruzados_do_salto.py), [Resultados](produtos_cruzados_do_salto_controles.json)

O núcleo do Lean 4.33.1 verificou a diferença dos produtos, a extração de \(p\) de \(y+x\), a desigualdade inteira \(b\le K_0(2b-a)\) e a consequência \(K_0\ge5\) sob \(7b<4a<8b\). O relatório lista apenas `propext`, `Classical.choice` e `Quot.sound`. As cotas analíticas e o cálculo de MDC estão demonstrados acima. [Fonte Lean](ProdutosCruzadosDoSalto.lean)
