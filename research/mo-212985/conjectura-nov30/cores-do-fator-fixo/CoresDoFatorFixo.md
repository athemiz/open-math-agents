# Exclusão com fatores fixos que admitem mais de uma alocação

Fixe primos distintos \(r_1,\dots,r_m\), com \(m\ge1\), tais que \((-1/r_j)=(2/r_j)=(3/r_j)=(5/r_j)=1\). Ponha \(R=\prod_jr_j\). Há uma família de densidade positiva de primos \(p\) para a qual a classe livre de quadrados \(d=pR\) fica excluída de toda coincidência tripla. O critério exige que \(p\) pertença ao fator \(A\) dos [cinco termos](../cinco-termos-reais/CincoTermos.md). Se os \(r_j\) forem resíduos mútuos e \((7/r_j)=1\) para todos eles, cada \(r_j\) ainda pode pertencer a qualquer dos três fatores segundo a tabela de Legendre. Os emparelhamentos excluem todas as \(3^m\) alocações. Para esses \(r_j\) fixos, a família de primos \(p\) obtida abaixo tem densidade \(2^{-(6+3m)}\).

## As classes que uma direção racional produziria

Considere os primos \(p\nmid 2\cdot3\cdot5\cdot7R\) com

\[
 (-1/p)=(2/p)=(3/p)=(5/p)=1,\qquad (7/p)=-1,\qquad (r_j/p)=1\quad(1\le j\le m).
 \tag{1}
\]

Os primos \(p,r_j\) são todos \(1\bmod8\). Para uma direção reduzida \(b/a\) de uma coincidência, com \(a,b\) ímpares e \(1<b/a<\sqrt2\), sejam \(d_A,d_C,d_H\) as partes livres de quadrados de

\[
A=2a^2-b^2,\qquad C=2b^2-a^2,\qquad H=9b^2-8a^2.
\]

Essas partes são coprimas duas a duas e têm produto \(d\). De fato, \(\gcd(A,C)=\gcd(A,H)=1\) e só o 7 poderia ocorrer em ambas \(d_C,d_H\). Esse 7 faria \(d_C,d_H\) valerem \(7\bmod8\), pois todos os primos de \(d\) são \(1\bmod8\). Cada uma das três partes deve valer \(1\bmod8\) pelo valor da forma correspondente. Se \(p\mid d_C\), então \(H\equiv-7b^2\bmod p\), em desacordo com \((d_H/p)=1\). Se \(p\mid d_H\), então \(C\equiv(7/8)b^2\bmod p\), em desacordo com \((d_C/p)=1\). Nos dois casos \(p\nmid b\) pela primitividade. Assim \(p\mid d_A\).

O [quociente elíptico](../cinco-termos-reais/AlturasPorClasse.md) é \(E(d)\colon v^2=u(u+7d)(u+27d)\), com abscissa \(u=9d-18d(b/a)^2\). As três coordenadas de Kummer \((u,u+7d,u+27d)\) são representadas por

\[
 \lambda=(-d d_C,-2d d_H,2d d_A)=\Lambda\tau,
 \qquad \Lambda=(-d,-2d,2),\qquad \tau=(d_C,d_H,d_Cd_H).
 \tag{2}
\]

Aqui \(u=-9dC/a^2\), \(u+7d=-2dH/a^2\) e \(u+27d=18dA/a^2\). O elemento \(\tau\) é apoiado nos primos fixos de \(R\).

As duas classes \(\Lambda\) e \(\Theta=(d,d,1)\) pertencem a \(\operatorname{Sel}_2 E(d)\) em toda a família (1). Para \(\Lambda\), use a cobertura \(s^2+dt^2=10h^2,\ z^2+2dt^2=27h^2\). Para \(\Theta\), use \(z_1^2-z_0^2=7h^2,\ z_2^2=d(z_0^2+27h^2)\). Nos lugares \(2,3,5,\infty\), o número \(d\) é quadrado. Tome \(h=1,t=1/\sqrt d,s=3,z=5\) na primeira cobertura e \(h=0,z_0=z_1=1,z_2=\sqrt d\) na segunda. Em \(7\) use as mesmas escolhas se \(d\) é quadrado. Caso contrário, na primeira tome \(h=0,t=1\), com \(s^2=-d,z^2=-2d\), e na segunda tome \(h=1,z_0=2\), com \(z_1^2=11,z_2^2=31d\). Em qualquer \(q\mid d\), a primeira tem \(h=1,t=0,s^2=10,z^2=27\), e a segunda tem \(h=1,z_2=0,z_0^2=-27,z_1^2=-20\). Nos primos restantes, ambas têm redução lisa de gênero um. Nos feixes de quádricas diagonais, os quatro coeficientes lineares são dois parâmetros e \(d(\lambda+2\mu),-10\lambda-27\mu\) na primeira, e dois parâmetros e \(-\lambda-d\mu,-7\lambda-27d\mu\) na segunda. As quatro raízes do determinante são distintas fora de \(2\cdot3\cdot5\cdot7d\), o que dá a redução lisa. Hasse–Weil e Hensel dão os pontos locais restantes.

Escreva o emparelhamento de Cassels em sinais. A classe de 2-torção em \(u=-27d\) é \(T=(-3d,-5d,15)\), de modo que

\[
 F=\Lambda T=(3,10,30),\qquad U=\Theta T=(-3,-5,15).
\]

Logo \(F,U\) são classes de Selmer constantes na família. Como a imagem de Mordell–Weil está no radical, basta obter \(\langle\lambda,\Theta\rangle_d=-1\). Pela bilinearidade e por \(T\) estar no radical, esse sinal é \(\langle F,U\rangle_d\langle\tau,U\rangle_d\). [Cassels, *Second descents for elliptic curves*](https://doi.org/10.1515/CRLL.1998.001)

## O espaço constante de classes apoiadas em \(R\)

O corpo \(K_0=\mathbb Q(\sqrt{-1},\sqrt2,\sqrt3,\sqrt5,\sqrt{r_1},\ldots,\sqrt{r_m})\) tem grau \(2^{4+m}\). É não ramificado em 7, logo existe por Chebotarev um primo \(p_0\) que cinde em \(K_0\) e satisfaz \((7/p_0)=-1\). Fixe um desses primos. Defina \(W\) como o subespaço de \(\operatorname{Sel}_2 E(p_0R)\) formado por classes \((s,t,st)\) com \(s,t\) produtos dos \(r_j\).

Para todo \(p\) de (1), o espaço \(W\) é o mesmo. Com \(S=\{\infty,2,3,5,7,r_1,\ldots,r_m\}\), o quociente \(p/p_0\) é quadrado em cada lugar de \(S\), por reciprocidade quadrática e pelo critério de quadrados locais para unidades. A identificação das curvas por torção quadrática preserva as coordenadas de Kummer como classes locais. Nos lugares \(p\) e \(p_0\), todo \((s,t,st)\) apoiado em \(R\) é trivial. Nos demais lugares, ambas as curvas têm boa redução ímpar e a imagem de Kummer contém todas as classes não ramificadas. De fato, as raízes distintas módulo o primo implicam que as valorações das três coordenadas de Kummer são pares. A redução identifica \(E(\mathbb Q_\ell)/2E(\mathbb Q_\ell)\) com \(\widetilde E(\mathbb F_\ell)/2\widetilde E(\mathbb F_\ell)\), pois o núcleo de redução é 2-divisível. Esse grupo tem ordem quatro pela 2-torção cindida, igual à ordem do subgrupo não ramificado. Em particular, se \(\lambda\) em (2) viesse de Mordell–Weil, \(\tau=\lambda\Lambda\) pertenceria a \(W\).

Se os \(r_j\) forem resíduos mútuos e tiverem \((7/r_j)=1\), então \(W\) tem dimensão \(2m\). Nesse caso cada gerador possível \(\tau_{C,j}=(r_j,1,r_j)\) e \(\tau_{H,j}=(1,r_j,r_j)\) é trivial localmente nos primos de \(2\cdot3\cdot5\cdot7pR\) diferentes de \(r_j\), e não ramificado nos demais. Em \(r_j\), as respectivas classes de Kummer dos pontos de 2-torção em \(u=-7d\) e \(u=0\) são

\[
 (-7d,-140d^2,20d),\qquad (189d^2,7d,27d).
\]

Elas se reduzem a \(\tau_{C,j},\tau_{H,j}\) em classes locais, pois \(d/r_j,-1,2,3,5,7\) são quadrados em \(\mathbb Q_{r_j}\). Neste caso apenas a cor de \(p\) é forçada pela tabela local. Os símbolos de Legendre entre os primos da classe são todos positivos, e os \(r_j\) têm símbolos positivos para \(3,5,7\).

## Independência dos corpos governantes e densidade

Seja \(e=\dim W\) e escolha uma base \(T_1,\ldots,T_e\) de \(W\). Aplique o Teorema 3.2 de Smith a cada par \((F,U),(T_1,U),\dots,(T_e,U)\), comparando \(pR\) com \(p_0R\) e usando \(S\) acima. O conjunto \(S\) inclui os lugares de má redução de \(E(1)\), os lugares acima de 2 e o lugar real, e o grupo de classes de \(\mathbb Q\) é trivial. A razão das torções é quadrada nos lugares de \(S\), e as classes de cada par são Selmer para as duas torções. Escreva \(K_i\subseteq K_0\) para o corpo de trivialização de cada par. Na prova de Smith, o corpo governante é a extensão de \(K_i\) cortada pela restrição a \(G_{K_i}\) de uma 1-cocadeia \(\Gamma_i\) cujo cobordo é o produto cup do par. A cocadeia pode ser escolhida com extensão governante não ramificada fora dos lugares acima de \(S\). Como \(K_i\) também é não ramificado fora de \(S\), o compositum \(M\) de todos esses corpos com \(K_0\) é não ramificado fora de \(S\). [Smith, Lema 3.1, Teorema 3.2 e sua prova](https://arxiv.org/pdf/1607.07860#page=12)

Identifique os caracteres quadráticos de \(K_0/\mathbb Q\) com as classes dos radicandos, usando \([x]\) para o caráter de \(\sqrt x\). Em coordenadas de Kummer nas duas primeiras posições, a forma alternada obtida ao somar o produto cup com seu transposto para o par \(((a,b,ab),U)\) é

\[
\mathcal B_{a,b}=[a]\wedge[-5]+[b]\wedge[-3].
\tag{3}
\]

Aqui \(\xi\wedge\zeta\) vale \(\xi(g)\zeta(h)+\xi(h)\zeta(g)\) em \((g,h)\), em \(\mathbb F_2\). A fórmula usa o emparelhamento de Weil nas duas coordenadas independentes de 2-torção. Para \(F\), a forma é não nula e tem coeficiente um em \([2]\wedge[-1]\). Para \((a,b,ab)\in W\), tanto \([a]\) como \([b]\) estão no espaço gerado pelos \([r_j]\). Como \([-5]\) e \([-3]\) são independentes no espaço gerado por \([-1],[2],[3],[5]\), a aplicação em (3) é injetiva nesse espaço de pares. As \(e+1\) formas associadas a \(F,T_1,\dots,T_e\) são, portanto, independentes.

Sobre \(G_{K_0}\) as \(\Gamma_i\) são caracteres. Uma combinação cuja restrição se anulasse fatoraria por \(\operatorname{Gal}(K_0/\mathbb Q)\), pois seu cobordo já fatora por esse grupo. O cobordo em um grupo abeliano é simétrico, em contradição com a independência em (3). Assim \(\operatorname{Gal}(M/K_0)\) é \((\mathbb Z/2)^{e+1}\). O núcleo é central porque suas coordenadas vêm de subgrupos normais de ordem dois nas extensões governantes. Em cada coordenada, o comutador de levantamentos de \(g,h\in\operatorname{Gal}(K_0/\mathbb Q)\) é \(\mathcal B_i(g,h)\), obtida comparando \(\Gamma_i(gh)\) com \(\Gamma_i(hg)\). Pela independência das formas, esses vetores de comutadores geram o núcleo todo. Logo o subcorpo abeliano máximo de \(M/\mathbb Q\) é \(K_0\). Em particular \(\sqrt7\) é independente de \(M\), pois falta a \(K_0\).

Pelo teorema de Smith, para \(p\) de (1), cada diferença de emparelhamento entre \(E(pR)\) e \(E(p_0R)\) é dada pelo Artin em seu corpo governante. Use o produto de um ideal acima de \(p\) e um acima de \(p_0\), que tem norma \(pp_0\), da classe quadrada de \(p/p_0\). Ambos os primos cindem em \(K_0\) e estão fora de \(S\). A parte de \(p_0\) é constante, de modo que há um único elemento de \(\operatorname{Gal}(M/K_0)\) que impõe

\[
 \langle F,U\rangle_{pR}=-1,\qquad
 \langle T_i,U\rangle_{pR}=+1\quad(1\le i\le e).
 \tag{4}
\]

Em \(M(\sqrt7)\) escolha ainda o elemento não trivial em \(\mathbb Q(\sqrt7)\). A classe de conjugação resultante tem um elemento, e sua restrição a \(K_0(\sqrt7)\) impõe (1). A densidade em todos os primos \(p\), com os \(r_j\) fixos, é exatamente \(2^{-(6+m+e)}\) para a família definida por (1) e (4). Em (4), toda classe \(\tau\in W\) emparelha positivamente com \(U\), de modo que \(\lambda\) em (2) emparelha negativamente com \(\Theta\). A exclusão vale em toda altura para cada classe \(d=pR\) dessa família.

## Exemplo com \(d=241\cdot5881\)

Tome \(p=241\), \(r=5881\), \(m=1\). Temos \((r/p)=(7/r)=1\) e os outros símbolos de (1). O caráter do par \((F,U)\) coincide com o do par \((F,\Lambda\Theta)\), por alternância. Como \(d/241=5881\) é quadrado em \(2,3,5,7,\infty\), a calibração em \(241\) e o símbolo de Artin em \(5881\) dão \(\langle F,U\rangle_d=\chi(p)\chi(r)=-1\). Para \(p\), as raízes de \(3,10\) são \(56,97\), e o produto \((1+56)(3+97)\) vale \(157\bmod p\), não resíduo. Para \(r\), as raízes \(1451,967\) dão \(2881\bmod r\), resíduo. [Corpo governante e calibração em \(241\)](../classes-de-posto-zero/PrimosDePostoZero.md#calibração-do-emparelhamento-em-241)

O mesmo sinal sai diretamente de \(\langle\Lambda,\Theta\rangle_d\). Pontos racionais nas duas cônicas de \(\Lambda\) são \((s,t,h)=(63,-1,377)\) e \((z,t,h)=(229,1,-327)\), com tangentes \(63s-dt-3770h\) e \(229z+2dt+8829h\). Em \(7\), as coordenadas \((h,t,s,z)=(0,1,2,1)\bmod7\) dão tangentes unitárias \((4,4)\). Em \(241\), use \((1,0,97,168)\bmod241\), dando \((172,65)\), com produto resíduo. Em \(5881\), use \((1,0,967,4353)\bmod5881\), dando \((4222,15)\), com produto não resíduo. Os valores de \(h,t\) são exatos, e as raízes unitárias em \(s,z\) levantam por Hensel. As contribuições dos outros lugares são triviais pelo mesmo argumento abaixo.

Para calcular \(\langle\tau_C,U\rangle_d\) e \(\langle\tau_H,U\rangle_d\), pode-se usar \(\Theta=(d,d,1)\) no segundo argumento. Na cobertura de cada \(\tau\), as duas projeções relevantes têm equações

\[
 Y^2=r(Z^2-Nh^2),\qquad X^2=Z^2-Ph^2,
\]

com \((N,P)=(20p,27p)\) para \(\tau_C=(r,1,r)\) e \((N,P)=(27p,20p)\) para \(\tau_H=(1,r,r)\). Pela equação \(u+27d=r Z^2/h^2\), a coordenada \(Y\) é a de Kummer com coeficiente 1 e \(X\) a outra com coeficiente \(r\). As soluções primitivas \((u_0,v_0,h_0)=(-3554,4,51),(-1311,-3,-16)\), respectivamente, satisfazem \(u_0^2-rv_0^2=Nh_0^2\). As tangentes às duas cônicas em \((Z,Y,h)=(u_0,rv_0,h_0)\) e \((Z,X,h)=(1,1,0)\) são \(L_1=u_0Z-v_0Y-Nh_0h\) e \(L_2=Z-X\). A ordem das duas tangentes no produto não importa porque os dois argumentos de Hilbert são ambos \(d\).

Em \(7,p,r\), tome \(h=1\) e as coordenadas abaixo módulo \(\ell\). Em \(7,p\), fixe \(Z=1\) e levante \(X,Y\) por Hensel. Em \(r\), fixe \(Y=0\) e levante as raízes em \(Z^2=N\) e \(X^2=N-P\). Todas as raízes levantadas são unidades.

| Classe | \(\ell\) | \((Z,Y,X)\) | \((L_1,L_2)\bmod\ell\) |
|---|---:|---:|---:|
| \(\tau_C\) | 7 | \((1,5,2)\) | \((2,6)\) |
| \(\tau_C\) | 241 | \((1,45,240)\) | \((122,2)\) |
| \(\tau_C\) | 5881 | \((185,0,1760)\) | \((2364,4306)\) |
| \(\tau_H\) | 7 | \((1,2,2)\) | \((5,6)\) |
| \(\tau_H\) | 241 | \((1,45,240)\) | \((29,2)\) |
| \(\tau_H\) | 5881 | \((2491,0,2369)\) | \((2389,122)\) |

Em \(7\), \(d,L_1,L_2\) são unidades, logo os símbolos são triviais. Em \(p,r\), temos \(v_\ell(d)=1\) e o produto dos dois valores de tangente é um resíduo não nulo nas quatro linhas correspondentes. Em \(2,3,5,\infty\), \(d\) é quadrado. Em qualquer outro lugar, o modelo de cada cônica tem redução lisa e cada projeção de um ponto integral primitivo da cobertura é primitiva. A reta tangente é primitiva e corta o dobro da seção de tangência, sem componente vertical. Sua valoração é par, de modo que o símbolo com a unidade \(d\) é trivial. Isso dá \(\langle\tau_C,U\rangle_d=\langle\tau_H,U\rangle_d=+1\). Portanto \(1417321\) é excluído com as três alocações de \(5881\) ainda possíveis pela tabela local. A curva \(E(1417321)\) tem posto positivo pelo ponto \((4538507421,307373911969992)\), que fica fora da [2-torção racional](../cinco-termos-reais/AlturasPorClasse.md#as-duas-curvas-elípticas). [Verificador das contas](conferir_exemplo.py)
