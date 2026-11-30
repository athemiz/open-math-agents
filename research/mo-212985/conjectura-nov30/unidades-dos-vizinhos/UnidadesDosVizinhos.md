# Denominadores de norma um nos dois vizinhos

Num encontro \(Y=T(t)=C(B)=P(p)\), seja \(q\) o sucessor primo de \(p\). Ponha \(U=P(B)\), \(x=2t+1\), \(y=2B+1\), \(L=\log B\) e \(w=\log p\). Para cada \(z=x,y\), defina

\[
 u_z^-=\sqrt{z^2-8p},\qquad u_z^+=\sqrt{z^2+8q},\qquad
 n=2(p+q),\qquad M_z=z^2+4(q-p).
\]

Os radicandos vêm dos prefixos genuínos \(P(p-1)\) e \(P(q)\). Os elementos \((z+u_z^-)/2\) e \((z+u_z^+)/2\) têm normas \(2p\) e \(-2q\) nos respectivos campos. O produto dos radicandos dá um elemento diferente de norma quadrada:

\[
 F_z=u_z^-u_z^+=\sqrt{M_z^2-4n^2},\qquad
 \eta_z=\frac{M_z+F_z}{2}
       =\left(\frac{u_z^-+u_z^+}{2}\right)^2,\qquad
 \bar\eta_z=n^2/\eta_z .
\]

Se \(F_z\) é irracional, \(\eta_z\) é inteiro algébrico de \(\mathbb Q(F_z)\), pois tem traço inteiro \(M_z\) e norma \(n^2\). Quando os dois campos vizinhos são quadráticos distintos, o traço relativo do produto dos dois geradores \((z+u_z^\pm)/2\) até \(\mathbb Q(F_z)\) vale \(\eta_z-2(q-p)\). O elemento \(\gamma_z=\eta_z/n\) tem norma um e traço \(M_z/n\). Como \(M_z\) é ímpar e \(4\mid n\), \(\gamma_z\) tem denominador diádico e não é inteiro algébrico.

**Resultado.** Em toda altura aberta \(L>31.4\), suponha que os dois campos do produto coincidam e sejam quadráticos. Escreva \(F_x=v_x\sqrt d,\ F_y=v_y\sqrt d\), com \(d>1\) livre de quadrados. Seja \(C_R\) o menor inteiro positivo que torna \(C_R\gamma_y/\gamma_x\) integral e \(C_T\) o menor que torna \(C_T\gamma_x\gamma_y\) integral. Então

\[
                  C_R>\frac{L^2}{1.17},\qquad
                  C_T v_x>\frac{L^2}{\log L}.                   \tag{1}
\]

Em particular, os campos não podem coincidir quando \(p+q\) é potência de dois e \(v_x\le L^2/\log L\). Uma extensão a \(p+q\) com um fator primário dominante aparece abaixo. As hipóteses tratam dos produtos verticais de radicandos, enquanto os produtos horizontais são os testes separados de cada prefixo vizinho. [Separação anterior dos vizinhos](../norma-do-candidato/DoisVizinhos.md) · [Fronteira para a altura em aberto](../../conjectura-nov29/fronte-47/README.md)

## O quociente

Usamos \(x>1.96B\), \(L-.52<T(B)/U<L-.50\), \(5B<p,q<1.05B\sqrt L\), \(p>.97B\sqrt w\) e \(8U<4.08B^2/L\), válidos na faixa indicada. Em particular \(u_x^->1.95B\) e \(F_x>(1.95B)^2\). [Cotas para os cortes e vizinhos](../norma-do-candidato/DoisVizinhos.md) · [Limite inferior para \(p/B\)](../../conjectura-nov29/reflexao-dos-primos/CaudaRefletida.md) · [Estimativas de Axler](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Escreva \(R=\gamma_y/\gamma_x=\eta_y/\eta_x>1\). A derivada de \(\log(M+\sqrt{M^2-4n^2})\) em \(M\) é \(1/\sqrt{M^2-4n^2}\). Portanto, como \(M_y-M_x=8U\),

\[
 0<\log R<\frac{4.08}{1.95^2 L}<\frac{1.08}{L},\qquad
 0<R+R^{-1}-2=2(\cosh(\log R)-1)<\frac{1.17}{L^2}.
\]

Para a última cota, use \(\log R<.035\) e \(2(\cosh t-1)\le t^2\cosh t\), com \(\cosh(.035)\le (1-.035^2/2)^{-1}\).

Para qualquer \(\xi\) de norma um no campo comum, seu menor denominador integral \(C\) é o denominador do traço reduzido de \(\xi\). De fato, se \(C\operatorname{Tr}\xi\) é inteiro, \(C\xi\) satisfaz a equação mônica com termo linear \(-C\operatorname{Tr}\xi\) e constante \(C^2\). Reciprocamente, a integralidade de \(C\xi\) implica a do seu traço. Assim \(C_R(R+R^{-1}-2)\) é um inteiro positivo. Isso prova a primeira desigualdade de (1).

## O produto e a vizinhança do inteiro 4

Ponha \(T_0=\gamma_x\gamma_y>1\) e \(I=\bar\eta_x-\bar\eta_y>0\). Como \(\bar\eta_z=n^2/\eta_z\), temos \(\eta_y-\eta_x=T_0I\) e \(F_y-F_x=(T_0+1)I\). No campo comum, escreva

\[
 k=\frac{T_0-T_0^{-1}}{\sqrt d},\qquad
 H=\frac{v_y-v_x}{k}=\frac{I}{1-1/T_0}.
\]

O inteiro algébrico \(C_TT_0\) e seu conjugado diferem por um múltiplo inteiro de \(\sqrt d\), portanto \(C_Tk\) é inteiro positivo.

Para limitar \(H\), use \(R_*=x^2y^2/(16p^2 U)\), \(Z(a)=T(a)/P(a)\) e \(\varepsilon=8q/x^2\). A identidade

\[
 R_*=\frac{2Z(B)}{Z(p)}
      (1+1/p)(1+1/(8Y))(1+1/(8T(B)))
\]

vem de \(Y=P(p)\). O produto das correções está entre 1 e \(1+3/B\). Com \(L+\log 5<w<L+\frac12\log L+.05\) e as cotas \(u-.52<Z(e^u)<u-.50\), resulta

\[
 \frac{2(L-.52)}{w-.50}<R_*<2(1-1/L).
\]

Para a cota superior, compare \((L-.50)(1+3/B)\) com \((L+1.08)(1-1/L)\), usando \(w-.52>L+1.08\). A diferença entre a última expressão e \(L-.50\) é \(.58-1.08/L\). [Expansões recíprocas da soma prima](../norma-do-candidato/CofatorDaNorma.md)

Para \(s\in[x^2,y^2]\), defina \(f(s)=\sqrt{s+8q}+\sqrt{s-8p}\). Então \(\bar\eta_z=16(p+q)^2/f(z^2)^2\), e

\[
 -\left(\frac{1}{f(s)^2}\right)'
  =\frac{1}{\sqrt{s+8q}\sqrt{s-8p}\,f(s)^2}
  \in\left[\frac{1}{4s^2(1+\varepsilon)^2},
            \frac{1}{4s^2(1-\varepsilon)^2}\right].
\]

Integrando e usando \(y^2-x^2=8U\), obtemos

\[
 \frac8{R_*}\left(\frac{p+q}{2p(1+\varepsilon)}\right)^2
 \le I \le
 \frac8{R_*}\left(\frac{p+q}{2p(1-\varepsilon)}\right)^2 .
\]

Valem \(\varepsilon<3\sqrt L/B<1/(100L^2)\), \(n<4.2B\sqrt L\), \(M_y<4.001B^2\) e \(M_x/F_x<1.001\). As duas últimas comparações seguem de \(M_y=(2B+1)^2+4(q-p)\) e \(M_x^2-F_x^2=4n^2\). Como \(\eta_z>M_z/2\), temos também \(T_0^{-1}<4.81L/B^2<1/(100L^2)\). Nessas desigualdades basta avaliar as potências de \(L\) multiplicadas por \(e^{-L}\) ou \(e^{-2L}\) em \(L=31.4\), pois são decrescentes. A cota de Dusart dá \(q/p\le1+1/(25w^2)\). [Dusart, Corolário 5.5 da versão publicada](https://doi.org/10.1007/s11139-016-9839-4)

A proximidade das raízes, sem usar a integralidade de \(T_0\), dá \(\log(F_y/F_x)<1.075/L\). De fato, a derivada de \(\log F_z\) em \(M_z\) é \(M_z/F_z^2\), e \(M_z/F_z\le M_x/F_x<1.001\) ao integrar entre os dois centros. Logo, usando \(e^t-1\le t+t^2/(2(1-t))\) para \(0<t<1\), temos \(F_y/F_x-1<1.10/L\). Em um campo quadrático comum isso implica \(v_x>L/1.10\), pois \(v_y-v_x\) é inteiro positivo.

Da cota inferior para \(I\) e de \(R_*<2(1-1/L)\) segue \(H>I>4\), pois \((1-1/L)(1+1/(100L^2))^2<1\). Para a cota superior, ponha \(u=1/(100L^2)\). Temos \((1+2u)^2/(1-u)^3<1+10u\), e assim

\[
 H<4\left(1+\frac{\tfrac12\log L+.07}{L-.52}\right)
        \left(1+\frac{.1}{L^2}\right)
    <4+\frac{3\log L}{L}.
\]

A última margem usa \((\frac12\log L+.07)/(L-.52)<.54\log L/L\), válida para \(L>31.4\). Portanto

\[
 C_Tk(H-4)=C_T(v_y-v_x)-4C_Tk\in\mathbb Z_{>0},
 \qquad C_Tk>\frac{L}{3\log L}.
\]

Por outro lado, \(n>4p>4(.97)B\sqrt L\), e

\[
 k<\frac{T_0}{\sqrt d}
  <\frac{v_x M_x M_y}{F_x n^2}
  <\frac{1.001\cdot4.001}{16(.97)^2}\frac{v_x}{L}
  <.267\frac{v_x}{L}.
\]

Da primeira e da última cotas segue \(C_Tv_x>L^2/\log L\).

## A posição das valorações

Para cada primo \(\ell\mid n\), o denominador local de \(\gamma_z\) divide \(\ell^{v_\ell(n)}\), porque \(n\gamma_z=\eta_z\) é inteiro. Se \(\ell\nmid M_z\), seu traço tem valuação \(-v_\ell(n)\). Então \(\ell\) se decompõe no campo quadrático e as duas valorações de \(\gamma_z\) são \(\pm v_\ell(n)\). De fato, em um primo inerte ou ramificado uma norma unitária exige valuação zero, e, em um primo decomposto, as valorações opostas são determinadas pelo traço quando uma delas é negativa.

Suponha \(n=\ell^a b\), com \(a=v_\ell(n)\ge1\) e \(\ell\nmid M_xM_y\). Se as orientações em \(\ell\) concordam para \(x,y\), o quociente \(R\) é integral em \(\ell\) e \(C_R\mid b^2\). Se são opostas, \(T_0\) é integral em \(\ell\) e \(C_T\mid b^2\). Não é preciso supor primitividade nos demais primos, pois ambos os denominadores dividem \(n^2\). Em particular,

\[
                    b^2v_x\le L^2/\log L
\]

é incompatível com a coincidência dos campos. Na primeira orientação, teríamos \(C_R\le b^2\le L^2/\log L\), contra (1). Na segunda, teríamos \(C_Tv_x\le b^2v_x\), também contra (1). O caso \(p+q\) potência de dois tem \(b=1\) e satisfaz a condição de primitividade porque \(M_x,M_y\) são ímpares. Para uma base ímpar \(\ell\mid n\) com \((2p/\ell)=-1\), a mesma primitividade segue de \(M_z\equiv z^2-8p\bmod\ell\).

## Limite da via por frações contínuas e controles reais

Se os dois campos verticais são quadráticos distintos, o compositum tem quatro imersões locais independentes em todo primo \(\ell\mid n\) que é coprimo a \(M_xM_y\). Isso segue da decomposição de \(\ell\) nos dois campos e da base biquadrática. Com \(e=v_\ell(n)\), as valorações de cada uma das duas razões \(\gamma_y/\gamma_x\) e \(\gamma_x\gamma_y\) nessas imersões são \(2e,0,0,-2e\). Logo o denominador integral de cada razão tem valoração exatamente \(2e\). Isso vale sempre em \(2\), onde \(M_x,M_y\) são ímpares. Se \(\gcd(M_xM_y,n)=1\), os dois denominadores são exatamente \(n^2\), pois ambos dividem \(n^2\). Assim o quociente real próximo de um não fornece uma unidade no compositum dos campos distintos.

Para um único \(z\), se \(F_z=v_z\sqrt{d_z}\) com \(d_z>1\) livre de quadrados e \(\gcd(M_z,n)=1\), a fração \(M_z/v_z\) é reduzida. Mas

\[
 v_z^2\left|\frac{M_z}{v_z}-\sqrt{d_z}\right|
      =\frac{4n^2v_z}{M_z+F_z}>7 L v_z>1
\]

pelas cotas de \(n\) e \(M_y\). Assim a fração imediata nem sequer é um convergente regular. A hipótese de um campo quadrático comum é o que torna racionais os traços usados em (1). Ela não é consequência da igualdade tripla. Em \(Y=28\), com \(B=9,\ p=11,\ q=13\), os dois produtos dos radicandos são \(45\,073\) e \(126\,945\), de classes quadradas distintas, e os denominadores dos respectivos traços são \(48\) e \(16\).

O verificador usa as somas genuínas arquivadas e compara os produtos sem fatoração, por raiz quadrada inteira do seu produto. São 29 cortes distintos entre os vinte encontros inferiores e os dez superiores, contando o encontro \(28\) uma vez. Não há coincidência dos campos verticais nesses dados. Os controles verificam as identidades e os denominadores de um único centro, e não fornecem exemplo no ramo condicional de (1). [Verificador](check_vertical_fields.py) · [Catálogo inferior](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Catálogo superior](../../upper-level-audit/results.json)

~~~sh
python -B check_vertical_fields.py
~~~
