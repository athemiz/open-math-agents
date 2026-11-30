# Os dois vizinhos não podem ter cofatores reduzidos que sejam potências primas

Considere um possível encontro \(Y=T(t)=C(B)=P(p)>28\) e o primo \(q\) imediatamente posterior a \(p\). Os prefixos vizinhos têm massas \(S_-=Y-p\) e \(S_+=Y+q\). Escreva \(H(S)=(8S+1)(8(S+U)+1)\), com \(U=P(B)\), e use \(x=2t+1,\ y=2B+1,\ g=\gcd(x,y),\ L=\log B\). Para cada vizinho com \(H(S)\) quadrado, defina \(D=\gcd(8S+1,U)\) e \(V_0=U/(Dg^2)\).

Se os dois produtos são quadrados, os dois \(V_0\) são distintos, e pelo menos um tem dois divisores primos distintos. Há também uma cota que cresce com o primo terminal. Para \(d=q-p\),

\[
  \max(V_{0,-},V_{0,+})>
       \frac{29p}{256(4d+12L)} .
\]

Essas conclusões valem sem supor que o salto \(d\) seja pequeno. A seguir, todos os \(V_0\) e fatores pertencem às somas primas genuínas. [Resultado para o prefixo anterior](CofatorDaNorma.md)

## O fator do primo seguinte

No vizinho posterior, \(S=P(q)=Y+q\). Quando \(H(S)\) é quadrado, escreva \(8S+1=Du^2,\ 8(S+U)+1=Dv^2\) com \(u,v\) ímpares coprimos. Desta vez \(x^2-Du^2=y^2-Dv^2=-8q\). A diferença positiva é \(yu-xv\). Temos \((yu-xv)(xv+yu)=64q(U/D)\) e \(0<yu-xv<q\) pela mesma racionalização do caso anterior, pois os radicandos são ainda maiores. Assim \(q\mid xv+yu\), e os mesmos argumentos de coprimalidade fornecem \(A=|xv-yu|/(2g),\ K=(xv+yu)/(2qg)\), coprimos de paridades opostas, com \(AK=16V_0\).

Valem \(5B<q<1.05B\sqrt L\). Com efeito, \(q>p>5B\) e \(q<2p\) por Bertrand. Para a cota mais fina, a igualdade \(P(q)=Y+q\) dá \(q^2<(B(B+1)+2q)\log q\). Usando primeiro \(q<2.1B\sqrt L\) obtém-se \(\log q<1.08L\) e o coeficiente do lado direito fica abaixo de \(1.05^2 B^2L\). [Estimativas dos índices vizinhos](../../conjectura-nov29/classes-nos-vizinhos/README.md)

Defina \(R_{*,r}=x^2y^2/(16r^2U)\), para \(r=p,q\), e \(R_\pm=K_\pm/A_\pm\). No lado positivo

\[
 R_{*,q}<R_+\le (1+8q/x^2)R_{*,q}.
\]

Na expressão de \(R_{*,q}\) em termos de \(2Z(B)/Z(q)\), aparece um fator adicional \(Y/(Y+q)\), pois \(P(q)=Y+q\). Como \(8q/x^2<q/Y\), as duas correções juntas ficam entre \(1-q/Y\) e 1. Aqui \(q/Y<3\sqrt L/B\). Portanto a mesma demonstração dá \(29/16<R_+<2\), com \(R_+>31/16\) a partir de \(L=128\). A classificação do único valor \(V_0=31\) vale igualmente nos dois lados. [O caso excepcional nos dois vizinhos](../norma-excepcional/NormaExcepcional31.md)

## Separação entre as duas razões

Os quatro discriminantes nos dois vizinhos não podem ter a mesma parte livre de quadrados \(s\). Para ver isso, considere

\[
 F(z)=\big(\sqrt{y^2+8z}-\sqrt{x^2+8z}\big)/\sqrt s,\qquad -p\le z\le q .
\]

A função é estritamente decrescente. Como cada raiz sem a normalização supera \(1.95B\), e \(y^2-x^2=8U<4.24B^2/L\), sua derivada tem módulo

\[
 \frac{32U}{\sqrt s\,\sqrt{y^2+8z}\sqrt{x^2+8z}
               (\sqrt{y^2+8z}+\sqrt{x^2+8z})}
 <\frac{1.15}{BL\sqrt s}.
\]

Assim \(0<F(-p)-F(q)<2.42/\sqrt{Ls}<1\). Uma classe comum nos quatro discriminantes tornaria ambos os valores de \(F\) inteiros. Em particular \(D_-\ne D_+\), pois \(\operatorname{sf}(D_i)\) é a classe do respectivo par. Como \(U,g\) são os mesmos, os dois \(V_0\) diferem. O único valor permitido para um \(V_0\) potência de primo é 31, logo os dois não podem pertencer a essa família. O valor 1 também está excluído pela classificação.

Se as razões fossem iguais, a unicidade de uma fração em termos primos entre si daria \(A_-=A_+,\ K_-=K_+\) e, pelo produto \(AK=16V_0\), o mesmo \(V_0\) em ambos os lados. Segue

\[
 \frac1{A_-A_+}\le |R_--R_+|
   <\frac{4d+12L}{p}.
\]

Para a cota superior use \(R_{*,p}<2,\ R_{*,q}=R_{*,p}(p/q)^2\), cuja diferença é menor que \(4d/p\). A soma dos dois erros das raízes é no máximo \(8(pR_{*,p}+qR_{*,q})/x^2<32p/x^2\), pois \(qR_{*,q}\le pR_{*,p}\). Por \(p<1.05B\sqrt L\) e \(x>1.96B\), esse último valor é menor que \(12L/p\). Finalmente \(V_{0,i}=A_i^2 R_i/16>29 A_i^2/256\), o que dá a cota anunciada.

## Uma restrição entre os vizinhos mesmo com produtos não quadrados

A classe de um inteiro é sua parte livre de quadrados. Nos dois índices vizinhos, mesmo quando \(H(S_\pm)\) não são quadrados, o par ordenado das classes de \(8S+1\) e \(8(S+U)+1\) tem de mudar em pelo menos uma coordenada. As duas coordenadas podem ter classes diferentes entre si. Para comparação, o resultado anterior sobre coincidências de pares de classes trata deslocamentos internos a um único salto primo. Aqui a distância entre os prefixos é \(p+q\), maior que um salto. [Colisões dentro de um salto](../../lower-class-collision/LowerShiftSquareclasses.md)

Suponha repetição nas duas coordenadas. Para \(z=x^2,y^2\), os dois inteiros \(z-8p,z+8q\) então têm a mesma classe \(s_z\). A diferença positiva das duas raízes, dividida por \(2\sqrt{s_z}\), é inteira porque os dois coeficientes das raízes são ímpares. Logo, escrevendo \(f(z)=\sqrt{z+8q}+\sqrt{z-8p}\), a diferença

\[
 I=16(p+q)^2\big(f(x^2)^{-2}-f(y^2)^{-2}\big)
\]

é inteira. De fato, cada termo é o quadrado de metade da diferença das raízes, isto é, \(s_z\) vezes um quadrado inteiro. Ponha \(\varepsilon=8q/x^2<3\sqrt L/B<1/(10L)\). A derivada de \(-1/f(z)^2\) é \(1/(\sqrt{z+8q}\sqrt{z-8p}\,f(z)^2)\), entre \(1/[4z^2(1+\varepsilon)^2]\) e \(1/[4z^2(1-\varepsilon)^2]\). A integração resulta em

\[
 \frac8{R_{*,p}}\left(\frac{p+q}{2p(1+\varepsilon)}\right)^2
 \le I\le
 \frac8{R_{*,p}}\left(\frac{p+q}{2p(1-\varepsilon)}\right)^2 .
\]

Aqui \(R_{*,p}<2(1-1/L)\). Com efeito, a expressão exata anterior o majora por \(2(L-.50)(1+3/B)/(L+\log5-.52)\), que é menor que a cota proposta para \(L>31.4\). Como \((1-1/L)(1+1/(10L))^2<1\), segue \(I>4\).

Por outro lado \(q\le1.01p\). Se não houvesse primo desde \(p+1\) até \(n=\lfloor1.01p\rfloor\), teríamos \(Z(n)/Z(p)=T(n)/T(p)>1.019\). As cotas de soma prima dão \(Z(n)/Z(p)<(\log p+.01-.50)/(\log p-.52)<1.001\), uma contradição. Usando \(R_{*,p}>29/16\) e \(\varepsilon<1/310\), a cota superior de \(I\) é menor que 5. Não há inteiro em \((4,5)\).

Essas restrições ainda permitem que os dois produtos sejam não quadrados e que as classes dos dois vizinhos mudem. Esse caso segue aberto.
