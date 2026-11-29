# Fatores para restos triangulares maiores

Em um encontro triplo genuíno \(Y=T(t)=C(b)=P(p)\), defina \(U=P(b)\), \(S=P(p)-P(b)\), \(h=b-t\), \(J=b+t+1\), \(g=\gcd(h,J)\) e escreva \(Y=kU+A\) com \(0\le A<U\). Suponha que \(A\) é triangular e ponha \(\delta=\sqrt{8A+1}/g\). A raiz é um inteiro divisível por \(g\), como mostra a identidade abaixo. O caso \(\delta=1\) é o ramo de Lucas anterior. A nova cota vale para \(\delta\) arbitrário. [Cota no ramo \(\delta=1\)](FatoresEntreCortes.md)

Em qualquer eventual segundo encontro que satisfaz essas hipóteses, escreva \(w=\log b\) e \(n=4k+2\). Todo divisor primo de qualquer um de \(U\), \(P(p)-A\), \(S-A\) é no máximo

\[
 \max\!\left(g,\ k,\ 2\sqrt{(n+2)\delta J/g}\right). \tag{1}
\]

Em particular, se \(\delta\le gb/(40w)\), nenhum primo de \((t,b]\) ou de \((b,p]\) divide qualquer um desses três valores. A hipótese sobre \(\delta\) vale automaticamente se \(g^2\ge120\sqrt w\). Para \(\delta\le gb/(128w^3)\), a conclusão mais forte é que todos os fatores primos são no máximo \(h\). A prova vale para um encontro individual.

## Descida e fatoração de cada paridade

Como \(2U=hJ\), temos \(8Y+1=(J-h)^2\) e \(g^2\mid U\). A igualdade \(Y=kU+A\) fornece \(g^2\mid8A+1\), e a hipótese quadrada dá \(\delta\in\mathbb Z_{>0}\). As coordenadas primitivas satisfazem

\[
 (h/g)^2+(J/g)^2-\delta^2=n(h/g)(J/g).
\]

Enquanto \(\delta<x<y\) nessa equação, o inteiro \(nx-y=(x^2-\delta^2)/y\) está entre zero e \(x\). Assim a descida chega a um par \(x,y\) com \(1\le x\le\delta\), \(y>x\), e \(y(y-nx)=\delta^2-x^2\ge0\). A fórmula quadrática dá \(nx\le y\le nx+\delta\le(n+1)\delta\). Para recuperar as coordenadas originais, inicie \(a_0=x,\ a_1=y\) e use \(a_{j+1}=n a_j-a_{j-1}\). Para algum \(m\ge0\) temos \((h/g,J/g)=(a_m,a_{m+1})\). [Descida com resto assinado](../../excesso-zero-nov29/restos-finitos/RestosAteMil.md)

Defina \(D=n^2-4\) e \(b_i=2a_{i+1}-na_i\) para \(i=0,1\). O invariante da recorrência dá \(b_i^2-Da_i^2=4\delta^2\). Ambos os \(b_i\) são positivos, pois \(b_0=2y-nx\) e \(b_1=ny-2x\). Portanto \(b_i>2\delta\).

Use as sequências \(F_0=0,\ F_1=1\) e \(L_0=2,\ L_1=n\), com a recorrência \(Z_{r+1}=nZ_r-Z_{r-1}\) em ambas. Para todo \(r\ge0\), a multiplicação na extensão quadrática dá \(F_{2r}=F_r L_r\), \(L_{2r}=L_r^2-2\) e \(DF_r^2=L_r^2-4\). Também \(2a_{i+r}=a_i L_r+b_i F_r\), pela recorrência e os dois valores iniciais. Juntando essas identidades,

\[
 4a_i a_{i+2r}
 =\left(a_i L_r+(b_i-2\delta)F_r\right)
  \left(a_i L_r+(b_i+2\delta)F_r\right). \tag{2}
\]

Os dois fatores são inteiros positivos. A razão do maior para o menor é no máximo \(1+4\delta/((n-1)a_i)\), pois \(L_r>(n-1)F_r\) para \(r\ge1\), e para \(r=0\) são iguais. Logo o quadrado do maior fator em (2) é no máximo

\[
 4\left(a_i+\frac{4\delta}{n-1}\right)a_{i+2r}
 \le 4(n+2)\delta\,a_{i+2r},
\]

onde se usa \(a_0,a_1\le(n+1)\delta\) e \(n\ge6\). Qualquer primo de \(a_{i+2r}\) divide o produto em (2), portanto é no máximo o maior fator. Escolher \(i=0\) ou \(1\) conforme a paridade limita todos os fatores primos de \(a_m\) e \(a_{m+1}\) por \(2\sqrt{(n+2)\delta J/g}\). Os outros fatores de \(U=g^2a_m a_{m+1}/2\) vêm de \(g\). As duas somas ajustadas são \(P(p)-A=kU\) e \(S-A=(k-1)U\), o que demonstra (1). A cota é para primos. Os dois fatores em (2) podem ter divisores comuns.

## Limites nos cortes genuínos

Para um segundo encontro, a cobertura e as cotas para \(z=T(b)/U\) dão \(w>31.2\), \(w-0.52<z<w-0.50\), \(b/(2w)<h<(b+1)/30\) e \(p>b\). Como \(0\le A/U<1\), segue que \(k=z-1-A/U\ge29\) e \(n+2=4(z-A/U)<4w\). Temos \(g\le h<t\), \(k<w<t\), \(J\le2b\) e \(t>9b/10\). Portanto

\[
 4(n+2)\delta J/g < 32 w\delta b/g .
\]

Se \(\delta\le gb/(40w)\), o último limite é no máximo \(4b^2/5<t^2\). Se \(\delta\le gb/(128w^3)\), ele é no máximo \(b^2/(4w^2)<h^2\), e também \(k<w<h\). Para a condição automática, \(8A+1<8U=4b(b+1)/z<9b^2/w\). Então \(\delta<3b/(g\sqrt w)\), que é no máximo \(gb/(40w)\) quando \(g^2\ge120\sqrt w\). [Cotas recíprocas e inferiores](../../excesso-zero-nov29/divisores-entre-somas/SharedPrimeFactors.md) · [Axler, teoremas 1.1 e 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf) · [Cobertura](../novo-fronte/README.md)

O fator no intervalo é obrigatório se \(U\) for semiprimo, com dois fatores primos contados com multiplicidade. De fato, \(2U=hJ\) tem três fatores primos contados com multiplicidade, e \(h,J>2\) têm paridades opostas. Assim o fator ímpar é primo e o par é o dobro de um primo. Se \(J\) é par, seu primo \(J/2\) está em \((t,b]\). Se \(J\) é ímpar, o primo \(J\) está em \((b,p]\), pois \(J\le2b<p\). **Não há segundo encontro com \(U\) semiprimo, resto canônico triangular e \(\delta\le gb/(40w)\)**, já que essa desigualdade exclui ambos os primos possíveis de \(U\). [Separação \(p>5b\)](../../PrimitiveCofactor.md)

## Um modelo fora das classes de resto pequeno

Com \(k=75\), \(n=302\), \(g=1\) e \(\delta=5699\), inicie a recorrência em \(a_0=1,\ a_1=5852\). Seu invariante é \(5699^2\). O par \((h,J)=(a_{12},a_{13})\) dá

\[
 b=1689431985436999166309233734762238,\qquad
 t=1678280497328958950977208359126425.
\]

Para \(U_*=hJ/2\) temos \(T(t)=75U_*+4\,059\,825\), cujo resto é \(T(2849)\) e excede tanto \(5\,000\) quanto \(k/2\). Também \(76.505<\log b<76.515\) e \(76<T(b)/U_*<76.001\), que satisfazem as duas cotas recíprocas juntas. O modelo satisfaz ambas as condições sobre \(\delta\). Ele verifica as identidades e a diferença entre os regimes aritméticos, usando \(U_*\) como valor imposto pela recorrência. O catálogo dos 20 encontros inferiores positivos com \(b>1\) até \(36\cdot10^{12}\) não contém resto canônico triangular. A aplicação a uma segunda coincidência genuína continua condicionada ao resto e aos fatores dos seus prefixos. [Catálogo inferior](../../cobertura_36t.json)

O verificador testa 3.120 identidades de fatoração, certifica as desigualdades do modelo com racionais exatos e confere os restos no catálogo. A partir deste diretório, execute `node check_triangular_remainders.js`. É possível passar o caminho do catálogo como primeiro argumento. [Verificador inteiro](check_triangular_remainders.js)
