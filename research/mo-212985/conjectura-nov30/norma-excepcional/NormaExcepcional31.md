# Cofatores pequenos na norma excepcional 31

Considere um encontro genuíno \(Y=T(t)=C(B)=P(p)>28\), com \(p\) primo terminal. Escreva \(U=P(B)\), \(x=2t+1\), \(y=2B+1\) e \(L=\log B>31{,}4\). Tome um dos dois prefixos primos imediatamente vizinhos, \(S=Y+\sigma m\). No lado anterior, \(\sigma=-1\) e \(m=p\). No posterior, \(\sigma=1\) e \(m\) é o sucessor primo de \(p\). Ponha \(M=\log m\) e suponha que \((8S+1)(8(S+U)+1)\) seja quadrado. Na exceção \(V_0=31\) da fatoração do produto cruzado, escreva
\[
 8S+1=D u^2,\quad 8(S+U)+1=D v^2,\quad
 V=U/D=31g^2,\qquad \gcd(u,v)=1,\qquad R=31/16.
\]
O parâmetro \(g\) é \(\gcd(x,y)\). A razão \(R=(xv+yu)/[m|xv-yu|]\) vem dos fatores coprimos \(16,31\) no produto cruzado. A troca de lado muda o sinal de \(xv-yu\). [Origem da exceção](../norma-do-candidato/CofatorDaNorma.md)

**Nessa exceção, é impossível \(g=q^j k\) com \(q\) primo, \(j\ge0\) e \(1\le k\le8138\).** Em particular, nenhum \(g\) que seja potência de primo pode ocorrer. O certificado dá
\[
 63.94541350<\rho:=\frac{u^2}{8V}<63.94541396,\qquad
 65.449323814751<L<65.449324280044.
\]
O limite de cofator refere-se a uma condição necessária. A primeira razão coprima que passa pelo filtro com cofator 8139 ainda não fornece um encontro genuíno.

## A primeira faixa sem limite de altura

Ponha \(Z(s)=T(s)/P(s)\), \(k_0=32/31\), \(\delta=-(\sigma m+1/8)/U\) e \(c_s=\log s-Z(s)\). As cotas de Axler dão \(0.50<c_s<0.52\) em \(s=B,m\). As mesmas cotas nas massas dão \(Y>.48B^2\) e
\[
 .97B\sqrt L<p<1.04B\sqrt L.
\]
Para a margem superior, \(2Y/B^2<1-1/L\) e \(2P(p)/p^2>1/\log p\) implicam \(p/B<\sqrt{\log p}\). Daí \(\log p-L<\frac12\log\log p\) implica primeiro \(\log p<2L\) e depois \(\log p<1.07L\), pois \(\frac12\log(2L)<.07L\). Para a margem inferior, combine \(2Y/B^2>1-1.02/L\) com \(2P(p)/p^2<1.02/\log p\) e \(p>B\), que segue de \(P(B)<Y\). Com \(\sigma=1\), Bertrand dá \(m<2p<2.08B\sqrt L\), portanto \(M<1.08L\). Agora \(m^2<2P(m)M=2(Y+m)M<1.001B^2\cdot1.08L\). Nos dois sinais obtemos \(.97B\sqrt L<m<1.05B\sqrt L\). [Cotas nas somas genuínas](../../conjectura-nov29/reflexao-dos-primos/CaudaRefletida.md) · [Axler, teoremas 1.1 e 1.2](https://doi.org/10.5802/jtnb.1081)

As identidades exatas são
\[
 Z(B)=\rho+1+\delta,\qquad
 \frac{m^2}{B^2}=(Z(B)-1)\frac{Z(m)}{Z(B)}\frac{1+1/B}{1+1/m}\frac{P(m)}{Y}.
\]
Da expressão de \(R\) em termos de \(x,y,m,U\), temos
\[
 \frac{R}{2Z(B)/Z(m)}=(1+1/m)(1+1/(8Y))(1+1/(8T(B)))\frac{Y}{P(m)}
   \left(\frac{\sqrt{1+\sigma\,8m/x^2}+\sqrt{1+\sigma\,8m/y^2}}2\right)^2=1+\Theta.
\]
O produto dos três fatores iniciais está entre \(1\) e \(1+2/m\). O segundo e o terceiro são menores que \(1+1/B^2\) e \(m+1<B^2/3\). No lado anterior temos \(P(m)=Y\) e o quadrado está entre \(1-8m/x^2\) e \(1\). No lado posterior temos \(P(m)=Y+m\) e o quadrado está entre \(1\) e \(1+8m/x^2<1+m/Y\). Assim o produto do quadrado por \(Y/P(m)\) está entre \(1-m/Y\) e \(1\) nos dois lados. Como \(m/Y<3\sqrt L/B\), temos \(|\Theta|<3\sqrt L/B\) e
\[
 |\delta|<3L^{3/2}/B,\qquad Z(m)=k_0 Z(B)(1+\Theta),\qquad
 |Z(m)-k_0 Z(B)|<4L^{3/2}/B.
\]
A primeira cota usa \(U>B^2/(2L)\). Pelas duas identidades exatas, \(M-L\) difere de \(\frac12\log(k_0\rho)\) por menos que \(8\sqrt L/B\). De fato, o erro é limitado por \(|\delta|/\rho+|\Theta|+1/(2B)+m/(2Y)\), e \(\rho>L-2\) na faixa inicial. Subtraindo os logaritmos também pela identidade com \(c_B,c_m\), resulta
\[
 \left|f(\rho)\right|<0.020000001,\qquad
 f(\rho)=\frac{\rho+1}{31}-\frac12\log(k_0\rho).
\]
As parcelas com \(1/B\) totalizam menos que \(10^{-9}\) para \(L>31.4\), pois \(L^{3/2}e^{-L}\) e \(\sqrt L e^{-L}\) decrescem, \(e^{31.4}>10^{13}\) e \(31.4^{3/2}<180\). Como \(f\) cresce para \(\rho>29\), as avaliações certificadas em 63 e 65 garantem \(63<\rho<65\). Segue das identidades que \(64<L,M<70\) e que os erros \(|\delta|\), \(|Z(m)-k_0 Z(B)|\) e \(|M-L-\frac12\log(k_0\rho)|\) são menores que \(10^{-20}\).

## Envoltórias precisas da soma prima

Defina \(a_j=j!/2^j\), \(F(z)=\sum_{j=0}^{23}a_j/z^{j+1}\) e \(Z_0(z)=1/F(z)\). Para \(64\le z=\log s\le70\), o certificado prova \(|Z(s)-Z_0(z)|<2.65\cdot10^{-9}\). A estimativa vem de soma parcial a partir de \(A=e^{45}\), com \(\theta(s)-s\) majorado em módulo por \(\epsilon_j s\) desde \(e^j\), onde
\[
 (\epsilon_{45},\epsilon_{50},\epsilon_{60})=(1.11\cdot10^{-8},1.14\cdot10^{-9},1.24\cdot10^{-11}).
\]
[Broadbent et al., Tabela 14](https://arxiv.org/pdf/2002.11068#page=31)

Para verificar o erro, ponha \(w(s)=s/\log s\). A derivada de \(s^2 F(\log s)/2\) é \(w(s)-a_{24}s/(\log s)^{25}\). A diferença inicial entre a soma, o modelo e a parcela de fronteira de \(w(s)(\theta(s)-s)\) é menor que \(2A^2\). Após normalizar por \(2/s^2\), isso custa \(4e^{-2(z-45)}\). A truncagem custa \(2a_{24}/z^{25}\), pois a derivada de \(s^2/(\log s)^{25}\) é ao menos \(s/(\log s)^{25}\) acima de \(A\).

O termo de Chebyshev na fronteira superior custa \(2\epsilon_{60}/z\). No integral de erro, \(0<w'(s)<1/\log s\). Num segmento com extremos \(e^l,e^r\), a derivada de \(s^2/\log s\) é \((2-1/\log s)s/\log s\). Isso limita a contribuição normalizada desse segmento por \(2\epsilon_l e^{-2(z-r)}/((2-1/l)r)\), aplicado aos segmentos com \((l,r)=(45,50),(50,60),(60,z)\). Somam-se esses três termos aos anteriores para majorar \(|2P(s)/s^2-F(z)|\). Como ambas as quantidades são maiores que \(1/z\), ao inverter basta multiplicar o erro por \(z^2\). O fator adicional \(1+1/s\) de \(Z(s)\) custa menos que \(ze^{-z}\). Ao majorar todas essas parcelas em \([64,70]\) o programa obtém o erro anunciado.

Seja \(I\) a inversa de \(Z_0\) em \([64,70]\). O programa verifica \(0.999<Z_0'(z)<1.001\) comparando coeficientes em \(z^2(-F')-(zF)^2\) e dividindo por \((zF)^2\ge1\). A derivada de
\[
 f_0(\rho)=I(k_0(\rho+1))-I(\rho+1)-\tfrac12\log(k_0\rho)
\]
é positiva em \([63,65]\), pois \(k_0/1.001-1/0.999-1/126>0\). A diferença entre cada logaritmo genuíno e a respectiva inversa do modelo é limitada pelo erro em \(Z\) dividido por \(0.999\). Usando também os erros menores que \(10^{-20}\), resulta \(|f_0(\rho)|<5.4\cdot10^{-9}\). As avaliações com limites racionais dão \(f_0(63.94541350)<-5.6767\cdot10^{-9}\) e \(f_0(63.94541396)>5.5660\cdot10^{-9}\). Elas certificam a faixa declarada para \(\rho\). A faixa para \(L\) segue da mesma inversão.

## A enumeração inteira dos cofatores

Defina \(a=(v-u)/2\), \(b=(v+u)/2\). São positivos, coprimos e \(ab=62g^2\). O produto cruzado confirma que \(g\) é ímpar de maneira independente. De fato \(xv+yu=62mg\) pela razão \(R\) e \(|xv-yu|=32g\) pela identidade do produto. Assim \(xv,yu\) são ambos múltiplos de \(g\). Cada primo de \(g\) divide exatamente um de \(a,b\), logo é coprimo a \(uv\). Portanto \(g\mid x,y\), que são ímpares.

Distribuindo os primos entre os fatores coprimos, há \(c\in\{1,2,31,62\}\) e ímpares positivos \(a_0,b_0\) com
\[
 a=ca_0^2,\qquad b=(62/c)b_0^2,\qquad g=a_0 b_0,\qquad
 \frac{b_0}{a_0}=\frac{c}{\sqrt{62}}(\sqrt{\rho+1}+\sqrt\rho).
\]
Aqui \(\rho=(b-a)^2/(4ab)\). A última razão excede 1. Se \(g=q^j k\) com \(k\le8138\), a potência de \(q\) está inteira em um dos fatores \(a_0,b_0\), e o outro é no máximo \(k\). Em qualquer caso \(a_0\le8138\) porque \(a_0<b_0\). Para cada \(c,a_0\), o verificador enumera os ímpares \(b_0\) no intervalo obtido pela faixa de \(\rho\), com raízes quadradas arredondadas para fora. Confere \(\gcd(a,b)=1\) e a razão exata \((b-a)^2/(248a_0^2b_0^2)\).

| \(c\) | \(a_0\) | \(b_0\) | Menor cofator após retirar uma potência prima de \(g\) |
|---:|---:|---:|---:|
| 31 | 4401 | 278189 | 1.245.483 |
| 31 | 5285 | 334067 | 3.863.335 |
| 62 | 7697 | 973061 | 177.031 |

O menor cofator é \(a_0b_0\) dividido pela maior potência prima completa de qualquer dos dois fatores. A fatoração é verificada por divisão experimental. Incluindo \(a_0=8139\), o par adicional \((c,a_0,b_0)=(62,8139,1028939)\) tem menor cofator exatamente 8139. Isso delimita o alcance deste filtro.

Os logaritmos são verificados por redução a \([1,2]\) e pela série de \(2\operatorname{atanh}\) com resto geométrico. As exponenciais negativas são majoradas pelo inverso de somas de Taylor positivas. As raízes usam `isqrt` em uma grade racional. [Certificado em Python](check_exceptional_norm.py) · [Registro](controls.json)

~~~sh
python -B check_exceptional_norm.py --check controls.json
~~~
