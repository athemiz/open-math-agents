# Levantamentos simultâneos nos três centros

Seja $Y=T(t)=C(b)=P(p)$ uma coincidência positiva, com $p$ primo e
$b$ o último não primo. Ponha $U=P(b)$, $V=C(p)$ e
\[
a=2t+1,\quad c=2b+1,\quad w=2p+1,\quad n=(p+1)/2.
\]
Para uma segunda coincidência, $p$ é ímpar pela cobertura até
$b=36\cdot10^{12}$. Introduzimos
\[
G=\gcd(a,c),\qquad g=\gcd(a,c,w),\qquad
M=\gcd(w,a^2,c^2)=\gcd(w,g^2),\qquad q=w/M.
\]
O expoente de um primo ímpar $\ell$ em $M$ é
$m=\min(v_\ell(w),2v_\ell(a),2v_\ell(c))$. Portanto $M$ pode
incorporar potências estritamente superiores ao quadrado.
O máximo divisor comum $G$ é ímpar e $G^2\mid U$, pois
$8U=c^2-a^2$.

Defina $W_t=Y$ e $W_b=Y+U=T(b)$. Para $i=t,b$ ponha
\[
d_i=\gcd(W_i,n),\qquad k_i=n/d_i,\qquad
m_i=\frac{n+2W_i}{M d_i}.
\]
Esses números são inteiros positivos. De fato, com
$a_t=a,a_b=c$,
\[
4(n+2W_i)=w+a_i^2 .
\tag{1}
\]
Como $M\mid w,a_i^2$ é ímpar, $M\mid n+2W_i$. Temos
$\gcd(M,n)=1$ de $w=4n-1$, e $d_i\mid n+2W_i$.
Também
\[
\gcd(k_i,m_i)=\gcd(k_i,2),
\]
pois $M m_i=k_i+2W_i/d_i$, $\gcd(k_i,M)=1$ e
$\gcd(k_i,W_i/d_i)=1$.

Para localizar os dados de ordem superior, fixe $\ell\mid M$,
$e=v_\ell(w)$, $m=v_\ell(M)$ e $j_i=v_\ell(a_i)$. A
identidade (1) dá, após remover a potência comum,
\[
4(M/\ell^m)d_i m_i
\equiv \ell^{2j_i-m}(a_i/\ell^{j_i})^2\pmod{\ell^{e-m}}.
\tag{2}
\]
Se $e\ne2j_i$, então $v_\ell(m_i)=\min(e,2j_i)-m$.
Se $e=2j_i$, um fator de $\ell$ adicional exige que
$-w/\ell^e$ seja o quadrado de $a_i/\ell^{j_i}$ módulo $\ell$,
e fatores adicionais impõem a mesma condição nas potências
correspondentes. Se ambos os centros têm $j_i=j$, $e=2j$,
e ambas as formas têm $v_\ell(m_i)\ge r$, as duas raízes
unitárias são iguais ou opostas módulo $\ell^r$. O produto
$(a/\ell^j-c/\ell^j)(a/\ell^j+c/\ell^j)$ é zero módulo
$\ell^r$ e os dois fatores não podem ser ambos divisíveis
por $\ell$. Portanto $\ell^{j+r}$ divide $b-t$ ou $b+t+1$.

## Distância conjunta que limita os denominadores

Escreva
\[
s=Y/U,\quad \delta=V/Y-s,\quad
Z_t=T(p)/Y,\quad Z_b=T(p)/(Y+U),\qquad A_i=k_i/m_i.
\]
As duas razões $A_i=M n/(n+2W_i)$ verificam a identidade exata
\[
q(A_t-A_b)=
\frac{(1+1/(2p))(1+\delta/(1+s))}
     {(1+Z_t/(2p))(1+Z_b/(2p))}.
\tag{3}
\]
De fato, $A_i=(M/(2p))\,Z_i/(1+Z_i/(2p))$, pois $T(p)=pn$.
Além disso $Z_t-Z_b=Z_t/(1+s)=1+\delta/(1+s)$.

Em toda segunda coincidência as cotas explícitas de Axler usadas
no §24 e em PrimitiveCofactor.md dão $s>29$,
$p>b>\exp(s+1,50)$, $p>5b$ e
\[
 1<\delta,\qquad \delta<(13/25)\log s,\qquad
 \log b<s+38/25.
\]
O limite inferior para $\delta$ segue de
$|\delta-\log(p/b)|<0,02$ e $p>5b$. Essas desigualdades seguem
de $\log x-0,52<T(x)/P(x)<\log x-0,50$ na faixa aplicável.
A fonte analítica é Axler, teoremas 1.1 e 1.2,
https://numdam.org/item/10.5802/jtnb.1081.pdf.

Ponha $\epsilon=(13/25)\log(s)/(1+s)$. Então
\[
1<q(A_t-A_b)<1+\epsilon .
\tag{4}
\]
Para a cota superior, o denominador de (3) excede $1+1/(2p)$
porque $Z_t>1$. Para a inferior, $Z_t,Z_b<2(1+s)$, de modo
que o denominador é menor que $(1+(1+s)/p)^2$, que é
menor que $1+1/(1+s)$. Com efeito $p>3(1+s)^2$,
pois $\exp(s+1,50)>(2/3)s^3>12s^2>3(1+s)^2$ para $s>29$.
Agora $\delta>1$ basta. A função $\log s/(1+s)$ decresce
para $s\ge29$, e $\log29<27/8$, verificável somando até o
termo 9 da série exponencial em $27/8$. Logo
$\epsilon<117/2000$.

Para as duas frações reduzidas $A_i=\alpha_i/\beta_i$ use
\[
L=\mathrm{mmc}(\beta_t,\beta_b),\qquad R=L/\gcd(q,L).
\]
Escreva $A_t-A_b=N/L$, com $N$ inteiro positivo. Por (4), o
inteiro $qN-L$ é positivo, múltiplo de $\gcd(q,L)$ e menor
que $\epsilon L$. Portanto
\[
R>\frac{25(1+s)}{13\log s},\qquad
R\ge18,\qquad L>\frac q{1+\epsilon}.
\tag{5}
\]
Também a distância positiva de $L$ ao próximo múltiplo
estritamente maior de $q$ é menor que $\epsilon L$.
Se $q$ divide $L$, a restrição vale para $R=L/q$.
A mesma prova aceita o denominador reduzido da própria
diferença $A_t-A_b$ no lugar de $L$.

A cota (5) elimina em qualquer altura a família em que
$\beta_t,\beta_b$ dividem ambos $q$. Em particular,
$m_t=m_b=1$ é impossível numa segunda coincidência.
Mais geralmente a altura é efetiva para qualquer limite
sobre $R$,
\[
\log b<R\log(2R)+38/25.
\tag{6}
\]
Para verificá-la, $f(x)=(1+x)/\log x$ cresce em $[29,\infty)$.
Com $H=R\log(2R)>29$, temos
$\log H=\log(2R)+\log(\log(2R)/2)<(3/2)\log(2R)$,
pela desigualdade $\log y\le y-1$.
Portanto $f(H)>(2/3)R>(13/25)R$ e (5) força $s<H$.

## Cancelamento simultâneo de fatores de p+1

Seja $d_0=\gcd(Y,U,n)=\gcd(d_t,d_b)$ e
$k_0=n/d_0=\mathrm{mmc}(k_t,k_b)$. Como $G^2\mid U$ e
$\gcd(G,Y)=1$ de $8Y+1=a^2$, temos $G^2 d_0\mid U$.
Segue a cota
\[
 k_0\ge G^2 s Z_t/p,\qquad
 q k_0\ge (2p+1)s Z_t/p>2s(s+1).
\tag{7}
\]
Na segunda desigualdade usamos $M\le G^2$.
Isso limita a altura por
$\log b<\sqrt{q k_0/2}+38/25$. A condição $q=1$
quer dizer que $2p+1$ divide os dois quadrados
$a^2,c^2$. Nesse caso (7) exclui toda segunda coincidência
com $k_t,k_b\le42$, pois o máximo mmc de dois inteiros
distintos até 42 é no máximo $42\cdot41=1722$ e
$2s(s+1)>1740$. Se $k_t=k_b$, o valor comum deve
ultrapassar 1740.

Individualmente, $m_i\ge1$ dá
\[
q k_i\ge\frac{(2p+1)Z_i}{2p+Z_i}>s-1
\]
para $i=t,b$. Para a última desigualdade,
$Z_t,Z_b>s$, e $p>s^2$ dá
$(2p+1)s/(2p+s)>s-1$. Logo
$\log b<qk_i+63/25$. Em particular, nenhum dos dois
prefixos pode ser divisível por $n$ se $q\le28$.

## Um candidato real que passa módulo 9 e falha acima

Para um primo $p$ arbitrário, sejam $t,b$ os primeiros
cortes usuais e ponha $u=T(t)-Y$, $v=C(b)-Y$, com $Y=P(p)$,
$U=P(b)$. Então (1) vale com os corretores $-8u$ e $-8v$,
respectivamente. Como $M$ é ímpar, as duas divisibilidades
necessárias para definir os $m_i$ equivalem a $M\mid u$
e $M\mid v$. Em particular, se $M>b$, ambas equivalem
ao acerto exato. A cota nos levantamentos não é apenas
a exigência de divisibilidade, pois (5) e (7) restringem
os próprios quocientes quando há divisibilidade.

No exemplo real $p=7\,655\,107$, temos
\[
(t,b)=(1\,954\,750,2\,028\,514),\qquad
(Y,U)=(1\,910\,524\,314\,601,\ 146\,910\,055\,626).
\]
As três valorações em 3 de $a,c,w$ são $2,2,5$, de modo que
$M=81$. Os excessos são $444\,024$ e $1\,168\,128$, com
valorações 2 e 3. Ambos passam módulo 9. O primeiro falha
módulo 27, e o segundo falha módulo 81. Os valores de $P(p)$,
$P(b)$ e $P(b-1)$ foram confirmados por Deléglise–Rivat e
Lagarias–Miller–Odlyzko. O exemplo está dentro da faixa
já certificada, e foi usado apenas para comparar as
condições em diferentes potências.

Em 28, $M=1,q=23$, $(k_t,m_t)=(3,31)$ e
$(k_b,m_b)=(2,32)$. A identidade (3) dá $391/496<1$.
A desigualdade (4) começa nas segundas coincidências.

Os §§41 e 165 tratam divisores em $U,V$. O §155 estuda
$\gcd(Y,U)$ e sua interseção com $p+1$. O §159 usa a
equação de Lucas para certos denominadores de $Y/U$.
Os §§174–182 dão cobertura, geometria e testes de
resíduos. A diferença em (3) envolve dois
levantamentos dos centros e o fator residual $q$ do
centro terminal. Ela não usa o denominador reduzido de
$Y/U$ nem presume distribuição modular dos prefixos.
