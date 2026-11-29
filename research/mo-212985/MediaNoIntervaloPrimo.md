# A média e os primos extremos de um acerto isolado

Sejam \(T(x)=x(x+1)/2\), \(P(x)=\sum_{q\le x}q\) sobre primos e
\(C(x)=T(x)-P(x)\). Em uma igualdade \(Y=P(p)=C(B)=T(t)\), tomamos \(p\)
primo e \(B\) como o menor índice com \(C(B)\ge Y\). Defina
\[
r=\min\{q>B:q\text{ primo}\},\quad m=\pi(p)-\pi(B),\quad
S=P(p)-P(B),\quad \mu=S/m,\quad M=(p+r)/2,\quad K=mM-S.
\]
Para todo eventual segundo acerto, seja \(w=\log B\) e \(L=\log p\).
As cotas efetivas abaixo dão \(m<r<p\),
\[
p/2<\mu<M,\qquad 0<K/m<\frac{4p}{5w},\qquad 0<S,K<B^2.
\tag{1}
\]
Cada um de \(S,K\) admite no máximo um divisor primo no intervalo real
\((B,p]\), e o expoente desse divisor é um. A condição conjunta nas pontas é
\[
\boxed{\gcd(pr,SK)\in\{1,p,r\}.}
\tag{2}
\]
À exceção de \(28\), ela exclui a subfamília na qual ambas as pontas primas
aparecem entre os divisores da soma ou da sua diferença para o ponto médio.

## Aritmética exata da média

Escreva \(g=\gcd(S,m)\), \(A=S/g\), \(d=m/g\), \(k=K/g\). Então
\[
\mu=\frac A d,\qquad M-\mu=\frac k d,\qquad k=dM-A,\qquad
\gcd(k,d)=1,\qquad \gcd(A,k)=\gcd(A,M).
\tag{3}
\]
O ponto médio \(M\) é inteiro porque os extremos são primos ímpares. Com
\(v=\lfloor\mu\rfloor\), o resto \(R=S-mv\) pertence a \([0,m)\), tem
\(\gcd(R,m)=g\), e \(K=m(M-v)-R\). Em particular, \(R=0\) equivale a
\(d=1\). Nenhum primo do intervalo divide \(m\), de modo que cada teste de
divisibilidade por um desses primos pode usar \(S,K\) ou \(A,k\).

Se \(p\mid S\) e \(r\mid K\), então \(p\) e \(r\) dividem \(2S-mp=mr-2K\).
Por (1), \(0<2S-mp<mr<pr\), impossível. Se \(r\mid S\) e \(p\mid K\), a mesma
comparação usa \(2S-mr=mp-2K\), entre 0 e \(mp<pr\). As outras duas maneiras
de ambas as pontas dividirem \(SK\) exigiriam \(pr\mid S\) ou \(pr\mid K\),
excluídas por (1). Além disso, cada ponta é coprima a \(M\), portanto (3)
impede que uma mesma ponta divida tanto \(S\) como \(K\). Para qualquer primo
interior \(q\), se ele divide ambos então \(q\mid M\).

O teorema Lean `endpoint_product_not_dvd` prova (2) na forma
\(pr\nmid SK\) a partir de \(r<p\), \(m<r\), \(0<K\), \(mp<2S\) e
\(2K+2S=m(p+r)\). As cotas analíticas são demonstradas abaixo.
[Núcleo aritmético](PrimosExtremosDaMedia.lean)

As duas diferenças positivas \(X=2A-pd\) e \(Z=2k\) dão outra formulação
\[
X+Z=rd,\qquad
\gcd(X,Z)=\gcd(2,d)\begin{cases} r,& r\mid K,\\1,& r\nmid K.\end{cases}
\tag{4}
\]
De fato \(\gcd(X,d)=\gcd(2,d)\), e \(r\nmid d\). Para um primo \(q\) do
intervalo que divida \(K\), a desigualdade \(q\le k=d(M-\mu)\) exige
\[
d>\frac{5wq}{4p}.
\]
Assim, \(p\mid K\) exige \(d>5w/4\) e \(r\mid K\) exige
\(d>\frac{25}{21}\sqrt w\), pela cota de \(p\) abaixo. No caso \(p\mid S\),
temos \(p\mid X\), logo \(d>p/r\) pela desigualdade \(0<X<rd\).

As duas pontas também são coprimas a \(Y\) e a \(P(B)\) em todo eventual
segundo acerto. Para \(Y=T(t)\), basta que \(p,r>t+1\). Para \(P(B)\), use
\(2P(B)=(B-t)(B+t+1)\) e \(t>B/2\), que segue de \(T(t)=C(B)>T(B)/2\).
O primeiro fator é menor que \(r\), enquanto \(r<B+t+1<2r\) e \(p>B+t+1\).
Aqui o limite superior para \(r-B\) da próxima seção justifica a primeira
desigualdade estrita para \(B+t+1\).

## Cotas efetivas e posição na lista de primos

A cobertura até \(36\cdot 10^{12}\) e os limites anteriores para somas de
primos dão \(w>31\) e \(5B<p<(21/20)B\sqrt w\) para um segundo acerto.
Para \(x\in[B,p]\) use \(|\vartheta(x)-x|< (3/20)x/(\log x)^3\), logo
\(|\vartheta(x)-x|<\varepsilon=(3/20)p/L^3\), pois
\(x/(\log x)^3\) é crescente. [Cobertura](ContinuousCoverage.md) ·
[Limite superior de \(p\)](AnteriorCofactors.md) ·
[Limite inferior de \(p\)](PrimitiveCofactor.md) ·
[Axler, Teorema 1](https://math.colgate.edu/~integers/s52/s52.pdf)

Com \(M_0=(p+B)/2\) e \(F(x)=(M_0-x)/\log x\), a soma \(mM_0-S\)
é \(\int_B^p F(x)\,d\vartheta(x)\). A variação total de \(F\) é
\(F(B)-F(p)\), pois \(F'(x)=-(x(\log x-1)+M_0)/(x\log^2x)<0\).
A integração por partes limita o erro de substituição de \(d\vartheta(x)\)
por \(dx\) por \(2\varepsilon(F(B)-F(p))\le 2\varepsilon p/w\).
Escrevendo \(a=(p-B)/2\), o integral principal vale
\[
\int_0^a u\left(\frac1{\log(M_0-u)}-\frac1{\log(M_0+u)}\right)du
\ \,\ge\,\ \frac{(p-B)^3}{12pL^2}.
\]
A cota segue de \(1/(x\log^2x)\ge1/(pL^2)\) para \(x\in[B,p]\).
Para cima, subtraia \((M_0-x)/L\) do integrando, cuja integral é zero.
A parte acima de \(M_0\) então só diminui o integral. Como
\(1/\log x-1/L\le \log(p/x)/(wL)\) e
\(\int_0^p\log(p/x)dx=p\), o integral é menor que
\(M_0p/(wL)<0.6p^2/(wL)\). Usando \(p>5B\), \(w,L>31\) e os dois erros,
\[
0<mM_0-S<\frac{0.61p^2}{wL}.
\]
A soma dos logaritmos das parcelas também dá
\[
\frac{0.79p}L<m<\frac{1.01p}w< B.
\]
De fato \(mL\ge\vartheta(p)-\vartheta(B)\ge p-B-2\varepsilon>0.79p\),
enquanto \(mw\le\vartheta(p)<1.01p\). A última desigualdade usa
\(p<(21/20)B\sqrt w\). Para \(y=B(1+w^{-2})<p\),
\(\vartheta(y)-\vartheta(B)>(y-B)-(3/20)(y+B)/w^3>0\), logo \(r\le y<p\).
Consequentemente
\[
0<M_0-\mu<0.78p/w<B/2,\qquad
0<M-\mu<0.78p/w+B/(2w^2)<4p/(5w).
\]
Por fim \(K< (1.01)(0.8)p^2/w^2<B^2\) e \(S<T(B)<B^2\). Isso prova (1).

A média também fica efetivamente acima da posição central dos primos. Se
\(\#\{q\in(B,p]:q\le\mu\}=n_\mu\), vale
\[
n_\mu-m/2>p/(50L^2).
\tag{5}
\]
Para ver isso, denote \(F_c(x)=\int_B^x du/\log u\), \(m_c=F_c(p)\), e
use a distribuição contínua em \([B,p]\) de densidade \(1/(m_c\log x)\).
Sua função quantil \(Q\) satisfaz
\(Q''(s)=m_c^2\log(Q(s))/Q(s)\ge m_c^2 L/p\). Integrar a cota quadrática
de \(Q\) em torno de \(s=1/2\) dá
\(\mu_c-Q(1/2)\ge m_c^2 L/(24p)>(2/75)p/L\), onde \(\mu_c\) é a média
contínua, e \(m_c\ge(p-B)/L\) foi usado. A função
\(f(x)=(x-\mu_c)/\log x\) tem derivada positiva e
\(f(p)-f(B)\le p/w\). Aplicando a mesma integração por partes a \(f\),
obtemos \(|\mu-\mu_c|\le 2\varepsilon p/(wm)<(0.3/0.79)p/(wL^2)\).
Portanto \(\mu-Q(1/2)>p/(40L)\) e \(F_c(\mu)-m_c/2>p/(40L^2)\).
Aplicada a \(1/\log x\) em \([B,x]\), a integração por partes dá
\(|\pi(x)-\pi(B)-F_c(x)|\le 2\varepsilon/w\). O erro para
\(n_\mu-m/2\) é no máximo \(3\varepsilon/w\), provando (5). O limite
\(p/(50L^2)>1\) nesta faixa segue de \(p=e^L>L^4/24\) e \(L>31\).
Assim a média fica acima até do primo mediano superior e os primos do
bloco jamais são simétricos em torno da média nessa faixa.

Mais precisamente, dos \(n_\mu\) primos \(q\le\mu\) do bloco, cada reflexão
\(p+r-q\) está no bloco acima de \(M\), e as imagens são distintas. No máximo
\(m-n_\mu\) delas são primas. Logo há mais de \(p/(25L^2)\) reflexões
compostas por (5). O piso computacional dá \(p>201\cdot10^{12}\).
Como \(x/(\log x)^2\) é crescente e \(\log(201\cdot10^{12})<33\), o número
supera \(201\cdot10^{12}/(25\cdot33^2)>7.38\cdot10^9\).
Um teste aritmético complementar usa fatores de \(S,K\) em todo o bloco.
[Rigidez das representações](RigidezDaRepresentacaoDaMedia.md)

## Escala assintótica

Ao longo de possíveis acertos em alturas crescentes, \(P(p)=C(B)\) e o
teorema dos números primos dão \(u=B/p\sim L^{-1/2}\). Nas integrais para
contagem e soma dos primos, ponha \(x=ps\) e expanda
\(1/(L+\log s)=1/L-(\log s)/L^2+O((\log s)^2/L^3)\) para \(u\le s\le1\).
O erro do teorema dos números primos é desprezível nessa escala. Usando
\(\int_0^1\log s\,ds=-1\) e \(\int_0^1 s\log s\,ds=-1/4\), obtemos
\[
m=\frac pL\left(1-u+\frac{1+o(1)}L\right),\qquad
S=\frac{p^2}L\left(\frac{1-u^2}{2}+\frac{1/4+o(1)}L\right).
\]
Ao dividir, \(\mu=(p+B)/2-(1/4+o(1))p/L\). Como \(r-B\le B/w^2=o(p/L)\),
segue \(M-\mu\sim p/(4L)\). Em particular, \(p\mid K\) força
\(d\ge(4-o(1))L\), \(r\mid K\) força \(d\ge(4-o(1))\sqrt L\), e
\(p\mid S\) força \(d\ge(1-o(1))\sqrt L\).

Para a contagem até a média, a mesma expansão com limite superior
\(\mu/p\to1/2\) usa \(\int_0^{1/2}\log s\,ds=-(1+\log 2)/2\).
O termo uniforme \(1-u\) cancela ao subtrair \(m/2\), dando
\[
n_\mu-m/2=\left(\frac{\log 2}2-\frac14+o(1)\right)\frac p{L^2}.
\]
[Axler, equações (1.2) e (1.3)](https://numdam.org/item/10.5802/jtnb.1081.pdf)

## Controles reais e limite do critério

Nos treze pares verificados \(P(p)=C(B)\), há um bloco vazio para \(Y=5\).
Para \(28\), as duas pontas coincidem em \(p=r=11\), com \(m=d=1\),
\(S=11\) e \(K=0\). Cada um dos outros onze pares tem \(\gcd(pr,SK)=1\).
As somas em ambas as pontas foram recompostas com Deleglise–Rivat e LMO,
as contagens com Gourdon e Deleglise–Rivat, e o menor primo acima de cada
\(B\) foi confirmado por divisão experimental e pelas duas contagens.

Em amostras verificadas de cortes canônicos que ultrapassam \(P(p)\),
as quatro possibilidades de um único fator e a ausência de fator ocorreram
com o bloco real. Os casos de um fator são os seguintes.

| Divisibilidade | \(B\) | \(r\) | \(p\) | \(m\) | \(d\) | \(S\) | \(K\) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| \(p\mid S\) | 54 | 59 | 97 | 9 | 9 | 679 | 23 |
| \(r\mid S\) | 441 | 443 | 1021 | 87 | 87 | 63349 | 335 |
| \(p\mid K\) | 804 | 809 | 1993 | 162 | 81 | 222976 | 3986 |
| \(r\mid K\) | 4917 | 4919 | 13859 | 981 | 109 | 9122067 | 88542 |

O caso de mdc igual a um permanece aberto para a igualdade tripla e já
ocorre nos onze pares exatos acima. A identidade triangular fornece
\(8S+1=2(2t+1)^2-(2B+1)^2\). Para \(g\mid S\), isso é uma congruência de
norma um módulo \(g\), que admite, por exemplo, as duas coordenadas iguais
a um. Forçar uma das pontas a dividir \(S\) ou \(K\) exigiria uma condição
adicional sobre os prefixos. Os números são reproduzidos por
[`verificar_media_do_intervalo_primo.py`](verificar_media_do_intervalo_primo.py)
e registrados em [`media_do_intervalo_primo.json`](media_do_intervalo_primo.json).
