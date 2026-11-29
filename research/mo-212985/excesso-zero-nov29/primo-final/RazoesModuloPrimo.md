# Razões que o primo terminal exclui

Escreva $T(t)=t(t+1)/2$, $P(x)=\sum_{q\le x,\ q\text{ primo}}q$ e $C(x)=T(x)-P(x)$. Para um primo $p$, use os valores genuínos $Y=P(p)$ e $U=P(B)$, onde $B$ é o primeiro inteiro com $C(B)\ge Y$. Defina, quando o denominador for invertível módulo $p$,

$$R_p=\frac{8(Y+U)+1}{8Y+1}\quad \text{em }\mathbb F_p.$$

Num encontro triplo suficientemente alto, $R_p$ é um quadrado não nulo. Para $L=\log p$, ele difere de **todo** $(a/b)^2\bmod p$ com $a,b$ inteiros positivos e $a+b\le\sqrt L/3$. Escreva $\gamma=(\sqrt5-1)/2$. Se $p$ estiver em uma das faixas

$$\big[\exp(4(k+\gamma)^2),\ 2\exp(4(k+\gamma)^2)\big],\qquad k\in\mathbb N,$$

a exclusão se estende a $a+b\le L^{3/4}/10$. Por faixa, há primos genuínos para todo $k$ suficientemente grande. Para cada um desses primos o teste exclui $\gg L^{3/2}$ resíduos quadráticos distintos para a razão, caso ocorra um encontro triplo. [Problema original](https://mathoverflow.net/questions/212985)

## Os dois fatores de Vieta

Suponha $Y=T(t)=C(B)$. Ponha $h=B-t$, $J=B+t+1$, $A=J-h$ e $D=J+h$. Então $hJ=2U$, $A^2=8Y+1$, $D^2=8(Y+U)+1$ e $0<A<D<p$ para $p$ suficientemente grande. As estimativas necessárias são

$$
 t+\tfrac12=\frac{p}{\sqrt L}\left(1+\frac{1}{4L}+O(L^{-2})\right),\qquad
 B+\tfrac12=\frac{p}{\sqrt L}\left(1+\frac{3}{4L}+O(\log L/L^2)\right).
$$

A primeira segue de $2P(p)=p^2L^{-1}(1+1/(2L)+O(L^{-2}))$. Para a segunda, $C(B)\sim B^2/2$ dá primeiro $B\sim p/\sqrt L$ e $\log B=L-\frac12\log L+o(1)$. Daí $2P(B)/B^2=L^{-1}+O(\log L/L^2)$. Substitua em $2Y=B^2(1+1/B-2P(B)/B^2)$ e tire a raiz. Em particular,

$$
\frac pJ=\frac{\sqrt L}{2}-\frac{1}{4\sqrt L}+O(\log L/L^{3/2}),\qquad
\frac hJ=\frac1{4L}+O(\log L/L^2),\qquad
\frac{D}{A}-1\sim\frac1{2L} .
$$

A expansão de $P$ é o truncamento após o segundo termo da equação (1.4) de Axler. [Axler, *On the sum of the first n prime numbers*](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf#page=3)

Se $R_p=(a/b)^2$ em $\mathbb F_p$, então $p\mid bD-aA$ ou $p\mid bD+aA$. Nenhum dos dois fatores é zero para $a+b\le L^{3/4}/10$ e $p$ suficientemente grande. Com efeito, a igualdade exigiria $D/A=a/b>1$, mas $a/b-1\ge1/b\gg L^{-3/4}$ e $D/A-1\sim1/(2L)$. Para $a+b\le\sqrt L/3$ ambos têm módulo no máximo $(a+b)D<p$, pois $D\sim2p/\sqrt L$. Isso prova a primeira exclusão.

## As faixas explícitas de primos

Na faixa de índice $k$, $|\sqrt L/2-(k+\gamma)|\le1/(2\sqrt L)$. Pela expansão, $|p/J-(k+\gamma)|\le1/\sqrt L$ para $p$ suficientemente grande. Como $D\le3p/\sqrt L$ e $h/J\le1/(2L)$, o fator divisível por $p$ pode ser escrito como

$$mp=nJ+dh,\qquad 1\le |m|\le\frac{3(a+b)}{\sqrt L},\qquad |n|,|d|\le a+b.$$

A distância $\|m\gamma\|$ de $m\gamma$ ao inteiro mais próximo é então limitada por

$$\|m\gamma\|\le\frac{|m|}{\sqrt L}+\frac{|d|}{2L}\le\frac7{20}L^{-1/4},$$

onde a última desigualdade usa $a+b\le L^{3/4}/10$. Por outro lado, se $n_0$ é o inteiro mais próximo de $m\gamma$ e $\gamma'=(-1-\sqrt5)/2$, então $(n_0-m\gamma)(n_0-m\gamma')=n_0^2+mn_0-m^2$ é um inteiro não nulo. Como $|n_0-m\gamma'|\le\frac12+|m|\sqrt5<3|m|$, segue

$$\|m\gamma\|>\frac1{3|m|}\ge\frac{10}{9}L^{-1/4},$$

uma contradição. O teorema dos números primos dá primos genuínos em cada faixa suficientemente alta. Para contar os resíduos excluídos, tome $1\le a,b\le M=\lfloor L^{3/4}/20\rfloor$ com $\gcd(a,b)=1$. Uma proporção de pelo menos $1/4$ dos pares é coprima, pois os demais são no máximo $M^2\sum_{n\ge2}n^{-2}<3M^2/4$. Dois pares coprimos distintos produzem quadrados distintos módulo $p$. De fato, a igualdade modular exigiria $p\mid a_1b_2\pm a_2b_1$, e $0<a_1b_2+a_2b_1\le2M^2<p$. A diferença só pode ser divisível por $p$ quando as frações reduzidas são iguais.

## Um teste que usa somente a soma superior

Nas mesmas faixas, se $8P(p)+1\equiv(r/s)^2\pmod p$ para inteiros positivos

$$r\le\frac{p}{20L^{3/4}},\qquad s\le\frac{L^{3/4}}{20},$$

então $P(p)$ não é triangular. Esses pares produzem $\gg p$ resíduos quadráticos distintos. Se $R,S$ são os dois limites inteiros, há mais de $RS/4$ pares coprimos e os produtos cruzados satisfazem $r_1s_2+r_2s_1\le2RS\le p/200$.

De fato, se $P(p)=T(t)$, então $A=2t+1$ satisfaz a expansão superior acima, independentemente do corte inferior. Ela implica $p/\sqrt L\le A\le3p/\sqrt L$ e $|p/A-(k+\gamma)|\le1/\sqrt L$ na faixa. A congruência dá $sA\pm r=mp$ para um dos sinais. Esse fator é positivo porque $A>r$. Temos $1\le m\le L^{1/4}/5$ para $p$ suficientemente grande e

$$\|m\gamma\|\le\frac{m}{\sqrt L}+\frac rA\le\frac14 L^{-1/4}.$$

A desigualdade $\|m\gamma\|>1/(3m)\ge(5/3)L^{-1/4}$ exclui o caso. Num encontro triplo, esse teste se aplica ao fator linear $A=J-h$. O teste da razão aplica-se à combinação dos dois fatores lineares $J-h$ e $J+h$ e pode excluir um candidato que passe pelo teste de quadratura separada dos discriminantes.

Fora de um conjunto explícito de primos cuja soma de recíprocos converge, a restrição conjunta também vale para todos os pares com soma de coeficientes até $(\log p)^{3/4}/\log\log p$. A frequência com que a razão das somas genuínas admite uma dessas representações, e a existência de um segundo encontro triplo, continuam em aberto. [Estimativa para os primos excepcionais](QuantidadeDePrimos.md)
