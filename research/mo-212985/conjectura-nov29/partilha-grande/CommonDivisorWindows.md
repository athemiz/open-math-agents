# Janelas para um divisor comum grande

Escreva $P(x)=\sum_{\ell\le x,\ \ell\text{ primo}}\ell$, $T(s)=s(s+1)/2$ e $C(B)=T(B)-P(B)$. Em um encontro inferior genuíno $C(B)=T(t)$, ponha $U=P(B)$, $Y=T(t)$, $h=B-t$ e $J=B+t+1$. Então $2U=hJ$ e $\gcd(U,Y)=\gcd(T(B),T(t))$. Em um encontro triplo, $Y=P(p)$ é também a soma genuína dos primos até o primo $p$. [Questão original](https://mathoverflow.net/questions/212985) · [Decomposição anterior dos fatores comuns](../../excesso-zero-nov29/divisores-entre-somas/SharedPrimeFactors.md)

Suponha $B>36{,}200{,}000{,}000{,}000$ e que um inteiro $d\ge2$ divida $B+\beta$ e $t+\tau$, onde $\beta,\tau\in\{0,1\}$. Defina

\[
 m=\frac{h+\beta-\tau}{d},\qquad n=\frac{J+\beta+\tau-1}{d},\qquad w=\log B.
\]

Então $n>93m>0$, $n\equiv m\pmod 2$ e, com $\Theta_m(s)=s/(4m)+1+5m/(4s)-\log((m+s)/2)$,

\[
 \left|\log d-\Theta_m(n)\right|<\frac{2}{w^2}\le\frac{2}{(\log d)^2}. \tag{1}
\]

Em particular, vale para cada potência $d=q^a$ de primo ímpar que divida $\gcd(P(B),P(p))$ em um encontro triplo. A potência fica integralmente em um dos quatro pares de fatores consecutivos. Na base 2 pode-se tomar $d=2^{a+1}$ quando $2^a$ divide o mesmo máximo divisor comum.

Para cada $m,a\ge1$ fixados, os primos $q\in[X,2X]$ que poderiam aparecer com $d=q^a$ estão em $O_{m,a}(1)$ intervalos computáveis de comprimento total $O_{m,a}(X/(\log X)^2)$. Assim cada faixa diádica suficientemente alta exclui todos salvo uma proporção $O_{m,a}(1/\log X)$ dos primos. Isso inclui $a=1$, para o qual $q=(h+\beta-\tau)/m$ é da ordem de $B/\log B$. Em outra direção, fixados $q$ e $m$, o número de expoentes $a\le A$ que admitem um encontro inferior nessas condições é **$O_{q,m,\epsilon}(A^\epsilon)$ para cada $\epsilon>0$**. As duas conclusões se aplicam a encontros isolados e ainda permitem primos e expoentes nas janelas restantes.

## Prova da desigualdade explícita

Ponha $R=J/h$ e $G=2P(B)/B^2$. Os limites de Axler dão

\[
G=x(1+x/2+x^2/2+c x^3),\qquad x=1/w,\qquad 3/10<c<53/40.
\]

A mesma estimativa dá $w-.52<z:=T(B)/U<w-.50$, como demonstrado no estudo dos fatores comuns. Nesta faixa $w>31.2$ e $U>B^2/(2w)$, logo $h>B/(2w)$ pois $J\le2B$. A identidade exata é $R+2+1/R=4z+1/(2U)$. De $R>1$ decorre primeiro $R>4w-5.08>100$, e daí $4w-5<R<4w$. [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3) · [Cota recíproca](../../excesso-zero-nov29/divisores-entre-somas/SharedPrimeFactors.md)

Seja $s=w-1/2-1/(4w)$. Multiplicar por $G$ dá

\[
sG-1=(c-3/8)x^3-(c/2+1/8)x^4-(c/4)x^5.
\]

O módulo é menor que $x^3$, pois $.95+.7875/31+.33125/31^2<1$. Como $G>x$, temos $|1/G-s|<x^2$ e $|z-s|<1/w^2+w/B$. Substituindo $z=s+e$ na identidade de $R$, obtemos

\[
w-\left(R/4+1+5/(4R)\right)
=\frac{R-4w}{4wR}-e-\frac1{8U}.
\]

O primeiro termo tem módulo menor que $5/(12w^2)$, porque $R>3w$. Ponha $r=n/m$. Com $h=md+\tau-\beta$ e $J=nd+1-\beta-\tau$,

\[
 |r-R|\le\frac{R+1}{h-1}<\frac{13w^2}{B}<1.
\]

Aqui $h-1>B/(3w)$ e $4w+1<(13/3)w$. Portanto $r>3w>93$. A função $u\mapsto u/4+1+5/(4u)$ tem derivada de módulo menor que $1/4$ entre $r$ e $R$. Ademais $B+\beta=(m+n)d/2$, então $0\le\log((m+n)d/2)-w\le 1/B$. Os erros juntos na primeira desigualdade de (1) são menores que

\[
 \frac{17}{12w^2}+\frac{w+4w^2+1}{B}+\frac1{8U}<\frac{2}{w^2}.
\]

Para a última comparação use $1/(8U)<w/(4B^2)<w/B$, $4w^2+2w+1<5w^2$ e $B>10w^4$ para $w>31$. Esta última segue de $e^w>w^{10}/10!$ e $31^6>10\cdot10!$. Como $m,n$ são a diferença e a soma dos inteiros $(B+\beta)/d$ e $(t+\tau)/d$, têm a mesma paridade. Também $(m+n)/2\ge2$ e $B\ge d$. Isso prova a segunda desigualdade de (1).

## Contagem por base prima em uma faixa diádica

Se $q\in[X,2X]$ e $d=q^a$, ponha $M=2/(a\log X)^2$. Aplique (1) para obter $n>93m$, $n\equiv m\pmod2$, e

\[
 a\log X-M < \Theta_m(n) < a\log(2X)+M.
\]

Para $s>93m$,

\[
 \Theta_m'(s)=\frac1{4m}-\frac{5m}{4s^2}-\frac1{m+s}>\frac1{5m}.
\]

Assim cabem no máximo $1+(5m/2)(a\log2+2M)$ inteiros $n$ da paridade prescrita. Para cada $n$, intercepte $[X,2X]$ com

\[
 \exp\left(\frac{\Theta_m(n)-M}{a}\right)<q<
 \exp\left(\frac{\Theta_m(n)+M}{a}\right).
\]

O comprimento dessa interseção é no máximo $8X/(a^3(\log X)^2)$ pelo teorema do valor médio para a exponencial. Contando até um inteiro além do comprimento por intervalo e aplicando o teorema dos números primos a $[X,2X]$, segue a proporção afirmada. As fórmulas de (1) também dão um teste para cada $d$ individual, sem presumir a primalidade de $d$.

Se $(\log d)^2>10m$, o comprimento $4/(\log d)^2$ da janela de (1) fica menor que a separação $2/(5m)$ dos valores admissíveis de $\Theta_m(n)$. Assim há no máximo um $n$ a testar para esse $d,m$. As quatro escolhas de $\beta,\tau$ recuperam até quatro pares de índices, com $B=(m+n)d/2-\beta$ e $t=(n-m)d/2-\tau$. Somando os intervalos acima para $m\le M$, com $a$ fixo, a proporção de bases primas que podem sobreviver é $O_a(M^2/\log X)$.

Por exemplo, tome o primo $d=1\,000\,000\,000\,039$ e $m=1$. Para $n=121$ temos $\Theta_1(n)-\log d<-0.48$ e para $n=125$ temos $\Theta_1(n)-\log d>0.48$. Por monotonicidade e paridade resta apenas $n=123$. Ele dá diferença entre $0.0020070$ e $0.0020072$, mas $B\ge62d-1$ implica $w>31.75$ e $2/w^2<0.001985$. Assim nenhum segundo encontro tem esse divisor comum com $h$ igual a $d-1$, $d$ ou $d+1$. A primalidade foi conferida por divisão até $10^6$. Para os logaritmos, reduza os argumentos a $2^k z$ com $1\le z<2$ e use 40 termos de $2\operatorname{arctanh}((z-1)/(z+1))$, com cauda geométrica e escala decimal $10^{30}$.

### Cofatores que crescem com a altura

Ponha $W=a\log X$ e $H(W)=W^{3/5}(\log W)^{-1/5}$. Para $a$ fixo, a proporção cai para $O_a(\exp(-0.09H(W)))$ mesmo se aceitamos todos os cofatores $1\le m\le\exp(0.05H(W))$. Isso abrange potências que são menores que $h$ por um fator crescente. O limiar inicial para esta versão é assintótico.

Para prová-la, use $G_\infty(w)=2e^{-2w}\operatorname{li}(e^{2w})$ e defina $H_\infty$ pela expressão de $H_K$ da próxima seção com $G_K$ trocado por $G_\infty$. A estimativa de Bellotti de coeficiente $0.212579$ e soma parcial dão $G=G_\infty(w)+O(\exp(-0.21H(w)))$. Na soma parcial, separar em $u=B^{0.99}$ mantém um coeficiente maior que $0.21$ na parte alta e torna exponencialmente menor a parte baixa. A identidade de $R$, a cota de $|R-r|$ e $H_\infty'(w)=4+O(w^{-2})$ dão, uniformemente em $m$,

\[
 \left|\log d-\Psi_m(n)\right|\ll\exp(-0.20H(W)),
 \qquad \Psi_m(s)=H_\infty^{-1}(s/m)-\log((m+s)/2).
\]

De fato o erro na inversão é $O(w^2\exp(-0.21H(w)))$, que se absorve em $\exp(-0.20H(w))$, e $w\ge W$. Para a derivada, $G_\infty'=2/w-2G_\infty$ e a expansão de três termos dão $-G_\infty'/G_\infty^2=1+O(w^{-2})$. Isso implica a fórmula de $H_\infty'$ e $\Psi_m'(s)>1/(5m)$ quando $s/m$ é suficientemente grande. A contagem precedente aplica-se com $\Psi_m$ no lugar de $\Theta_m$ e com a nova largura. Para cada $m$ há $O_a(m)$ janelas em $[X,2X]$, cada uma de comprimento $O_a(X\exp(-0.20H(W)))$. Somando até $\exp(0.05H(W))$ dá $O_a(X\exp(-0.10H(W)))$ inteiros, pois o erro de até um por janela é menor que essa cota. Dividir pelo número de primos na faixa e absorver $\log X$ no expoente produz a proporção declarada. [Bellotti, estimativa na p. 3](https://arxiv.org/pdf/2306.10680#page=3)

## Contagem de expoentes com base fixa

Fixe a base inteira $q\ge2$ e o cofator $m\ge1$. Ponha $L=\log q$, $\lambda=4mL$, $\mu=4m$ e $C_0=\mu(\log(2mL)-1)$. Para cada inteiro $K>0$ há uma função suave $N_K(x)$, definida para todo $x$ suficientemente grande, tal que em todos os encontros desta família

\[
 n=N_K(a)+O_{q,m,K}(a^{-K}). \tag{2}
\]

Para qualquer inteiro $j\ge0$ fixado, as funções

\[
 x\longmapsto \frac{N_K(Ax)-\lambda Ax-\mu\log A-C_0}{\mu}
\]

convergem para $\log x$ em $C^j([1,2])$ quando $A\to\infty$. A prova dessas afirmações usa apenas a soma genuína inferior e segue abaixo. [Bellotti, estimativa de contagem de primos na p. 3](https://arxiv.org/pdf/2306.10680#page=3)

De fato, pelo teorema dos números primos com erro de Vinogradov–Korobov e soma parcial, $P(B)=\operatorname{li}(B^2)+O_K(B^2/w^{K+3})$. Para ver a soma parcial, o termo suave tem derivada $u/\log u$, e pode-se separar o erro integral em $u\le\sqrt B$ e $u>\sqrt B$. A expansão assintótica de $2e^{-2w}\operatorname{li}(e^{2w})$ por integração por partes tem coeficiente $\nu!/2^\nu$ em $w^{-\nu-1}$. Seja $G_K(w)$ a truncagem com termos $0\le\nu\le K+1$. Então $G=G_K(w)+O_K(w^{-K-3})$. Como $G_K(w)\sim 1/w$, a identidade de $R$ fornece

\[
 R=H_K(w)+O_K(w^{-K-1}),\qquad
 H_K(w)=2/G_K(w)-1+\sqrt{(2/G_K(w)-1)^2-1}.
\]

Em particular $H_K(w)=4w-4+O_K(w^{-1})$, com $H_K(w)+1=4wF_K(1/w)$ para uma função analítica $F_K$ com $F_K(0)=1$. Também $w=aL+\log((m+n)/2)+O(B^{-1})$, e $n=mH_K(w)+O_{q,m,K}(w^{-K-1})$ pela cota de $|R-r|$. Daí

\[
 \Phi_K(w):=w-\log\bigl(m(1+H_K(w))/2\bigr)=aL+O_{q,m,K}(w^{-K-1}).
\]

Como $\Phi_K'(w)=1-1/w+O_K(w^{-2})$, existe uma inversa para argumentos grandes e podemos tomar $N_K(x)=mH_K(\Phi_K^{-1}(Lx))$. Aqui $w\sim La$, pois $\Phi_K(w)=w-\log w-O_m(1)$, o que prova (2). Para justificar a convergência diferenciada, escreva

\[
 \Phi_K^{-1}(Lx)=Lx+\log x+c+y,\qquad c=\log(2mL).
\]

Com $u=1/x$ e $v=(\log x)/x$, a equação para $y$ é

\[
 y=\log\left(1+\frac{v+u(c+y)}{L}\right)
      +\log F_K\left(\frac{u}{L+v+u(c+y)}\right).
\]

O teorema da função implícita analítica dá $y$ analítica em $u,v$ numa vizinhança de $(0,0)$ e $y(0,0)=0$, pois a derivada do lado direito em $y$ é zero no ponto. Para $x=As$ e $s\in[1,2]$, $u,v$ têm normas $C^j$ de ordem $O_j(\log A/A)$ para todo $j$ fixado. Aplicando a expansão analítica de $H_K$ obtemos a convergência $C^j$ afirmada.

### Determinante inteiro

Escolha grau $b\ge1$, $r_b=(b+1)(b+2)/2$, $V=r_b(r_b-1)/2$ e $S=b(b+1)(b+2)/6=\sum_{i+j\le b}i=\sum_{i+j\le b}j$. Considere $r_b$ expoentes distintos $a_1<\cdots<a_{r_b}$, todos em $[A,2A]$, com modelos aceitos $(a_k,n_k)$. Use o determinante dos monômios inteiros $a_k^i n_k^j$ para $i+j\le b$. A substituição afim

\[
 u_k=a_k/A,\qquad v_k=(n_k-\lambda a_k-\mu\log A-C_0)/\mu
\]

transforma esse determinante no de $u_k^i v_k^j$, multiplicado por $A^S\mu^S$. O fator segue da transformação triangular no espaço dos monômios, ordenando por grau em $n$ e depois em $a$.

As $r_b$ funções $x^i(\log x)^j$ com $i+j\le b$ têm a propriedade de que qualquer combinação real não nula tem no máximo $r_b-1$ zeros contados com multiplicidade em $[1,2]$. Em $s=\log x$, são funções $e^{is}s^j$ com $i$ inteiro não negativo. Divida uma combinação pelo menor exponencial e derive. A derivada diminui em uma unidade o limite do grau do polinômio correspondente ao menor exponencial e mantém os limites dos outros. A indução na dimensão, com Rolle contando multiplicidades, dá o resultado. Se a derivada é identicamente zero, a combinação após a divisão é uma constante não nula. A independência linear das funções segue, por exemplo, da dominância do maior exponencial com coeficiente não nulo quando $s\to+\infty$.

Por diferenças divididas, o determinante de avaliação dessas funções, dividido por $\prod_{k<l}(u_l-u_k)$, estende-se continuamente ao simplex compacto $1\le u_1\le\cdots\le u_{r_b}\le2$. Em nós repetidos a condição de singularidade é a existência de uma combinação com zeros nas multiplicidades prescritas, pela interpolação de Hermite. A propriedade dos zeros mostra que o quociente não se anula no simplex. A matriz de diferenças divididas depende continuamente das funções na norma $C^{r_b-1}$, inclusive para nós repetidos, pela representação integral das diferenças divididas. Portanto, ao trocar $\log u$ pelo modelo suave de (2) normalizado, o novo determinante fica, em módulo, entre dois múltiplos positivos fixos do produto de Vandermonde para $A$ grande.

Ao trocar os valores do modelo pelos $v_k$ observados, a alteração do determinante normalizado é $O(A^{-K})$ por (2), pois todos os termos estão limitados e a dimensão é fixa. O produto de Vandermonde é pelo menos $A^{-V}$, pois os expoentes são inteiros distintos. Tome $K>V+1$. Assim o determinante inteiro não se anula. Se todos os expoentes estiverem em um intervalo de comprimento $c_1 A^{1-S/V}$, o produto de Vandermonde é no máximo $c_1^V A^{-S}$. Para $c_1$ suficientemente pequeno, o limite superior do determinante inteiro fica menor que $1$ em módulo, inclusive com o erro $O(A^{S-K})$. A contradição mostra que cada intervalo desse comprimento contém até $r_b-1$ expoentes aceitos.

Dividir $[A,2A]$ nesses intervalos dá $O_{q,m,b}(A^{S/V})$ expoentes. Como $S/V=2b/(3(r_b-1))\to0$, escolhe-se $b$ fixo com $S/V<\epsilon$ e somam-se os blocos diádicos. O argumento não requer usar o mesmo par $\beta,\tau$ para os diferentes expoentes. Ele também vale para potências de bases inteiras compostas sempre que a potência inteira divide simultaneamente um dos quatro pares escolhidos.
