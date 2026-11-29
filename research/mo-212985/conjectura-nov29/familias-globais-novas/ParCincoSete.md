# O par de classes quadradas do encontro em 28

Escreva $T(v)=v(v+1)/2$, $P(v)$ para a soma dos primos até $v$ e $C(v)=T(v)-P(v)$. Se $B$ é não primo, $B\le 10^{10^{1000}}$, $T(B)=5z^2$ e $C(B)=T(t)=7u^2>0$, então **$B=9$, $t=7$ e $C(B)=28$**. Aqui $P(11)=28$, o que dá o encontro triplo. A verificação cobre todos os expoentes de Pell $n\le10^{1000}$ para o corte $B$. O limite da afirmação depende das duas partes livres de quadrados. [Cota de contagem a qualquer altura para pares fixos](DuasClassesQuadradas.md)

## Cotas explícitas

As soluções fundamentais das equações com radicandos 40 e 56 são $\varepsilon_5=19+\sqrt{360}$ e $\varepsilon_7=15+\sqrt{224}$. Defina $A=\log\varepsilon_5$ e $a=\log\varepsilon_7$. Os dois índices têm expoentes $n,m\ge1$, respectivamente. O verificador certifica $18/5<A<15/4$, $a>3$ e $\log4<3/2$.

Para $n\ge10$ escreva $w=\log B$ e $q_0=P(B)/T(B)$. A parametrização dá

\[
w=nA-\log4+2\log(1-e^{-nA}),\qquad nA-2<w<nA.
\]

A última cota usa $\varepsilon_5>32$ e $-\log(1-u)\le 2u$ para $0\le u\le1/2$. O décimo corte de Pell é $1\,558\,709\,801\,289\,000$ e os cortes crescem. Assim aplicam-se as duas cotas explícitas de Axler. A inferior dá $q_0>1/w$ porque $B>2w$ e $2P(B)/B^2>1/w+1/(2w^2)$. A superior dá $q_0<1/(w-1)$ porque

\[
\frac1w+\frac1{2w^2}+\frac1{2w^3}+\frac{1.325}{w^4}
<\frac1w+\frac1{w^2}<\frac1{w-1}
\]

para $w>34$. Segue que $1/(nA)<q_0<1/(nA-3)$. [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

Ponha $\lambda=\frac12\log(T(B)/T(t))$. Sob a igualdade inferior, $\lambda=-\frac12\log(1-q_0)$, e $q_0/2<\lambda<q_0/(2(1-q_0))$. Isso dá

\[
\frac1{2A}<n\lambda<\frac{n}{2(nA-4)}\le\frac5{32},
\qquad
n\lambda-\frac1{2A}<\frac2{A(nA-4)}<\frac1{2n}.
\]

O desvio entre $nA-ma$ e $\lambda$ provém apenas dos termos $\log(1-e^{-2nA})$ e $\log(1-e^{-2ma})$ nas fórmulas de Pell. Como $C(B)\ge T(\lfloor B/2\rfloor)$, temos $T(B)/T(t)\le5$. Das fórmulas de Pell segue $e^{ma}>(e^{nA}-e^{-nA})/\sqrt5>e^{nA}/4$. Assim $n|nA-ma-\lambda|\le34n\,32^{-2n}<\min(1/1000,1/(2n))$ para $n\ge10$. Com $1/(2A)>2/15$ obtemos as duas condições necessárias

\[
\frac18<n(nA-ma)<\frac16,\qquad
\left|n(nA-ma)-\frac1{2A}\right|<\frac1n. \tag{1}
\]

Se $n\ge 10^{1000}+1$, então $w> (18/5)10^{1000}>10^{1000}\log10$. Por isso a verificação até $n=10^{1000}$ cobre o limite anunciado em $B$.

## Frações contínuas com arredondamento dirigido

As unidades têm corpos quadráticos distintos, então $A/a$ é irracional. Pelo primeiro intervalo de (1),

\[
0<\frac A a-\frac m n<\frac{1}{6a n^2}<\frac1{2n^2}.
\]

Se $m/n=p/q$ em termos mínimos e $n=gq$, essa aproximação também satisfaz a condição com $q$ no lugar de $n$. Logo $p/q$ é uma convergente inferior de $A/a$. Para cada convergente inferior de denominador $q\le10^{1000}$, ponha $K=q(qA-pa)$. O primeiro intervalo de (1) vira $1/8<g^2K<1/6$. O verificador encontra todos os inteiros $g$ possíveis por raízes quadradas inteiras e intersecta com $10\le gq\le10^{1000}$. O segundo intervalo de (1) rejeita todos os pares restantes. [Critério de Legendre com referências à formulação original](https://www.numdam.org/article/JTNB_1994__6_1_81_0.pdf)

As operações usam inteiros e frações exatas. Para cada raiz quadrada, a raiz inteira arredondada para baixo e seu sucessor dão um intervalo com 2.100 casas após a vírgula. Para cada logaritmo, depois de retirar uma potência de 2, o programa usa $2\sum_{j\ge0}v^{2j+1}/(2j+1)$, onde $v=(x-1)/(x+1)$ e $x$ é o argumento reduzido. Vale $0\le v\le1/2$. Cada termo é arredondado para fora e a cauda após $J$ termos é no máximo $3v^{2J+1}$. Para $\log2$ usa-se $v=1/3$.

O piso de cada intervalo da fração contínua precisa ser o mesmo nas duas pontas. A transformação $x\mapsto1/(x-\lfloor x\rfloor)$ troca a ordem das pontas. Compatibilidade dos pisos certifica cada coeficiente até o primeiro denominador maior que o limite. O programa calcula 1.974 coeficientes, incluindo o de parada, e testa 987 convergentes inferiores. O primeiro intervalo de (1) deixa 28 pares $(n,m)$, todos rejeitados pelo segundo. O primeiro expoente encontrado entre esses pares tem 106 algarismos. A lista dos coeficientes separada por vírgulas tem SHA-256 `f7078c5b495c95bbe0e5dcdf8956302ac38259485efd4764066ddc81b6486c8a`.

Para $1\le n\le9$, o programa calcula exatamente os cortes de Pell e o maior $t<B$ na classe 7. Em $n=1,2$, calcula a soma dos primos por um crivo até 360. Para $n=3,\ldots,9$, o maior alvo elegível já fica abaixo de $T(\lfloor B/2\rfloor)\le C(B)$. O único acerto é $(n,B,t,C(B))=(1,9,7,28)$. [Verificador pelo Python padrão](check_5_7.py)

```text
python -B check_5_7.py
```
