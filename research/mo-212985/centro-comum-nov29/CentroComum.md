# Uma restrição logarítmica para os dois máximos divisores comuns do centro

Escreva $T(t)=t(t+1)/2$, $P(u)=\sum_{q\le u,\ q\text{ primo}}q$ e $C(u)=T(u)-P(u)$. Seja $B$ um corte não primo genuíno com $Y=C(B)=T(t)$ e $\log B\ge29$. Escolha o primeiro primo $p$ com $P(p)\ge Y$. Defina

\[
a=2t+1,\quad c=2B+1,\quad w=2p+1,\quad
G_B=\gcd(a,c),\quad G_p=\gcd(a,w),
\]
\[
k=\frac{B-t}{G_B},\quad x=\frac a{G_B},\quad
y=\frac a{G_p},\quad z=\frac w{G_p},\quad r=\frac zy,\quad R=r^2.
\]

Os cinco números $k,x,y,z,G_B$ são inteiros positivos, e $x,y,z$ são ímpares. A divisibilidade que define $k$ usa $c-a=2(B-t)$ e $G_B$ ímpar. Para toda coincidência inferior genuína nessa faixa, vale

\[
\boxed{\left|\frac{x}{4k}-\left(R-\log r-\frac34+\frac{7}{16R}\right)\right|<\frac{5\log R}{R^2}.}\tag{1}
\]

Para cada par fixo $k,y$, a condição permite $O_{k,y}(\log N)$ numeradores reduzidos $z\le N$, entre $\asymp_y N$ numeradores ímpares coprimos a $y$. O caso $k=y=1$ tem zero sobreviventes até $z=10^{30}+1$, por aritmética racional. Em toda altura as exclusões valem para direções dos cortes originais da conjectura e se aplicam inclusive ao primeiro salto primo que contém a coincidência inferior. [Problema original](https://mathoverflow.net/questions/212985) · [Verificador](check.mjs) · [Execução](check.json)

## A estimativa para o centro compartilhado

Ponhamos $Z_u=T(u)/P(u)$, $W=\log B$ e $L=\log p$. Para $v=\log u\ge29$, os Teoremas 1.1 e 1.2 de Axler dão

\[
v-0.52 < Z_u < v-0.50,
\qquad
\left|Z_u-\left(v-\frac12-\frac1{4v}\right)\right|<\frac{2}{v^2}.\tag{2}
\]

A forma mais precisa, usada no controle numérico, dá o erro no intervalo $(-2/v^2,1/v^2)$. Para conferir, seja $F_c(s)=s+s^2/2+s^3/2+cs^4$, $s=1/v$. Axler limita $2P(u)/u^2$ entre $F_{3/10}(s)$ e $F_{53/40}(s)$. O produto de $v-1/2-s/4-2s^2$ por $F_{53/40}$ é $1-21s^3/20-143s^4/80-213s^5/160-53s^6/20<1$. O produto de $v-1/2-s/4+s^2$ por $F_{3/10}$ é $1+37s^3/40+9s^4/40+17s^5/40+3s^6/10>1+1/u$, pois $1/u<24s^3/v\le(24/29)s^3$. As demais cotas em (2) seguem de $(v-0.52)F_{53/40}<1$ e $(v-0.50)F_{3/10}>1+s^2/4>1+1/u$. Para a primeira, a expansão é $1-s/50+6s^2/25+213s^3/200-689s^4/1000$, e $6/(25\cdot29)+213/(200\cdot29^2)<1/50$. [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf) · [Inversão anterior das mesmas cotas](../PrimitiveCofactor.md)

Como $Z_B>2$, temos $Y>P(B)$, então $p>B$. A escolha do primeiro salto dá $\Delta=P(p)-Y\in[0,p$), e

\[
R=Z_p+\frac{8 Z_p\Delta+1-Z_p}{8Y+1}.
\]

Como $Z_p<L$, temos $Y>T(p)/L-p>p^2/(4L)$, usando $p>4L$. Assim $|R-Z_p|<8L^2/p<1/(4L^2)$. A última comparação segue de $p=e^L>L^9/9!>32L^4$ para $L\ge29$. Logo $L-1<R<L$, e, por (2),

\[
L=R+\frac12+\frac1{4R}+\epsilon_p,\qquad |\epsilon_p|<\frac3{R^2}.
\tag{3}
\]

De fato, além dos erros $2/L^2$ e $1/(4L^2)$, a troca de $1/(4L)$ por $1/(4R)$ custa menos de $1/(4R^2)$. Observe que a escala do erro de um salto primo desaparece nesta precisão.

No corte inferior ponha $D=c-a$ e $F=a/(2D)=x/(4k)$. A igualdade inferior dá

\[
Z_B=\frac{c^2-1}{c^2-a^2}=F+\frac34+\frac{1/4-D^{-2}}{4F+1}.
\]

Como $D\ge2$ e $4F+1>1$, (2) implica $W-2<F<W$. Também $D=c/(2F+1)>B/(2W)$ e $B>W^3$. A troca de $1/[4(4F+1)]$ por $1/(16W)$ custa menos de $7/[16W(4W-7)]<1/(8W^2)$, e $D^{-2}/(4F+1)<1/(8W^2)$. Portanto

\[
F=W-\frac54-\frac5{16W}+\epsilon_B,\qquad |\epsilon_B|<\frac3{W^2}.
\tag{4}
\]

O quociente dos dois cortes liga (3) e (4). Como $c/a=1+1/(2F)$, temos

\[
L-W=\log r-\log(1+1/(2F))+\eta,
\qquad 0<\eta=\log(1+1/(2B))-\log(1+1/(2p))<1/(2B).
\]

Assim $W=L-\log r+1/(2F)+\epsilon_c$, onde $|\epsilon_c|\le 1/(8F^2)+1/(2B)<1/(4W^2)$. Para usar os mesmos denominadores, $R>28$, $W>R-\tfrac12\log R-1/(2B)>0.9R$, $W<L<R+1$, $F>0.8R$. Nessas comparações basta $\log R<R/6$ para $R>28$. Em particular, $|W-R|\le\tfrac12\log R+1$ e $|F-R|\le\tfrac12\log R+3$. A combinação de (3) e (4) fornece

\[
F=R-\log r-\frac34+\frac1{4R}+\frac1{2F}-\frac5{16W}
   +\epsilon_p+\epsilon_B+\epsilon_c .
\]

Trocar $F,W$ por $R$ nas duas frações dá o termo $7/(16R)$. O erro total multiplicado por $R^2$ é menor que $8+(\tfrac12\log R+3)+\tfrac12(\tfrac12\log R+1)=11.5+0.75\log R<5\log R$, já que $\log R>3$. Isso prova (1).

## Contagem de direções de razão superior

Defina $q=y^2/\gcd(2k,y^2)$. Para cada resíduo $z_0\pmod q$, (1) restringe os $z\equiv z_0\pmod q$ a

\[
\operatorname{dist}\left(\log(z/y)-\frac{7y^2}{16z^2},
         \frac{z_0^2}{y^2}-\frac34-\frac1{4k}+\frac1{2k}\mathbb Z\right)
 < \frac{5y^4\log(z^2/y^2)}{z^4}.
\tag{5}
\]

Isso usa $x$ ímpar e $2k(z^2-z_0^2)/y^2\in\mathbb Z$. Para $z\in[N,2N]$, $N/y>\sqrt{28}$, a função logarítmica na esquerda cresce com derivada maior que $1/z$ e varia menos que 1. Seu erro fica abaixo de $E=5y^4\log(N^2/y^2)/N^4<1/8$, pois $\log R/R^2$ decresce para $R>28$. Cada resíduo tem no máximo $4k+2$ níveis da progressão a considerar, cada um com janela de diâmetro no máximo $4NE$. Como o passo dentro do resíduo é $q$, a contagem total de numeradores satisfaz

\[
N_{k,y}(N)\le (4k+2)\left(q+\frac{20y^4\log(N^2/y^2)}{N^3}\right).
\]

Por exemplo, permitir $k\le K$, $y\le M$ ainda deixa apenas $o(N)$ numeradores por faixa $[N,2N]$ se $K^2M^3=o(N)$. Basta somar o limite e usar $q\le y^2$, $M=o(N^{1/3})$. Para $k,y$ fixos o limite é $O(1)$ por faixa. Essa contagem é sobre numeradores ou direções reduzidas. Uma direção sobrevivente pode admitir várias escalas $(a,c,w)$.

No caso $k=y=1$, em que $G_B=B-t$ e $G_p=a$, (5) reduz-se a

\[
\operatorname{dist}\left(\log z-\frac{7}{16z^2},\tfrac12\mathbb Z\right)
 < \frac{10\log z}{z^4} .
\tag{6}
\]

Todo $z\ge7$ no intervalo $(\exp(j/2+1/8),\exp(j/2+3/8))$, para qualquer inteiro $j$, fica excluído. Com efeito $7/(16z^2)+10\log z/z^4<1/8$ para $z\ge7$. Os intervalos têm comprimentos crescentes. Para a faixa finita, o verificador percorre os 137 níveis $m/2$, $3\le m\le139$, necessários para todos os $z$ ímpares de 7 a $10^{30}+1$. As funções $\log z-7/(16z^2)\pm10\log z/z^4$ são ambas estritamente crescentes para $z\ge7$. Buscamos o primeiro $z$ ímpar cuja borda direita alcance cada nível. A borda esquerda já excede esse nível em todos os casos em que existe tal $z$.

Os logaritmos do verificador têm extremos racionais com denominador $10^{150}$. Reduzimos a mantissa a $n/d\in[1,2]$ e usamos $\log(n/d)=2\sum_{i\ge0}u^{2i+1}/(2i+1)$, $u=(n-d)/(n+d)\le1/3$. Cada potência escalada é arredondada para baixo. Seu erro permanece menor que $9/8$ unidades pela recorrência $e_{i+1}<1+e_i/9$. O erro de cada termo é menor que quatro unidades, e a cauda de 160 termos é limitada geometricamente com $u=1/3$. Nenhuma decisão da busca precisou arredondamento aproximado em ponto flutuante. Como $R=z^2<L=\log p$, a faixa finita exclui o caso $k=y=1$ para $\log p\le(10^{30}+3)^2$ e $\log B\ge29$. A cobertura prévia dá a mesma exclusão para $\log B<29$, onde 28 é o único encontro das três sequências e tem $k=2,y=15$. [Cobertura anterior](../ContinuousCoverage36200.md) · [Verificador racional](check.mjs)

## Controles com somas genuínas

- Em $B=19\,124\,668\,901\,030$, $t=18\,804\,014\,192\,964$, o prefixo não primo é triangular. O primeiro salto primo que contém o valor termina em $p=106\,016\,100\,865\,679$, com excesso de $38\,766\,980\,862\,476$. Ambos os máximos divisores comuns valem 1. A diferença de (1) é aproximadamente $0.0005532$ e a tolerância é $0.0171175$. É um controle genuíno em que o quase acerto passa o novo filtro. As duas somas primas foram recomputadas com Deléglise–Rivat e Lagarias–Miller–Odlyzko nesta checagem. [Inventário dos cortes inferiores](../cobertura_36t.json)
- Em $B=118\,442\,302\,674\,166$, $t=116\,577\,069\,561\,187$, $p=676\,147\,003\,454\,887$, temos $B$ par e o teste de divisores confirma que $p$ é primo. A escala foi escolhida para que o quociente exigido $T(p)/T(t)$ passe a faixa superior de Axler em (2). Os parâmetros são $k=1,x=125,y=5,z=29$. A diferença de (1) é $0.1048525\ldots$, acima da tolerância $0.0155335\ldots$. As somas genuínas, recomputadas por Deléglise–Rivat, confirmam que nenhum dos acertos ocorre. Esse controle ilustra a rejeição de uma direção com os dois tipos de cortes válidos e a estimativa superior satisfeita.

```powershell
node work/centro-comum-nov29/check.mjs .\work\primesum-1.8\primesum.exe
```

Os dois máximos divisores comuns iguais a 1 podem produzir $k,y$ muito grandes, como o primeiro controle. A estimativa continua válida nesse caso, com a contagem esparsa restrita aos regimes de denominadores indicados. Ela deixa em aberto se o resíduo exato $P(p)-T(t)$ pode zerar novamente.
