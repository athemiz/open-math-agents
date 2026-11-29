# Resíduos triangulares perto de um prefixo primo exato

Escreva $P(x)=\sum_{\ell\le x,\ \ell\text{ primo}}\ell$ e $T(t)=t(t+1)/2$. Suponha que o prefixo genuíno no primo terminal $p$ satisfaça $Y=P(p)=T(t)$, sem nenhuma hipótese sobre a soma dos não primos. Use $p_i$ para o primo de posição relativa $i$, com $p_0=p$. Para cada $i\ne0$ e primo $q$, ponha

\[
 k=|i|,\quad S_i=|P(p_i)-P(p)|,\quad E_i(q)=S_i-kq,\quad \sigma_i=\operatorname{sgn}(i).
\]

Assim $S_i$ é a soma de um bloco de $k$ primos genuínos. Para $i<0$ o bloco inclui $p$ e exclui $p_i$. Para $i>0$ inclui $p_i$ e exclui $p$. [Questão original](https://mathoverflow.net/questions/212985)

**Teste exato a qualquer altura.** Se $|E_i(q)|<t$ e $R\ge0$ satisfaz

\[
 (t+1/2)R+R^2/2+|E_i(q)|<q, \tag{1}
\]

então, para um índice inteiro não negativo $u$ com $|u-t|\le R$,

\[
 T(u)\equiv P(p_i)\pmod q
 \quad\Longleftrightarrow\quad u=t\ \,\text{e}\,\ S_i=kq. \tag{2}
\]

O teste compara $T(u)$ com o prefixo completo no vizinho. Quando $q=p$, a única igualdade de médias é no predecessor imediato $i=-1$. Ela recupera a raiz conhecida de $8P(p_{-1})+1$ módulo $p$. Nos predecessores mais antigos e em todos os sucessores a média é estritamente diferente de $p$. Quando $q=p_{-1}$, em particular, não há igualdade de médias para $i=-1,-2$. Para qualquer $q$, no máximo um vizinho pode ter igualdade. As médias dos blocos passados decrescem estritamente a partir de $p$, e as dos blocos futuros crescem estritamente a partir do primeiro sucessor, já maior que $p$. [Teste anterior no discriminante central](../../excesso-zero-nov29/primo-final/RazoesModuloPrimo.md)

Com $r=u-t$ e $\tau=t+1/2$, a congruência de (2) equivale à identidade inteira

\[
 \tau r+r^2/2 = m q+\sigma_i E_i(q) \tag{3}
\]

para algum inteiro $m$. Por (1), necessariamente $m=0$. Se $u\ne t$, a diferença de números triangulares positivos tem módulo ao menos $t$ no ponto $t$. A hipótese $|E_i(q)|<t$ exclui esse caso. Para $u=t$, a congruência exige e admite $E_i(q)=0$, pois $|E_i(q)|<q$.

## Comprimento do bloco e tamanho da faixa

Ponha $L=\log p$. Fixe $0<\epsilon<13/30$ e use

\[
 K=\left\lfloor p^{13/30-\epsilon}\right\rfloor,\qquad H_p=p^{17/30+\epsilon/3}.
\]

Para todo primo $p$ suficientemente grande, os primeiros $K$ primos vizinhos em ambos os sentidos estão em $[p-H_p,p+H_p]$. O teorema de Guth e Maynard dá $\asymp H_p/\log p$ primos em cada um dos dois intervalos laterais uniformemente. Para todo $0<|i|\le K$ e todo primo $q$ nesse mesmo intervalo temos

\[
 |E_i(q)|\le 2KH_p\le2p^{1-2\epsilon/3},\qquad
 \tau=\sqrt{2P(p)+1/4}\sim p/\sqrt L.
\]

O segundo equivalente é consequência do teorema dos números primos e soma parcial. Logo a condição (1) permite **$R=(1-o(1))\sqrt L$** uniformemente em todos esses blocos e módulos. Por exemplo, qualquer raio $(1-\eta)\sqrt L$ com $\eta>0$ fixo funciona a partir de uma altura suficiente. As duas estimativas referem-se a um único prefixo triangular. [Guth–Maynard, Corolário 1.3](https://arxiv.org/html/2405.20552v2#S1)

## Um teste conjunto para o encontro triplo

Suponha agora também $Y=C(B)$ no corte não primo $B$ e ponha $U=P(B)$. Logo $T(B)=Y+U$. Fixe $C>0$ e suponha que existam dois rótulos triangulares

\[
 T(t+r)\equiv P(p_i)\pmod{q_1},\qquad
 T(B+s)\equiv P(p_j)+U\pmod{q_2}, \tag{4}
\]

com $|r|,|s|\le L^C$, $0<|i|,|j|\le K$ e primos $q_1,q_2\in[p-H_p,p+H_p]$. Exija $E_i(q_1)E_j(q_2)\ne0$. **Em todo encontro suficientemente alto, esses rótulos satisfazem**

\[
 |r s|\ge(2-o(1))L^{3/2}. \tag{5}
\]

Assim, encontrar ambos os rótulos dentro dos raios $(\sqrt2-\eta)L^{3/4}$, com $0<\eta<\sqrt2$ fixo, exclui o encontro, mesmo quando são escolhidos blocos e módulos diferentes. Nenhuma hipótese de distribuição dos rótulos entra na afirmação.

De fato, as duas identidades de (3) têm quocientes inteiros $m_1,m_2$ necessariamente não nulos. Um quociente zero implicaria $|T(t+r)-T(t)|=|E_i(q_1)|<t$ com o lado direito não nulo, ou a mesma impossibilidade em $B$. Dividindo pelo quociente e pela derivada de $T$, as estimativas em (3) dão

\[
 \frac{r}{m_1}=\frac{q_1}{t+1/2}+O_{C,\epsilon}(p^{-\epsilon/2}),\qquad
 \frac{s}{m_2}=\frac{q_2}{B+1/2}+O_{C,\epsilon}(p^{-\epsilon/2}).
\]

No encontro genuíno, $B\sim t\sim p/\sqrt L$ e $h=B-t\sim p/(2L^{3/2})$. Para a última relação use $h(B+t+1)=2P(B)$ e $\log B\sim L$. Como também $|q_a-p|\le H_p$, resulta

\[
 \frac{q_1}{t+1/2}-\frac{q_2}{B+1/2}
 =\frac{p h}{(t+1/2)(B+1/2)}+O(H_p\sqrt L/p)
 =\frac{1+o(1)}{2\sqrt L}.
\]

Portanto $r/m_1$ e $s/m_2$ são distintos e a diferença tem módulo pelo menos $1/|m_1m_2|$, pelo produto cruzado inteiro. Segue $|m_1m_2|\ge(2-o(1))\sqrt L$. Cada razão acima tem módulo $(1+o(1))\sqrt L$, o que prova (5).

O mesmo argumento dá um teste racional para raios prescritos $R_t,R_B$ a qualquer altura. Escreva $u_1=t$, $u_2=B$, $R_1=R_t$, $R_2=R_B$, $e_1=|E_i(q_1)|$, $e_2=|E_j(q_2)|$, e tome $0<e_a<u_a$. Calcule

\[
 \tau_a=u_a+1/2,\quad b_a=\frac{e_a+R_a^2/2}{\tau_a},\quad
 M_a=\left\lfloor\frac{\tau_a R_a+R_a^2/2+e_a}{q_a}\right\rfloor,
 \qquad D=\frac{q_1}{\tau_1}-\frac{q_2}{\tau_2}.
\]

Se $M_a=0$ para algum $a$, o rótulo correspondente já é impossível. Em geral, $|m_a|\le M_a$ e as duas frações têm diferença entre $D-b_1-b_2$ e $D+b_1+b_2$. Logo, se $|D|>b_1+b_2$ e $M_1M_2(|D|+b_1+b_2)<1$, a presença dos dois rótulos nos raios prescritos exclui o encontro triplo. O teste usa somente comparações racionais e a definição exata de cada bloco.

## Os dois módulos do bloco dos dois últimos primos

Volte à hipótese única $P(p)=T(t)$. Escreva $q=p_{-1}$ e $V=P(p_{-2})=T(t)-p-q$. Fixe $0<\eta<1/2$. Em qualquer altura suficientemente grande, se existem índices inteiros $t+r_1$ e $t+r_2$ tais que

\[
 T(t+r_1)\equiv V\pmod p,\qquad T(t+r_2)\equiv V\pmod q,\qquad
 |r_1|,|r_2|\le (1/2-\eta)\log p, \tag{7}
\]

então $r_1=r_2$ e **$V=T(t+r_1)$ exatamente**. Ou seja, para um encontro triangular superior isolado das duas posições precedentes, a existência dos dois rótulos em (7) exclui a triangularidade no centro. A prova usa a primalidade dos dois módulos, e vale para todo primo suficientemente grande, inclusive nas faixas excepcionais da seção seguinte.

Ponha $g=p-q>0$ e $\tau=t+1/2$. Os dois restos exatos dos blocos dão

\[
 \tau r_1+r_1^2/2=m_1p+g,\qquad
 \tau r_2+r_2^2/2=m_2q-g. \tag{8}
\]

Os quocientes inteiros $m_1,m_2$ são não nulos, uma vez que $g=o(t)$ por Guth e Maynard e o menor módulo positivo de uma diferença triangular em $t$ é $t$. Mesmo na faixa mais geral $|r_1|,|r_2|\le L^C$ para qualquer $C>0$ fixo, (8) dá $|m_1|,|m_2|=O_C(1+L^C)$ e

\[
 \frac{r_1}{m_1}=\frac p\tau+O\left(\frac{g+r_1^2}{\tau}\right),
 \qquad
 \frac{r_2}{m_2}=\frac q\tau+O\left(\frac{g+r_2^2}{\tau}\right).
\]

Como $g\le p^{17/30+\epsilon/3}$ e $\tau\sim p/\sqrt L$, a diferença entre as frações é menor que $1/|m_1m_2|$ em altura suficiente, logo elas são iguais. Escreva a razão reduzida como $a/b>0$ e ponha $m_i=b\ell_i$, $r_i=a\ell_i$, com $\ell_i$ inteiros não nulos de sinal arbitrário. Se $\ell_1=\ell_2$, subtrair (8) dá $0=(m_1+2)g$, logo $m_1=m_2=-2$ e $T(t+r_1)=T(t)-p-q$.

Se $\ell_1\ne\ell_2$, defina $F=b\ell_1\ell_2+\ell_1+\ell_2$. Dividir em (8) por $\ell_1,\ell_2$ e subtrair dá

\[
 a^2\ell_1\ell_2(\ell_1-\ell_2)=2gF\ne0. \tag{9}
\]

Além disso, as duas equações divididas por $\ell_i$ dão as identidades

\[
 2pb=(2t+1)a+a^2\ell_1-2g/\ell_1,\qquad
 2qb=(2t+1)a+a^2\ell_2+2g/\ell_2.
\]

Em particular $2g/\ell_1,2g/\ell_2$ são inteiros. Para um primo $\lambda\mid a$ com $v_\lambda(a)>v_\lambda(2)$, o lado esquerdo de cada identidade tem valuação exatamente $v_\lambda(2)$, pois $\gcd(a,b)=1$ e $p,q>a$. Os primeiros dois termos do lado direito têm valuação maior. Assim $v_\lambda(g)=v_\lambda(\ell_1)=v_\lambda(\ell_2)$. Em (9), segue $v_\lambda(2F)\ge2v_\lambda(a)$. Para $\lambda=2$ e $v_2(a)=1$, já vale $v_2(4F)\ge2$. Portanto

\[
 a^2\mid4F,\qquad F=\frac{m_1m_2+m_1+m_2}{b}. \tag{10}
\]

Por (8), $r_i/m_i\sim\sqrt L$ e $a^2=(1+o(1))b^2L$. Sob (7), $|m_i|\le(1/2-\eta+o(1))\sqrt L$, então $4|F|\le ((1-2\eta)^2+o(1))L/b<a^2$. Isso contradiz (10) e completa a prova. O caso de rótulos iguais tem um controle real em $p=11,q=7,p_{-2}=5$, com $t=7$ e $r_1=r_2=-3$. Ele ilustra a identidade de (8), em escala abaixo do regime assintótico.

## Uma faixa maior para quase todos os cortes primos

Seja $p\in[Z,2Z]$, $W=\log Z$ e $F(W)=W^{3/5}(\log W)^{-1/5}$. Fixe $0<2\delta<a<0.212579$ e ponha $M=\lfloor\exp(\delta F(W))\rfloor$. Existe uma união computável de intervalos na variável $\log p$ cuja preimagem contém no máximo uma proporção

\[
 \exp(-(a-2\delta-o(1))F(W))
\]

dos primos da faixa. Fora dessa união, a equivalência (2) vale para $R=M\sqrt L/4$ simultaneamente em todos os blocos e módulos da seção anterior. A afirmação estende o teste dos vizinhos, inclusive se houver uma única igualdade ao longo de toda a sequência.

Tome $I(x)=\operatorname{li}(x^2)$ e as funções suaves

\[
 \xi(w)=\frac{e^w}{\sqrt{2I(e^w)+1/4}},\qquad G(w)=2e^{-2w}I(e^w).
\]

A soma parcial da estimativa para $\pi$ na página 3 de Bellotti dá $|P(x)-I(x)|\ll_{a'}x^2\exp(-a' F(\log x))$ para cada $a'<0.212579$. Para preservar o coeficiente, divida a integral em $x^c$ com $c<1$ suficientemente próximo de $1$. Use $a'>a$ e o equivalente de $P(p)$ para absorver as potências de $L$. Uniformemente para $q$ no intervalo acima e $w=\log p\in[W,W+\log2]$,

\[
 \left|q/\tau-\xi(w)\right|\ll_{a}\exp(-aF(W)).
\]

Com efeito, substituir $q$ por $p$ custa $O(H_p\sqrt L/p)$ e substituir a raiz custa $O(L^{3/2}\exp(-a'F(w)))$. Também $G(w)=w^{-1}+(2w^2)^{-1}+O(w^{-3})$ e $G'=2/w-2G$, de onde $\xi'(w)\sim1/(2\sqrt w)$. [Bellotti, estimativa de contagem de primos na p. 3](https://arxiv.org/pdf/2306.10680#page=3)

Se a congruência tem um rótulo com $|r|\le M\sqrt L/4$, em (3) temos $|m|\le M$ para altura suficiente. Se $m=0$, o argumento exato ainda dá $r=0$ e $E_i(q)=0$. Caso contrário,

\[
 \|m\xi(w)\|\le |r-m\xi(w)|
 \ll_a M\exp(-aF(W)) + |E_i(q)|/\tau + M^2L/\tau
 \ll_{a,\epsilon} M\exp(-aF(W)). \tag{6}
\]

Aqui $\|\cdot\|$ denota distância ao inteiro mais próximo, e as duas últimas parcelas são menores por uma potência de $p$. A união excepcional é dada pelas desigualdades (6) para $1\le m\le M$ com uma constante fixa suficiente. Para cada $m$, são $O(1+m/\sqrt W)$ intervalos na faixa de comprimento $\log2$ da variável $w$, pois $\xi'(w)\asymp W^{-1/2}$. Cada um tem comprimento $O(\sqrt W M\exp(-aF(W))/m)$. Somar em $m$ dá medida $O(M\exp(-aF(W))(M+\sqrt W\log(2M)))$ e $O(M^2)$ componentes. Nas coordenadas de $p$ os intervalos contêm no máximo $O(Z\exp(-(a-2\delta-o(1))F(W))+M^2)$ inteiros. A contagem genuína de primos na faixa é $\sim Z/W$, o que dá a proporção indicada.

## Controle com um prefixo real não triangular

No primo $p=1\,663$, temos $P(p)=199\,960$ e $t=632$ é o primeiro índice que alcança o alvo, com $T(t)=200\,028$. O discriminante central passa pela condição de ser quadrado módulo $p$: o resíduo de $8P(p)+1$ é $1\,538$ e $798^2\equiv1\,538\pmod p$. Mas o bloco dos quatro últimos primos é $(1\,627,1\,637,1\,657,1\,663)$ e soma $6\,584=4p-68$. O prefixo em $p_{-4}=1\,621$ é $193\,376\equiv T(632)\pmod p$. Isto é incompatível com (2) no próprio índice $t$, pois $0<|E_{-4}(p)|=68<t$. Portanto a condição adicional dos vizinhos pode falhar mesmo quando o discriminante central é um resíduo quadrático. A soma até $1\,663$ e os primos do bloco foram recalculados por crivo. A existência de um vizinho incompatível para todo corte falso permanece em aberto.

O verificador encontra os cinco prefixos triangulares dentre os 148.933 primos até dois milhões. Inspeciona os 2.729 pares de bloco e módulo que satisfazem a condição exata entre até 16 posições vizinhas de cada corte. Entre os 15.363 rótulos testados, os 14 congruentes são exatamente os casos de igualdade com a média. O programa também reproduz o controle em $p=1\,663$ e as duas equações em $p=11$. Execute `node check_blocks.js` neste diretório. [Verificador](check_blocks.js)
