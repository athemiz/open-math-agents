# Transporte local com duas tolerâncias

Escreva $P_i$ para a soma dos $i$ primeiros primos, $p=p_i$, $T(t)=t(t+1)/2$ e $C(B)$ para a soma dos positivos não primos até $B$. Um encontro genuíno $P_i=T(t)=C(B)$ força muitos pares simétricos de quase encontros em postos primos distintos. Podemos exigir que os dois alvos inferiores estejam consideravelmente mais próximos entre si do que do prefixo primo. Também há uma construção que conserva as palavras de primalidade nas janelas usadas e mostra o limite do transporte na precisão $p^{3/5}$. [Pergunta original](https://mathoverflow.net/questions/212985)

## Retângulos cisalhados para os dois erros

Ponha $A=t+1/2$, $L=\log p$, $\lambda=p/A$ e $\mu=p/B$. Pelo teorema dos números primos e pela igualdade inferior,

$$
 A\sim B\sim p/\sqrt L,\qquad
 B-t\sim B/(2\log B),\qquad
 \delta=\lambda-\mu\sim1/(2\sqrt L).
$$

Sejam $Q,S$ inteiros positivos e $R$ o raio em postos primos. Para $r=0,\ldots,R$, separe os pontos

$$
 x_r=\{r\lambda\},\qquad
 z_r=\{r\mu\}-(A/B)x_r
$$

por intervalos de largura $1/Q$ em $x_r$ e $1/(QS)$ em $z_r$. Como $0\le x_r<1$ e $-1<z_r<1$, há no máximo $3Q^2S$ caixas. Uma tem pelo menos $(R+1)/(3Q^2S)$ pontos. Subtraia o menor posto da caixa de todos os demais. Obtemos $\gg R/(Q^2S)$ deslocamentos positivos distintos se $R\ge6Q^2S$. Para cada um há inteiros $u,v$ tais que

$$
 |r\lambda-u|\le Q^{-1},\qquad
 |r\mu-v|\le 2Q^{-1},\qquad
 |Au-Bv|\le B/(QS).                                      \tag{1}
$$

De fato, $u,v$ são as diferenças das partes inteiras dos dois produtos. A última desigualdade decorre diretamente da diferença de $z_r$ e da igualdade $A\lambda=B\mu=p$. O mesmo vale em $-r$ usando $-u,-v$. O cisalhamento alinha a caixa com a diferença de **massas**; não requer relação modular entre $A$ e $B$. [Dirichlet simultâneo com duas larguras iguais](../../SymmetricReturnsAroundAHit.md)

Indexe os não primos próximos de $B$ por $b_v$, com $b_0=B$. Denote por $W$ o maior afastamento de $p$ entre os dois postos $i\pm R$. As três expansões exatas são

$$
 P_{i+r}-P_i=rp+E_r,\quad |E_r|\le |r|W,\qquad
 T(t+u)-T(t)=Au+u^2/2,\qquad
 C(b_v)-C(B)=Bv+O(v^2+|v|).
$$

A última vale para os dois sinais porque dois não primos consecutivos distam no máximo dois. Estes deslocamentos existem para $R\ll p^{19/40}$ em alturas grandes, pois $u,v=O(R\sqrt L+1)=o(B)$ e $i\asymp p/L$. Em particular (1) produz, simultaneamente nos dois sinais,

$$
 \max\bigl(|T(t+u)-P_{i+r}|,\ |C(b_v)-P_{i+r}|\bigr)
       \ll B/Q+RW+R^2L,\qquad
 |T(t+u)-C(b_v)|\ll B/(QS)+R^2L .                          \tag{2}
$$

O afastamento dos primos cancela completamente no segundo erro. O teorema de Baker–Harman–Pintz fornece $W\ll p^{21/40}$ para $R\le p^{19/40}$ em alturas suficientes, aplicando a cota de contagem em intervalos dessa escala nos dois lados. [Baker–Harman–Pintz, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

Por exemplo, para $0<\tau<1/20$, tome $Q\asymp p^\tau$, $R\asymp p^{1/3}$ e $S\asymp p^{1/3-3\tau}$. Há $\gg p^\tau$ pares de postos. Os dois erros com o prefixo primo são $O(p^{1-\tau}/\sqrt L)$ e a diferença entre as massas inferiores é $O(p^{2/3+2\tau}/\sqrt L)$. Assim todos os erros são sublineares na menor parcela, que tem ordem $B$.

Quando $R\ge p^\varepsilon$ para $\varepsilon>0$ fixa, a cota do erro interno em (2) melhora para $O_\varepsilon(B/(QS)+R^2)$. Na janela inferior de largura $O(R\sqrt L)$, Brun–Titchmarsh dá $O_\varepsilon(R/\sqrt L)$ primos omitidos. Cada um desloca no máximo $O(R\sqrt L)$ parcelas na correção a $Bv+v(v+1)/2$. A correção total é $O_\varepsilon(R^2)$. Além disso, $u-v=O(R/\sqrt L+1)$ e $u+v=O(R\sqrt L+1)$ por (1), logo $u^2-v^2=O(R^2)$. Para ter pelo menos $M$ pares quando $Q,M$ são potências fixas de $L$, escolha $R\asymp(BQM)^{1/3}$ e $S\asymp R/(Q^2M)$ com constantes adequadas. O erro interno é $O((BQM)^{2/3})$ e os demais continuam $O(B/Q)$. [Montgomery–Vaughan, Teorema 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Podemos distribuir os companheiros por escalas diferentes. Quando $Q\delta>12$, cada inteiro $u-v$ identifica no máximo um posto $r$, pois $|r\delta-(u-v)|\le3/Q$. Há no máximo $\delta T+2$ testemunhos com $1\le r\le T$. Portanto, para $R\ge100Q^2 S$, pelo menos $\gg R/(Q^2S)$ testemunhos podem ser tomados em

$$
          \frac{R}{100\,\delta Q^2S}<r\le R.                \tag{3}
$$

Para $Q\asymp L^a$ e $S\asymp L^b$, com $a>1/2$ e $b>0$ fixos, escolha sucessivos raios $R$ em progressão geométrica de razão $200\,\delta Q^2S$, começando em $R\ge100Q^2S$ e terminando antes de $B/(Qp^{21/40})$. Assim (3) fornece pelo menos um par em cada uma de $\gg L/\log L$ faixas disjuntas, além de muitos pares na faixa superior. Em todas elas (2) dá erro $O(B/Q)$ em relação a $P$ e $O(B/(QS))$ entre $T$ e $C$. Com efeito, $R^2L/(B/(QS))\ll p^{-1/20}L^{b+1/2-a}\to0$.

## Comparação com a contagem existente

A contagem disponível para quase triplas exige as **duas** diferenças em relação a $P$ no máximo $p^{3/5}$, a menos de fatores constantes em uma oitava. A melhora no segundo membro de (2) reduz a diferença interna $T-C$. Para obter a primeira cota nessa precisão por esta construção, a largura em $x_r$ precisaria de $Q\gg B/p^{3/5}\asymp p^{2/5}/\sqrt L$. Já a contagem por caixas usa $Q^2 S$ caixas e dispõe de no máximo $p^{19/40}+1$ postos na faixa ponto a ponto. Mesmo tomando $S=1$, a ocupação média tende a zero. Essa comparação deixa os testemunhos garantidos fora da precisão usada pela cota de contagem. [Contagem de quase triplas](../desvio-comum/NearTriples.md) · [Controle anterior por período reduzido](../retornos/DenominatorReturns.md)

## Um encontro isolado na mesma precisão em um conjunto de controle

Existem primos genuínos $p$ arbitrariamente grandes e conjuntos de teste $F$ com $P_F(p)=T(t)=C_F(B)$ para os quais nenhum dos $\asymp p^{3/10}/\sqrt{\log p}$ postos primos seguintes ou anteriores é uma quase tripla de tolerância $p^{3/5}$. Em toda a janela usada para medir os deslocamentos, as palavras locais perto de $p,t,B$ são exatamente as dos primos genuínos. Além disso, $F$ concorda com as pertenças genuínas até $t$, e cada janela de alteração tem saldo zero de contagem e de massa. A demonstração usa os primos verdadeiros para escolher a janela e para calcular os incrementos dentro dela.

Escolha uma oitava $[X,2X]$ e divida-a em intervalos de largura $H\asymp X^{3/10}\sqrt{\log X}$. Pelo teorema dos números primos, um deles contém $\gg H/\log X$ primos genuínos. Tome $p$ como um primo mediano desse intervalo e $R=\lfloor c H/\log X\rfloor$ com $c>0$ absoluto pequeno. Há $R$ primos de cada lado dentro do mesmo intervalo. Logo $RW\ll p^{3/5}$, e $R^2\log p\ll p^{3/5}$.

Sejam $t_0$ e $B_0$ os primeiros cortes genuínos triangular e não primo que atingem $P(p)$. Considere separadamente $t\in[t_0,t_0+U]$ e $B\in[B_0,B_0+U]$, com $U=\lfloor p^{2/3}\rfloor$. Exija $B$ genuinamente composto e $T(t)\equiv C(B)\equiv P(p)\pmod2$. Cada restrição admite uma fração positiva de sua faixa. Duas de cada quatro posições triangulares têm cada paridade. Para os não primos, os ímpares compostos consecutivos distam no máximo seis, pois incluem os múltiplos ímpares de três, e cada um alterna a paridade do prefixo. Como $t_0,B_0\sim p/\sqrt{\log p}$ e $B_0-t_0\sim B_0/(2\log B_0)\gg U$, todos os pares admissíveis satisfazem $t<B$.

Mostramos que algum par admissível evita, para $1\le r\le R$, a condição simultânea

$$
 \left\|\frac{rp}{t+1/2}\right\|\le \eta,\qquad
 \left\|\frac{rp}{B}\right\|\le\eta,\qquad
 \eta=C_0 p^{-2/5}\sqrt{\log p},                           \tag{4}
$$

para qualquer constante $C_0$ fixada. Em cada faixa de candidatos, o mapa $x\mapsto rp/x$, com ou sem deslocamento de meio na variável, tem derivada de módulo $\asymp rL/p$ e amplitude $O(UrL/p)$. O conjunto em que sua distância a um inteiro é no máximo $\eta$ consiste de $O(1+UrL/p)$ intervalos de comprimento $O(\eta p/(rL))$. Dividindo o número de inteiros nesses intervalos pelo número de candidatos admissíveis, obtemos

$$
 O\!\left(\eta\left(1+\frac{p}{UrL}\right)+\frac{rL}{p}+\frac1U\right)
     =O\!\left(\eta\left(1+\frac{p}{UrL}\right)\right).
$$

A última igualdade usa $r\le R$. Os candidatos $t$ e $B$ variam independentemente. Com $V=p/(UL)$, a fração de pares proibidos pela união em $r$ é

$$
 O\bigl(\eta^2(R+V\log(2R)+V^2)\bigr)=o(1),
$$

pois $\eta^2\asymp p^{-4/5}L$ e $V^2\asymp p^{2/3}/L^2$. Fixe um par que evita (4). Para $r<0$, os módulos das duas distâncias fracionárias são os mesmos.

Ajuste $P_F(B)$ por $C(B)-T(t)$ em uma janela de largura $B^{9/10}$ centrada em $B$, e ajuste $P_F(p)$ por $T(t)-P(p)$ em outra, de largura $p^{9/10}$. Ambos os ajustes são pares e de tamanho $O(pU)$, pela escolha dos cortes e pelas parcelas de tamanho $O(p)$. O lema das trocas balanceadas continua válido nessa amplitude. Em cada metade da janela de largura $H_x=x^{9/10}$, basta executar $O(1+pU/H_x)$ trocas a distância $\asymp H_x$ e fazer a correção final par por três primos quase iguais, como no lema. Como $pU=o(H_x^2/(\log x)^4)$, essa quantidade é menor que os reservatórios de primos e compostos ásperos do lema. Use regiões estritamente afastadas do centro, com ajustes opostos nas duas metades. As janelas são disjuntas e contêm apenas alterações ímpares. Seus centros, e as vizinhanças de tamanho $O(H)$ perto de $p$ e $O(R\sqrt L)$ perto de $B$, mantêm a palavra genuína. A janela inferior começa acima de $t$, pois $B-t\asymp B/L\gg B^{9/10}$. [Lema das trocas e a correção final](../../RoughCompositeSwapsInShortWindows.md)

Agora $P_F(p)=T(t)=C_F(B)$. Num posto $0<|r|\le R$, o incremento de $P_F$ a partir de $p$ é genuíno, $rp+O(RW)$. Se existisse uma quase tripla de raio $p^{3/5}$ nesse posto, seus índices inferiores estariam a $O(R\sqrt L+1)$ em postos do centro. Isso segue da monotonicidade das duas somas inferiores e da presença de um não primo par a cada dois inteiros. Assim seus incrementos também se calculam com as palavras locais genuínas, e têm formas $Au+u^2/2$ e $Bv+O(v^2+|v|)$. A hipótese de erro $p^{3/5}$, juntamente com $RW+R^2L\ll p^{3/5}$, implicaria (4) com uma constante absoluta $C_0$ suficientemente grande. Isso contradiz a escolha do par. A construção delimita o que pode ser deduzido da igualdade central e das palavras locais, na escala de contagem existente. A unicidade para o conjunto genuíno dos primos segue em aberto.

## Controle inteiro

O exemplo $(t,B,p)=(31\,624,33\,348,105\,211)$ usa quatro trocas balanceadas do controle de quocientes. Um novo crivo reconstrói todas as somas no conjunto modificado, incluindo a igualdade central de valor $500\,054\,500$. Em cada um dos 24 postos não centrais até raio 12, o máximo das duas distâncias ao vizinho mais próximo excede $\lfloor p^{3/5}\rfloor=1\,030$. Seu mínimo é $2\,371$. As palavras genuínas em $[105\,019,105\,337]$ e $[33\,304,33\,390]$ cobrem todos os incrementos usados. As caixas com $Q=1$, $S=4$ também são recalculadas com frações exatas e os resíduos de massa correspondentes constam do relatório. [Exemplo original](../acoplamento-dos-primos/quotient-example.json) · [Verificador](check_local_transport.py) · [Relatório](controls.json)

    python -B check_local_transport.py

