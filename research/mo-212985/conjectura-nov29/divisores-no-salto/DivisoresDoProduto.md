# Quantos produtos quadrados cabem na travessia prima

Seja $Y=T(t)=T(B)-P(B)>0$ um encontro inferior genuíno com $B>36\,200\,000\,000\,000$. Ponha $U=P(B)$, $h=B-t$, $J=B+t+1$, $N=2U=hJ$, $w=\log B$ e

\[
 H(S)=(8S+1)(8(S+U)+1).
\]

Se $p$ é o primeiro primo com $P(p)\ge Y$, trechos da travessia superior incluem massas inteiras entre os dois prefixos genuínos $P(p)-p$ e $P(p)$. **Em toda essa travessia fechada, há menos de $w+2$ inteiros $S$ com $H(S)$ quadrado.** Assintoticamente o número é no máximo

\[
 \left(\frac{4}{11\log 2}+o(1)\right)w.
\]

A cota vale para toda fatoração de $U$. Em qualquer subintervalo de comprimento no máximo $p/w^\delta$ com $\delta>0$ fixo, a cota é $O_\delta(w/\log w)$. Além disso, cada parte livre de quadrados dos dois fatores de $H(S)$ pode ocorrer no máximo uma vez na travessia. A parte igual a $1$ ocorre exatamente em $Y$. [Enumeração exata anterior](../classes-nos-vizinhos/IsolatingTheTarget.md)

## A largura da faixa de divisores

Escreva $A(S)$ para o menor dos fatores positivos de produto $N^2$ e soma $8S+2N+1$. Quando $H(S)$ é quadrado, ambos são inteiros. A fórmula é $A(S)=(8S+2N+1-\sqrt{H(S)})/2$ e $A(Y)=h^2$. No intervalo $|S-Y|\le B^2/1000$, a cota anterior dá $0<-A'(S)<0.6/w^2$. Portanto, na travessia fechada, os $A(S)$ pertencem a um intervalo de comprimento $\Delta<0.6p/w^2$. [Cota da derivada](../classes-nos-vizinhos/IsolatingTheTarget.md)

O primeiro cruzamento tem $p<1.05B\sqrt w$. De fato, a cota $p\le 2B\sqrt w$ segue da estimativa inferior de Axler em $\lfloor2B\sqrt w\rfloor$, que já dá soma prima superior a $T(B)$. Para o refinamento, temos $p>B$ pois $Y>U$, e $P(p)<Y+p$. A estimativa inferior de Axler dá $p^2<2P(p)\log p$. Logo

\[
 p^2<(B(B+1)+2p)\log p<1.001\,B^2\cdot1.08w,
\]

onde $\log p\le w+\log 2+(\log w)/2<1.08w$ para $w>31.2$. A mesma faixa dá $B>1000(1+4\sqrt w)$, por exemplo pelo termo $w^5/5!$ de $e^w$. Assim a travessia está na faixa de validade da derivada e $\Delta<.63B/w^{3/2}$. Temos $h>B/(2w)$, $\sqrt N<1.01B/\sqrt w$ pela cota $T(B)/U>w-.52$, e $A_{\min}\ge h^2-\Delta>.999h^2$. Em particular

\[
 \frac{4 A_{\min}}{\Delta\sqrt N}>\frac{.999}{1.01\cdot.63}>\frac32 . \tag{1}
\]

Se houver só um divisor, toma-se uma largura positiva com essas mesmas cotas. O quadro assintótico vem de $p\sim B\sqrt w$, $h\sim B/(2w)$ e $-A'(S)\sim1/(2w^2)$ uniformemente para $|S-Y|\le p$. O primeiro equivalente segue de $P(p)=Y+O(p)$ e soma parcial do teorema dos números primos, e o último da derivada exata. Para a largura de imagem da travessia temos então $4A_{\min}/(\Delta\sqrt N)=2+o(1)$. [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

## Determinante para cada paridade

Ponha $v=v_2(N)\ge1$ e $N_0=N/2^v$. Como os fatores inteiros têm soma ímpar, o par é de paridades opostas e o fator par contém exatamente $2^{2v}$. O fator ímpar é $1\pmod8$: se $v=1$ o fator par e $2N$ são ambos $4\pmod8$, e se $v\ge2$ são ambos zero módulo 8. Retire $2^{2v}$ do fator par. Os dois fatores normalizados $a,d$ são ímpares, $ad=N_0^2$ e ambos são $1\pmod8$. Para cada paridade de $A(S)$, o fator normalizado correspondente é $a=A(S)$ ou $a=A(S)/2^{2v}$. Ele varia numa faixa de comprimento $D_a$ e menor valor ao menos $a_0$, com $a_0/D_a=A_{\min}/\Delta$ se forem usadas as faixas provenientes de todo o intervalo de $S$.

Escolha $m=2k+1\ge3$ dos pares normalizados de uma mesma paridade e escreva $D=\binom m2=km$. A matriz com linhas $(d_i^k,\ldots,d_i,1,a_i,\ldots,a_i^k)$ tem determinante inteiro não nulo de módulo

\[
 \mathcal D=\frac{N_0^{k(k+1)}}{\prod_i a_i^k}\prod_{i<j}|a_j-a_i|.
\]

Substituir $d_i=N_0^2/a_i$, tirar as potências de $N_0$ das colunas e multiplicar a linha $i$ por $a_i^k$ dá a identidade de Vandermonde. O denominador é ímpar. Como $a_i=1+8z_i$ com $z_i\in\mathbb Z$, a valuação diádica do produto de diferenças é pelo menos

\[
 3D+\sum_{j=1}^{m-1}v_2(j!)=4D-\sum_{j=1}^{m-1}s_2(j),
\]

onde $s_2(j)$ conta os dígitos iguais a 1 na expansão binária. De fato, a matriz de coeficientes binomiais $\binom{z_i}{j}$ de graus $0\le j<m$ tem determinante inteiro e é obtida da matriz de Vandermonde com divisão do determinante por $\prod_{j=1}^{m-1}j!$. Aqui $z_i\ge0$. [Determinantes mistos de divisores](https://www.numdam.org/article/JTNB_2000__12_1_87_0.pdf)

Para o limite superior de Vandermonde, troque os monômios por polinômios mônicos no mesmo intervalo. Para grau $j\ge1$ escolha $2(D_a/4)^jT_j(2(x-a_0)/D_a-1)$, em que $T_j$ é o polinômio de Chebyshev, e mantenha o grau zero como $1$. A norma de cada coluna é no máximo $2\sqrt m(D_a/4)^j$, com $\sqrt m$ no grau zero. Por Hadamard,

\[
 \prod_{i<j}|a_j-a_i|\le m^{m/2}2^{m-1}(D_a/4)^D.
\]

Juntando os limites e tomando a raiz de ordem $k$, vem

\[
 m\log\left(\frac{64a_0}{D_a\sqrt{N_0}}\right)
 \le \tfrac12\log N_0+O(\log m). \tag{2}
\]

O erro é absoluto, pois $\sum_{j<m}s_2(j)=O(m\log m)$. Assintoticamente o argumento do logaritmo é ao menos $32\sqrt2+o(1)$, pelo equivalente após (1) e $v\ge1$. Como $\tfrac12\log N_0\le w$, primeiro segue $m=O(w)$ e depois o limite $(2/(11\log2)+o(1))w$ por paridade. Se a quantidade for par, descarte um ponto, ao custo de somar um à cota final para a paridade. Em uma subfaixa de largura $p/w^\delta$ na coordenada $S$, o argumento do logaritmo em (2) aumenta pelo menos por um fator de ordem $w^\delta$, dando $O_\delta(w/\log w)$.

Para a cota explícita, use apenas $|\mathcal D|\ge8^D$. Então (1) dá $32a_0/(D_a\sqrt{N_0})>12\sqrt2>16$ e a desigualdade correspondente é

\[
 m\log16 < w+\tfrac32\log m+2\log2.
\]

Para $w>31.2$, isso implica $m<w/2$. Com efeito, a função do lado esquerdo menos os termos em $m$ estritamente cresce para $m\ge w/2$, e em $m=w/2$ a diferença com $w+2\log2$ é positiva. Basta usar $\log16>2.76$ e $\log(w/2)<\log(16)+(w-32)/31.2$ para $w\ge32$, ou conferir a partir de $31.2$ pela derivada de $(\log16/2-1)w-(3/2)\log(w/2)-2\log2$. Assim cada paridade contém menos de $w/2+1$ massas, dando o limite explícito.

## A parte livre de quadrados e um passo primo

Se $A=d a^2$ e seu parceiro é $D=d b^2$ com $d$ livre de quadrados, então $N=dab$ e

\[
 8S+1=A+D-2N=d(b-a)^2,\qquad 8(S+U)+1=A+D+2N=d(b+a)^2.
\]

Portanto $d$ é exatamente a parte livre de quadrados dos dois fatores. Como $|A-h^2|<.63B/w^{3/2}<h/2$ e $h>1$, dois valores da forma $d a^2$ para o mesmo $d$ não podem ocorrer nessa faixa. Com efeito, a diferença de dois consecutivos seria ao menos $2\sqrt{d(h^2-h/2)}+d>h$, enquanto a largura da faixa é menor que $h$. Isto também mostra que $d=1$ só ocorre no alvo.

Há um teste adicional para os **passos primos exatos**. Em um triplo $Y=P(p)$, tome $r=p$ no lado anterior e $r=p_+$ no lado posterior, sendo $p_+$ o sucessor primo de $p$. Se $H(Y-r)$ ou $H(Y+r)$ é quadrado, ponha $e=|A(Y\pm r)-h^2|$, $c=\gcd(e,h^2)$, $s=e/c$ e $R=h^2/c$. Então

\[
 s\mid 8,\qquad e=sc,\qquad c\mid h^2,\qquad e\sim h/\sqrt w . \tag{3}
\]

Para provar a divisibilidade, no caso anterior os fatores são $h^2+e$ e $J^2-8r-e$. Seu produto é $h^2J^2$, logo $sJ^2=(8r+e)(R+s)$. No caso posterior obtém-se $sJ^2=(8r+e)(R-s)$ a partir dos fatores $h^2-e,J^2+8r+e$. Em ambos, $\gcd(R,s)=1$, logo $s\mid8r+e$ e $s\mid8r$. Para $w$ suficientemente grande $0<e<r$, e $r$ é primo, o que dá $s\mid8$. O equivalente de $e$ vem da derivada no intervalo $[Y-r,Y+r]$ e de $p_+/p\to1$.

Se $h$ é ímpar, (3) exige $s=1$ ou $s=8$. Quando $s$ é par, $A$ é ímpar e $A\equiv h^2\equiv1\pmod8$, o que dá $8\mid e$ com $c$ ímpar. Se $h$ é par e $e$ par, $A$ é par e precisa ter a valuação diádica de $h^2$, de modo que $v_2(e)>2v_2(h)$. Uma valuação menor daria a própria valuação de $e$ em $A$, e uma igual cancelaria módulo 2.

Em toda a faixa $B>36.2$ trilhões temos $8<e<h$ e, mais precisamente,

\[
 .44 B/w^{3/2}< e <1.26B/w^{3/2}.
\]

De fato $p>.95B\sqrt w$, por $p^2=2Y[T(p)/P(p)]p/(p+1)$, $Y>.47B^2$ e $T(p)/P(p)>.98w$. Também $r<2p$ por Bertrand. A derivada $-A'(S)$ é $2(8U)^2$ dividido pelo quadrado da soma das raízes de $8S+1$ e $8(S+U)+1$ vezes o produto dessas raízes. Para $|S-Y|\le2p$ as raízes são inferiores a $2.02B$ e $8U>4B^2/w$. Isso dá $-A'(S)>.47/w^2$. O limite superior $.6/w^2$ da primeira seção dá o outro lado. Enfim $B/(2w)<h<.52B/w$ dá $8<e<h$.

Se $h$ é primo, $e<h$ exige $c=1$, contradizendo $8<e$ e $s\mid8$. Se $h$ é potência de 2, $e<h$ implica que $e$ é ímpar pela restrição de valuação, e novamente $c=1$ dá $e=1$. Portanto, **num triplo com $h$ primo ou potência de 2, ambos os vizinhos primos dão produtos não quadrados**, em qualquer altura. O único triplo coberto abaixo da faixa é 28, onde as massas vizinhas 17 e 41 dão produtos $137\cdot273$ e $329\cdot465$. Se $h=\ell^a$ é potência de primo ímpar, escreva $c=\ell^j$. Temos $a>j$ e $\ell^{a-j}=s h/e$. Então $\ell<10\sqrt w$ explicitamente, e $\ell\le(8+o(1))\sqrt w$ pela forma assintótica, são necessários para um único vizinho quadrado. A restrição vale independentemente da fatoração de $J$.

Execute `node check_divisors.js` neste diretório para a auditoria aritmética. O programa conferiu o determinante e seus limites em seis conjuntos de 3 a 31 divisores, a normalização em 3.462 produtos quadrados de modelos com $2U\le1600$ e o teste de divisibilidade em 148 passos primos desses modelos. O controle em 28 é recalculado a partir dos primos genuínos. [Verificador](check_divisors.js) · [Cobertura contínua](../../ContinuousCoverage36200.md)

## Isolamento maior fora de janelas de altura

Ponha $W=\log X$, $F=W^{3/5}(\log W)^{-1/5}$ e fixe $0<2\delta<a<0.212579$. Há uma união de intervalos que contém no máximo $X\exp(-(a-2\delta-o(1))F)$ inteiros em $[X,2X]$, fora da qual **todo encontro inferior verdadeiro tem $H(S)$ quadrado apenas em $Y$ no raio $|S-Y|\le\exp(\delta F)$**. Isto é uma localização em altura de possíveis produtos próximos.

Com $z=S-Y$ e $e=h^2-A(S)$ agora assinado, a identidade do produto dá $eJ^2=(h^2-e)(8z+e)$. Para $S\ne Y$, a derivada e a integralidade dão $1\le |e|\le\exp(\delta F)$. Portanto

\[
 \left|\frac{8z+e}{e}-\left(\frac Jh\right)^2\right|
 =\left|\frac{J^2}{h^2-e}-\frac{J^2}{h^2}\right|
 \ll \frac{w^2|e|}{h^2}.
\]

Seja $R_*(w)$ a aproximação suave de $J/h$ dada na nota sobre dois cortes na lacuna. A estimativa de Bellotti com um coeficiente ligeiramente maior que $a$ permite absorver o fator $w$ ao quadrar $R_*$, dando $|(J/h)^2-R_*(w)^2|\ll e^{-aF}$. O erro acima da mudança do divisor também é menor que $e^{-aF}$. Logo $R_*(w)^2$ está a distância $O(e^{-aF})$ de uma fração com denominador até $\exp(\delta F)$. Na faixa $[W,W+\log2]$, a derivada de $R_*^2$ é da ordem de $W$, e os valores percorrem comprimento $O(W)$. Há $O(W\exp(2\delta F))$ frações para testar e cada uma dá um intervalo de comprimento $O(Xe^{-aF}/W)$ para $B$. A soma dos comprimentos mais o número de intervalos dá a cota. [Aproximação suave em uma lacuna](DoisCortesNaLacuna.md) · [Bellotti, estimativa na p. 3](https://arxiv.org/pdf/2306.10680#page=3)
