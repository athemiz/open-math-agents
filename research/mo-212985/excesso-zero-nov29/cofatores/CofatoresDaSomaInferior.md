# Potências de primo com cofator até 60

Escreva $P(x)$ para a soma dos primos até $x$, $T(x)=x(x+1)/2$ e $C(x)=T(x)-P(x)$. Para **todo** $B>36\,200\,000\,000\,000$, se $C(B)=T(t)$, a soma prima genuína $P(B)$ não pode ter a forma $M\ell^a$ com $1\le M\le60$, $\ell$ primo e $1\le a\le1000$. Uma enumeração por inteiros e intervalos racionais deixou 14.642 candidatos na primeira cota e sete nas duas cotas quárticas. Limites explícitos para a diferença entre $P(B)$ e $\operatorname{li}(B^2)$ excluíram os sete. [Verificador](check_cofactors.py) · [Axler, Teoremas 1.1–1.3](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

A cobertura contínua até aquele corte registra três encontros inferiores nesta família. Em $B=9,34,989$ a soma prima superior no primeiro cruzamento excede a triangular em $0,5,446$, respectivamente. Portanto **28 é o único encontro triplo em toda a família**, sem restrição de altura. [Cobertura contínua](../../ContinuousCoverage36200.md) · [Arquivo dos cortes](../../cobertura_36t.json) · [Problema original](https://mathoverflow.net/questions/212985)

## Redução de todas as alturas a uma enumeração finita

Ponha $U=P(B)$, $h=B-t$, $J=B+t+1$ e $w=\log B$. A igualdade inferior dá $hJ=2U$, com $h<J$ e paridades opostas. Escreva $B_*=36\,200\,000\,000\,000$. Para $B>B_*$ vale $w>156/5=31{,}2$. Pelo limite inferior de Axler, $U>B^2/(2w)$, logo $h=2U/J>B/(2w)>60$. Se $\ell=2$, o fator ímpar de $hJ=2M2^a$ divide $M$ e, portanto, é no máximo 60. Isso exclui essa base para qualquer expoente acima de $B_*$.

Para $\ell$ ímpar, escreva $M=m\ell^e$ com $\ell\nmid m$ e $A=a+e$. Como $M\le60$, temos $e\le3$. Então

\[
(h,J)=(u\ell^i,v\ell^j),\qquad uv=2m,\qquad i+j=A,
\]

com $u,v$ de paridades opostas e $i,j\ge1$ porque $h,J>120$. De fato, $B/(2w)>w^3/48>120$ pelo termo de grau quatro da exponencial. As cotas quárticas de Axler, nas notações $z=T(B)/U$ e $R=J/h$, dão

\[
w-\frac{13}{25}<z<w-\frac12,\qquad
Z=\frac{R+2+1/R}{4}=z+\frac1{8U}.                 \tag{1}
\]

A primeira desigualdade decorre da multiplicação dos polinômios quárticos pela função recíproca, como no caso de cofator 1. A segunda é a identidade $(h+J)^2/(4hJ)=(2B+1)^2/(8U)$. Primeiro, $R>100$, pois se $1<R\le100$ então $Z\le(102+1/100)/4< w-13/25$. Em seguida $R=4z+1/(2U)-2-1/R>4w-4.09>120$. A cota superior de (1) dá $R<4w$. Como $v/u\le120$, segue que $j>i$. [Derivação das cotas recíprocas](../sinal-exato/PotenciaPrimaInferior.md)

Com $d=j-i$, temos $R=(v/u)\ell^d$. Além disso, $B<J\le120\ell^j<\ell^{j+5}$ e $j+5\le A+4$. Portanto, todo candidato satisfaz

\[
\ell^d <\frac{4u}{v}(A+4)\log\ell
       \le480(1007)\log\ell.                    \tag{2}
\]

Como $x/\log x$ é crescente para $x\ge3$ e $2^{23}>480(1007)\log(2^{23})$, todas as bases estão abaixo de $2^{23}$. Para cada $m,u,v,\ell,d$, basta permitir $d+1\le j\le\lfloor (1000+e_{\max}+d)/2\rfloor$, onde $e_{\max}$ é o maior $e$ com $m\ell^e\le60$. Dentre esses índices, uma janela mais curta segue de $0<Z-z<1/(4B_*)$ e da identidade

\[
W_0=j\log\ell+\log(v/2)+\log(1+1/R),\qquad
0<W_0-w=\log(1+1/(2B))<1/B_*.
\]

Como $R>120$, podemos usar $0<\log(1+1/R)<1/100$. Assim, para todo candidato,

\[
 Z+\frac{49}{100}-\frac1{4B_*}
 <j\log\ell+\log(v/2)
 <Z+\frac{13}{25}+\frac1{B_*}.                  \tag{3}
\]

O verificador usa (2) e (3) para enumerar os índices. Depois inclui a correção $\log(1+1/R)$, recupera $B=(h+J-1)/2$ exatamente e testa (1). Avalia também, por intervalos crescentes em $1/w$, a dupla cota explícita para $2U/B^2$. Os logaritmos são cercados por racionais de denominador $2^{80}$ usando a série de $2\operatorname{atanh}$, com cauda e arredondamentos controlados. [Aritmética dos intervalos](../sinal-exato/PotenciaPrimaInferior.md) · [Enumeração](check_cofactors.py)

## Exclusão dos sete remanescentes

Escreva $L(B)=2\operatorname{li}(B^2)/B^2$. Para cercá-lo, integre de $B$ a $B^2$ usando $x=B^2e^{-s}$, e ponha $F_n(w)=\sum_{k=0}^{n-1}k!/(2^k w^{k+1})$. A expansão geométrica do denominador $2w-s$ em $0\le s\le w$ dá, para $n=12$ e $w>31$,

\[
F_n(w)-\frac4{Bw}< L(B)<F_n(w)+\frac{2n!}{2^n w^{n+1}}+\frac4B.                \tag{4}
\]

O termo inicial $2\operatorname{li}(B)/B^2$ é positivo e menor que $4/B$. Para isso, $\operatorname{li}(e)>0$ pela série de $\operatorname{Ei}$, e $\operatorname{li}(2)<2$ pela mesma série, usando $0\le\gamma<1$ e $\log\log 2<0$. Como $\log2>1/2$, integrar de 2 a $B$ dá $\operatorname{li}(B)<2B$. A cauda de cada momento usado é $\int_w^\infty e^{-s}s^k\,ds=k!e^{-w}\sum_{r=0}^k w^r/r!$. Após normalizar, a soma das caudas é menor que $4/(Bw)$, pois $k/w<1/2$ e $\sum_{k\ge0}2^{-k}=2$. O resto geométrico é positivo e no máximo $2n!/(2^n w^{n+1})$ após integração.

Para transformar (4) em cotas da soma prima genuína, escreva $f(x)=x/\log x$, $D(x)=x-\theta(x)$. A soma parcial de Abel, para um inteiro $b_0\ge1500$, dá

\[
P(B)-\operatorname{li}(B^2)= K-f(B)D(B)+\int_{b_0}^{B}f'(x)D(x)\,dx,
\quad K=P(b_0)-\operatorname{li}(b_0^2)+f(b_0)D(b_0).              \tag{5}
\]

- **Até $10^{19}$.** Büthe prova $0<D(x)\le1.95\sqrt{x}$ para $1500\le x\le10^{19}$. Os dois termos variáveis de (5) têm sinais opostos e magnitudes no máximo $1.95B^{3/2}/w$, pois $f'>0$. Para $b_0=1500$ temos $|K|<10^7$ pelas cotas triviais $P(b_0)\le T(b_0)$, $0<\operatorname{li}(b_0^2)<2b_0^2$ e $0\le f(b_0)D(b_0)\le b_0^2$. A cota normalizada para $|2P(B)/B^2-L(B)|$ é $3.9/(w\sqrt B)+2\cdot10^7/B^2$. [Büthe, Teorema 2, (1.6) e (1.7)](https://arxiv.org/pdf/1511.02032#page=2)
- **Entre $6\cdot10^{21}$ e $e^{100}$.** Broadbent, Kadiri, Lumley, Ng e Wilk dão $|\psi(x)-x|<1.12\cdot10^{-9}x$ em $[e^{50},e^{100}]$, usando arredondamento para cima. Seu Corolário 2.1 implica $\theta(y)\le2y$. Logo $0\le\psi(x)-\theta(x)<4\sqrt{x}\log x$, pela soma de $\theta(x^{1/k})$ sobre $2\le k\le\log x/\log 2$. A função $\log x/\sqrt x$ decresce nessa faixa, e $200e^{-25}+1.12\cdot10^{-9}<5\cdot10^{-9}$. Assim $|D(x)|<5\cdot10^{-9}x$. Use $b_0=6\cdot10^{21}>e^{50}$ em (5). O módulo de $K$ é menor que $4b_0^2$. Cada termo variável tem módulo no máximo $5\cdot10^{-9}B^2/w$, dando a cota normalizada $2\cdot10^{-8}/w+8(b_0/B)^2$. [Broadbent et al., Tabela 8 e Corolário 2.1](https://arxiv.org/pdf/2002.11068#page=26)
- **Em toda a faixa pesquisada.** O Teorema 1.3 de Axler dá diretamente $|2P(B)/B^2-L(B)|<1/(2w^4)$. [Axler, Teorema 1.3](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

Os sete remanescentes do teste quártico e o limite inferior da margem de exclusão normalizada são os seguintes. Os rótulos $m,i,j,u,v$ vêm da fatoração inicial, e as margens já descontam o erro de (4) e o erro de estimação da soma prima genuína.

| $m$ | $\ell$ | $(i,j)$ | $(u,v)$ | Cota final | Margem pelo menos |
|---:|---:|:---:|:---:|:---|---:|
| 11 | 3433 | $(4,5)$ | $(22,1)$ | Büthe | $1.73\cdot10^{-7}$ |
| 14 | 3461 | $(3,4)$ | $(28,1)$ | Büthe | $1.11\cdot10^{-7}$ |
| 23 | 3 | $(26,34)$ | $(46,1)$ | Büthe | $1.37\cdot10^{-7}$ |
| 47 | 13687 | $(3,4)$ | $(94,1)$ | Büthe | $1.63\cdot10^{-7}$ |
| 50 | 80669 | $(17,18)$ | $(100,1)$ | Axler | $1.17\cdot10^{-11}$ |
| 52 | 38861 | $(8,9)$ | $(104,1)$ | Broadbent et al. | $1.86\cdot10^{-9}$ |
| 58 | 27691 | $(5,6)$ | $(116,1)$ | Broadbent et al. | $9.96\cdot10^{-9}$ |

## Uma exclusão para todo expoente

Acima do corte $B_*$, os argumentos até a identidade para $R$ independem da cota para $a$. Continuamos com $j>i\ge1$ e, por $\ell\nmid u$, temos

\[
2B+1=\ell^i(u+v\ell^d),\qquad
\ell^i=\ell^{v_\ell(2B+1)}=h/u>\frac{B}{240\log B}.
\]

Essa potência completa também divide $2t+1$, pois $2t+1=J-h$. Assim, qualquer solução com $\gcd(2B+1,2t+1)\le B/(240\log B)$ fica excluída da família $M\le60$ para **todo** expoente. A mesma exclusão vale se todo fator de potência prima completa de $2B+1$ for menor ou igual a esse limite. Não há duas potências primas completas distintas que o superem, pois $B>120\,000w^2$ para $w>31{,}2$ pelo termo $w^{10}/10!$ da exponencial, e então $(B/(240w))^2>2B+1$.

Com a única potência completa $g=\ell^i$ identificada, escreva $N=(2B+1)/g$. Cada escolha de $u\le120$ com $u\equiv N\pmod\ell$ determina no máximo um modelo. Para $N>u$, tire de $N-u$ a potência completa $\ell^d$ e chame o cofator de $v$. Exija $d\ge1$, $uv$ par com fatores de paridades opostas e $uv/2\le60$. Quando $\ell>120$, o resíduo determina no máximo um $u$ em todo o intervalo, logo no máximo um $t=B-u g$ a testar contra a soma genuína.

## Dados e reprodução

O relatório JSON guarda os inteiros dos sete modelos, os limites inferiores de suas margens e o recálculo dos três cortes pequenos. O diagnóstico rápido testa primalidade por divisão, soma os termos de cada prefixo a partir de 1 e procura a primeira soma prima que alcança cada alvo. A busca direta até $B=989$ produz os mesmos três cortes da família, com os seguintes cruzamentos. [Relatório](cofactor_report.json) · [Diagnóstico](cofactor_diagnostics.py)

| $B$ | $t$ | $P(B)$ | $C(B)$ | Primo anterior | Soma anterior | Primeiro primo acima ou no alvo | Sua soma |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 7 | 17 | 28 | 7 | 17 | 11 | 28 |
| 34 | 29 | 160 | 435 | 53 | 381 | 59 | 440 |
| 989 | 911 | 74.139 | 415.416 | 2459 | 413.395 | 2467 | 415.862 |

De dentro deste diretório, execute `python -B cofactor_diagnostics.py` para conferir o relatório. O diagnóstico usa `Decimal.ln` com arredondamento certificado para cercar o logaritmo do inteiro $B$ diretamente nos sete modelos. O verificador principal monta os intervalos a partir dos logaritmos dos fatores. Use `python -B cofactor_diagnostics.py --regenerate` para repetir a enumeração e reconstruir o JSON, ou `python -B check_cofactors.py` para repetir a enumeração e conferir os 21 encontros da cobertura arquivada. [Documentação de `Decimal.ln`](https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln)
