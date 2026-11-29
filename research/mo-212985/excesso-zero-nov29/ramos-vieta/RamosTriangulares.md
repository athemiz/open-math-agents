# Ramos dos restos triangulares até \(n=10^6\)

Se $36\,200\,000\,000\,000<B\le \exp(500003/2)$ e $C(B)=T(t)$, então $P(B)$ não divide $T(t)-A$ para nenhum triangular $0\le A\le1000$. A enumeração verifica todos os ramos de Vieta com $122\le n\le10^6$, $n\equiv2\pmod4$ e $g\in\{1,3,\ldots,89\}$. Dos 17.648 modelos que passam pela primeira cota, somente $(n,g,m)=(202,83,9)$ passa pelas quárticas. Uma cota da soma prima genuína exclui esse último ramo. [Parametrização dos restos](../saltos-vieta/SignedRemainders.md) · [Exclusão dos demais terminais da descida](../restos-finitos/RestosAteMil.md) · [Verificador](check_branches.py)

## Corte e índice de recorrência

Escreva $B_*=36\,200\,000\,000\,000$, $U=P(B)$, $Y=C(B)=T(t)=kU+A$ e $w=\log B$. Os limites de Axler dão $w-0.52<T(B)/U<w-0.50$ para $B>B_*$. Como $h=B-t>0$ e $J=B+t+1>B$, temos $U=hJ/2>B/2$. Então

\[
k=\frac{T(B)}U-1-\frac AU >31.2-1.52-\frac{2000}{B_*}>29.
\]

Logo $n=4k+2\ge122$. A classificação da descida para $|A|\le1000$ dá $g^2=8A+1$. Dividir a equação dos fatores por $g^2$ reduz o termo constante a 1. Nesse caso a descida padrão termina em $(1,n)$, e inverter os passos dá $h=gF_m(n)$, $J=gF_{m+1}(n)$ para algum $m\ge1$. A sequência é definida por $F_0=0$, $F_1=1$, $F_{j+1}=nF_j-F_{j-1}$. O maior triangular no intervalo é $T(44)=990$, de modo que $g\le89$. [Cotas recíprocas de Axler](../sinal-exato/PotenciaPrimaInferior.md) · [Descida padrão](../saltos-vieta/SignedRemainders.md)

Ponha $\lambda=(n+\sqrt{n^2-4})/2$ e $L=(1+\lambda)/(2\sqrt{n^2-4})$. A fórmula fechada da recorrência dá

\[
B+\tfrac12=gL\lambda^m(1-\lambda^{-2m-1}),\qquad
W_0=\log g+\log L+m\log\lambda .
\]

Para $n\ge122$, temos $\lambda>121$ e $L<1$. Assim $B<g\lambda^m$ e $\xi=\lambda^{-2m-1}<66/B^2<1/(4B)$. Portanto

\[
0<W_0-w=-\log(1-\xi)+\log(1+1/(2B))<1/B .
\tag{1}
\]

Se $z_0=(n+2)/4$, então $T(B)/U=z_0+A/U$ e $0\le A/U<2000/B$. Em particular $w>n/4+1$, o que dá $B>2^{n/4}$. Junto com $B>B_*>2^{45}$, isso permite usar $B^{-1}<\delta=2^{-\max(45,\min(100,\lfloor n/4\rfloor))}$. As duas cotas recíprocas e (1) agora impõem

\[
\frac n4+1<W_0<z_0+\frac{13}{25}+2001\delta .                  \tag{2}
\]

Para cada $(n,g)$, (2) limita diretamente o possível inteiro $m$. Os limites racionais para $\sqrt{n^2-4}$ vêm da raiz quadrada inteira após escalar por $2^{128}$. Os logaritmos têm limites racionais de denominador $2^{80}$ obtidos pela série de $2\operatorname{atanh}$. Depois da primeira seleção, aplicamos as cotas quárticas de Axler a $w\in[W_0-\delta,W_0]$ e a

\[
\frac1{z_0+2000\delta}\le\frac{2U}{B^2}=\frac{1+1/B}{z_0+A/U}\le\frac{1+\delta}{z_0}.
\]

Esses intervalos eliminam modelos sem construir os inteiros possivelmente muito grandes $F_m(n)$. A recorrência inteira é calculada para todo modelo que passa pelo teste quártico. [Logaritmos racionais e cotas explícitas](../sinal-exato/PotenciaPrimaInferior.md) · [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

## Último modelo e a soma prima genuína

No único modelo que passa pelo teste quártico, $g=83$ dá $A=T(41)=861$ e $n=202$ dá $k=50$. O cálculo exato da recorrência dá

\[
B=23349091782363540006288,\quad t=23119045859044116173541,\quad
U_{\mathrm{modelo}}=5344902814325848955594610281160649437446505.
\]

Para $B\ge10^{19}$, Büthe dá $0<x-\theta(x)\le1.95\sqrt x$ em $1500\le x\le10^{19}$, e a tabela 14 de Broadbent, Kadiri, Lumley, Ng e Wilk dá $|x-\theta(x)|<2\cdot10^{-8}x$ em $x>10^{19}$. Assim $|x-\theta(x)|\le2\cdot10^{-8}B$ em todo $[1500,B]$. A soma parcial de Abel com peso crescente $f(x)=x/\log x$ limita tanto o termo do extremo quanto a integral por $2\cdot10^{-8}B^2/w$. A contribuição do extremo inicial tem módulo menor que $10^7$. Obtemos

\[
\left|\frac{2P(B)}{B^2}-\frac{2\operatorname{li}(B^2)}{B^2}\right|
\le \frac{8\cdot10^{-8}}w+\frac{2\cdot10^7}{B^2}.
\]

Usamos a expansão de doze termos $\sum_{j=0}^{11}j!/(2^j w^{j+1})-4/(Bw)$ como limite inferior rigoroso de $2\operatorname{li}(B^2)/B^2$. O limite para $2P(B)/B^2$ ultrapassa $2U_{\mathrm{modelo}}/B^2$ por pelo menos $5.86\cdot10^{-8}$. Portanto o modelo exige uma soma prima inferior à genuína. [Büthe, Teorema 2](https://arxiv.org/pdf/1511.02032#page=2) · [Broadbent et al., Tabela 14](https://arxiv.org/pdf/2002.11068#page=31) · [Expansão de $\operatorname{li}$ e soma parcial](../cofatores/CofatoresDaSomaInferior.md)

O próximo $n$ após a faixa enumerada com $n\equiv2\pmod4$ é $1\,000\,002$, que exigiria $w>n/4+1=500003/2$. Isso dá o limite de corte do enunciado. A exclusão acima de $B_*$ usa apenas a igualdade inferior genuína. Com a classificação que exclui os restos não triangulares acima de $B_*$ e a busca contínua até $B_*$, segue que **28 é o único encontro triplo com algum resto assinado $|A|\le1000$ para $B\le\exp(500003/2)$**. [Classificação dos restos](../restos-finitos/RestosAteMil.md) · [Cobertura anterior](../../ContinuousCoverage36200.md)

Neste diretório, execute `python -B check_branches.py`. Use `--max-n 10000` para o teste curto, que encontra 266 modelos pela primeira cota, um pelas quárticas e nenhum após a comparação com a soma prima.
