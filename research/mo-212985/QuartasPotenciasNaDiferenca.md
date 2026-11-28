# Quartas potências na diferença das somas

Seja $P(x)=\sum_{\ell\le x,\ \ell\text{ primo}}\ell$. Considere um encontro $Y=P(p)=T(t)=T(B)-P(B)$, com $p$ primo, $B$ não primo e $T(n)=n(n+1)/2$. Escreva $U=P(B)$ e $w=\log B$. Suponha $Y-U=2r^4$, onde $r\ge1$ é inteiro, e ponha $v=2r$ e $N=v^4+1$. As cotas explícitas abaixo valem para $w\ge30$. O encontro conhecido $Y=28$ tem $Y-U=11$.

## Fatoração exata

Ponha $x=2t+1$, $y=2B+1$, $u=2x-y$, $z=y-x$ e $A=v^2+1$. Como $y^2-x^2=8U$, temos

$$
N=2x^2-y^2=u^2-2z^2=A^2-2v^2,
\qquad \gcd(u,z)=\gcd(x,y),\qquad \gcd(A,v)=1.
$$

Para $J_\pm=uA\pm2zv-N$, a expansão dá

$$
J_+J_-=N(u-A)^2,
\qquad J_\pm(J_\pm+2N)=2(Az\pm uv)^2. \tag{1}
$$

Quando $u>0$ e $z>v\ge0$, temos $u>A>0$, $uA>2zv$ e $Az>uv$, a última por $A^2z^2-u^2v^2=N(z^2-v^2)>0$. Pela segunda identidade em (1), $uA-2zv>N$. Logo $0<J_-\le J_+$.

Defina $F_\pm=\gcd(N,J_\pm)$ e $g=\gcd(u,z)$. Para cada ℓ primo com $\ell^e\parallel N$, seja $m=v_\ell(g)$. Todos esses primos são ímpares, e $A,v$ são unidades módulo ℓ. Se $m=0$, a igualdade $u^2\equiv2z^2\pmod\ell$ torna $u,z$ unidades. Como $J_+-J_-=4zv$, no máximo um $J_\pm$ é divisível por ℓ. Pela primeira identidade em (1), esse lado contém $\ell^e$. Se $m>0$, temos $2m\le e$ e $u-A\not\equiv0\pmod\ell$. Os dois $J_\pm$ são múltiplos de $\ell^m$. Após dividir por $\ell^m$, o termo $N/\ell^m$ desaparece módulo ℓ. Os dois resultados não se anulam simultaneamente, pois a matriz com linhas $(A,2v)$, $(A,-2v)$ é invertível módulo ℓ, e pelo menos uma das coordenadas $u/\ell^m,z/\ell^m$ é unidade. Assim as duas valorações exatas são $m,e-m$, em alguma ordem. Concluímos

$$
F_+F_-=N,\qquad \gcd(F_+,F_-)=g,\qquad
\gcd(F_+/g,F_-/g)=1. \tag{2}
$$

Há também $J_\pm=\delta F_\pm R_\pm^2$, com $R_\pm$ inteiros positivos e um mesmo $\delta\in\{1,2\}$. Com efeito, para um primo ímpar fora de $N$, (1) força valoração par em $J_\pm$ se o primo o divide. Para $\ell^e\parallel N$, só resta verificar o caso $v_\ell(J_\pm)>e$, quando $v_\ell(J_\pm+2N)=e$ e $v_\ell(J_\pm)-e$ é par. Para o primo 2, escreva $J_\pm=2k_\pm$. Temos $k_\pm(k_\pm+N)=2((Az\pm uv)/2)^2$, pois $z,v$ são pares. Se $k_\pm$ é ímpar, $v_2(J_\pm)=1$. Se $k_\pm$ é par, $v_2(k_\pm)$ é ímpar e $v_2(J_\pm)$ é par. Como $k_+-k_-=2zv$ é par, a parte livre de quadrado residual é a mesma nos dois lados. Em particular, $u-A=\delta R_+R_-$.

## Tamanho dos fatores

Para $w\ge30$, $w-1<T(B)/U<w+1$. Com $D=2U/B^2$, as duas cotas publicadas dão $D>1/w$ e $D<1/w+1/(2w^2)+1/(2w^3)+53/(40w^4)$. A cota superior implica $(w-1)D<1$, e a inferior implica $T(B)/U<w(1+1/B)<w+1$. [Axler, teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf).

Da identidade $N=y^2-16U$ seguem $N>.93y^2$, $y/\sqrt N<1.04$ e $x/y>.9$. Em particular, $u>0$ e $v=(N-1)^{1/4}>\sqrt B$. Ademais,

$$
\frac{z}{\sqrt N}
=\frac{y^2-1}{(x+y)\sqrt N\,(T(B)/U)}
<\frac{1.04}{1.9(w-1)}<\frac{.60}{w},\qquad
\frac{v}{\sqrt N}<\frac1v<\frac{.01}{w}.
$$

Para verificar a ordem estrita $z>v$, observe que $y/x-1>1/[6(w+1)]$, pois $(y/x)^2-1=8U/x^2>1/[2(w+1)]$ e $y/x+1<3$. Para a representação de referência $x_0=A+v=v^2+v+1$, $y_0=A+2v=(v+1)^2$, temos $y_0/x_0-1=v/x_0<1/v<1/[6(w+1)]$. Com $N>0$ fixo, a razão $(\sqrt{N+2z^2}+2z)/(\sqrt{N+2z^2}+z)$ é estritamente crescente para $z\ge0$. Portanto $z>v$ e $J_->0$. Usando $\sqrt{1+2s}\le1+s$ para $s\ge0$, obtemos

$$
\frac{J_+}{N}
\le\frac{(z+v)^2}{N}+\frac{z^2v^2}{N^2}
<\frac{1}{2w^2}.
$$

Como cada $F_\pm\le J_\pm$, por (2) cada $F_\pm>N/(N/(2w^2))=2w^2$. Em particular, $N$ é composto. Pela expansão de $P(B)$, $z=(1+O(1/w))B/w$, $N\sim4B^2$ e $v\asymp\sqrt B=o(z)$. Aplicando Taylor a $uA=\sqrt{(N+2z^2)(N+2v^2)}$ obtemos $J_\pm\sim z^2\sim N/(4w^2)$. Assim $\min(F_+,F_-)\ge(4-o(1))w^2$. [Axler, equação (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf).

Se $K=N/\ell^e$ é o cofator de uma potência prima exata, (2) dá $\ell^m K\ge\min(F_+,F_-)$. Isso dá $K>2w^2$ e $K\ge(4-o(1))w^2$ quando $m=0$, incluindo $e=1$. Também temos $N/g^2\ge N/z^2=(4-o(1))w^2$, já que $z>0$ e $g\mid z$. Em particular, as duas mesmas cotas para $K$ valem quando $2m=e$, usando $N/\ell^{2m}\ge N/z^2>2w^2$.

Na primeira fatoração proposta, $F=yx_0-y_0x$ e $G=yx_0+y_0x-2N$ satisfazem $FG=N(x^2-x_0^2-2F)$. Temos $x/\sqrt N=1+1/(2w)+O(w^{-2})$ e $y/\sqrt N=1+1/w+O(w^{-2})$. Como $x_0/\sqrt N,y_0/\sqrt N=1+O(v^{-1})$, as constantes de $F/N$ e $G/N$ em ordem $1/w$ são $1/2$ e $3/2$, respectivamente.

## Cofator fixo e potências primas

Cada primo ℓ que divide $v^4+1$ satisfaz $\ell\equiv1\pmod8$, pois $v$ tem ordem multiplicativa 8 módulo ℓ. Além disso, $v^4+1$ nunca é potência própria para $v\ge2$, pelo teorema de Mihăilescu aplicado às potências consecutivas $v^4$ e $v^4+1$. Juntamente com o caso primo excluído acima, isso exige pelo menos dois primos distintos. Para $N$ livre de quadrados, (2) é uma fatoração coprima em dois inteiros maiores que $2w^2$. [Mihăilescu, demonstração da conjectura de Catalan](https://doi.org/10.1515/crll.2004.048).

Existe um limite efetivo para $B$ em função de qualquer teto $K_0$ para $K$. O caso $e=1$ já foi tratado. Para $e\ge2$, fixado $K\le K_0$, aplicam-se os teoremas de Bérczes, Evertse e Győry a $v^4+1=K\ell^e$ sobre ℚ, com apenas o lugar infinito. O polinômio tem grau quatro e quatro raízes simples, o coeficiente $K$ é não nulo e a base ℓ é maior que 1. O Teorema 2.3 limita o expoente $e$ para $e\ge3$. Os Teoremas 2.1 e 2.2 limitam a altura logarítmica $h(v)=\log v$ para cada $e\ge3$ e $e=2$, respectivamente. Uma cota para $v$ dá outra para $B$, pois $v>\sqrt B$. [Bérczes–Evertse–Győry, teoremas 2.1–2.3](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf).

Uma cota uniforme, ainda mais fraca que $w^2$, vale mesmo no ramo $0<m<e/2$. Em ℤ[i], os fatores $v^2+i,v^2-i$ são coprimos, pois qualquer divisor comum divide $2i$ e a norma $v^4+1$ é ímpar. Escolhendo π acima de ℓ que divide $v^2+i$, a fatoração única dá $v^2+i=\kappa\pi^e$, com normas de κ e π iguais a $K$ e ℓ. Para $\alpha=\kappa/\overline\kappa$ e $\beta=\pi/\overline\pi$, escolha os logaritmos principais e um inteiro $j=O(e)$ para que

$$
0\ne\Lambda=\log\alpha+e\log\beta+2j\log(-1)=2i\arctan(v^{-2}).
$$

Os valores absolutos dos logaritmos são no máximo π, e as alturas de α e β são no máximo $\log K$ e $\log\ell$. Omita termos de logaritmo zero. A forma não nula e o corpo complexo fixo ℚ$i$ satisfazem o Corolário 2.3 de Matveev, com $B^*=O(e)$ na notação dele. Portanto

$$
e\log\ell\le\log N
=-2\log|\Lambda|+O(1)
\ll\log(2K)\log\ell\log(2e).
$$

Daí $e\ll\log(2K)\log\log(3K)$, invertendo a função $e/\log(2e)$. [Matveev, Corolário 2.3, versão complexa](https://www.mathnet.ru/eng/im314).

Para $e\ge3$, o Teorema 2.1 dá $\log v\le24^{896e^3}\exp(512e^2\log K)$. Para $e=2$, o Teorema 2.2 dá $\log v\le16^{212\cdot256}K^{50\cdot256}$. Portanto $\log\log v\ll[\log(2K)\log\log(3K)]^3$ para $e\ge2$. Usando $v>\sqrt B$ e invertendo, obtemos, com $c>0$ efetivo e $B$ suficientemente grande,

$$
K\ \ge\ \exp\!\left(c\,\frac{(\log\log B)^{1/3}}{\log\log\log B}\right).
$$

O caso $e=1$ já fornece uma estimativa superior a essa. Em particular, se o número de primos distintos de $N$ ficar limitado, a segunda maior potência prima exata de $N$ tende a infinito com $B$. Esta estimativa usa a altura logarítmica e, por isso, envolve $\log\log v$, enquanto a cota $(4-o(1))w^2$ é provada acima nos ramos $m=0$ e $2m=e$. [Bérczes–Evertse–Győry, equações (2.4) e (2.6)](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf).

Se $e$ é múltiplo de um inteiro fixo $q\ge2$, podemos aplicar diretamente a cota de altura com expoente $q$ e base $\ell^{e/q}$. Isso dá $K\gg_q w^{1/(512q^2)}$ para $q\ge3$ e $K\gg w^{1/12800}$ para $q=2$. [Bérczes–Evertse–Győry, equações (2.4) e (2.6)](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf).

## Transporte a outros discriminantes

Para um encontro qualquer, seja $N=8(Y-U)+1>0$ e suponha haver uma representação primitiva $A^2-2v_0^2=N$, com $A>0$, $\gcd(A,v_0)=1$ e $0\le v_0\le\rho z$ para uma constante fixa $\rho<1$. Os primos de $N$ são ímpares e nenhum divide $A v_0$, salvo o caso trivial $N=1$. A prova de (1)–(2) aplica-se com $v_0$ no lugar de $v$. Uniformemente,

$$
J_\pm=(z\pm v_0)^2+O((z+v_0)^4/N),\qquad
\min(F_+,F_-)\ge\left(\frac4{(1+\rho)^2}-o(1)\right)w^2.
$$

A constante 4 reaparece quando $v_0=o(z)$. O raciocínio exclui todo $N$ primo nessa classe, obriga os dois fatores mesmo para um encontro imprimitivo e dá a cota para o cofator de qualquer potência prima que não compartilhe primo com $g$. A estimativa gaussiana para o ramo imprimitivo usou especificamente $N=v^4+1$.

## Verificação

O lema `two_small_representations` formaliza a exclusão de $N$ primo quando $0\le v<z$ e $4z^2<N$. O lema `quartic_interval_sum_not_prime` aplica esse resultado às somas verdadeiras até $B$, sob as condições explícitas $t<B$, $8(B-t)\le B$ e $B<(B-t)^2$. [NormaPrimaDoIntervalo.lean](NormaPrimaDoIntervalo.lean)

O verificador portátil usa apenas a biblioteca padrão do Python 3.8 ou posterior. Ele checa as identidades de norma em 100 exemplos da construção abaixo e oito exemplos imprimitivos, incluindo a repartição das valorações neste último grupo. Os exemplos verificam as identidades algébricas usando aritmética inteira exata. [verificar_quartas_potencias.py](verificar_quartas_potencias.py)

## Limite das estimativas suaves

Há infinitos exemplos integrais da mesma equação de norma, com $B$ composto, cuja soma inferior construída $\widetilde U=T(B)-T(t)$ difere de $\operatorname{li}(B^2)$ por apenas $O(B^{3/2})$. A construção abaixo deixa como condição aritmética adicional a identidade $\widetilde U=P(B)$, além da igualdade com um prefixo de primos superior. Em particular, usar apenas a expansão de $P(B)$ em potências de $1/\log B$ dentro da equação de norma deixa todos esses exemplos.

Escolha inteiros positivos $k\equiv0\pmod3$, e ponha $m=k^2+k+1$ e $D=2m^2-1=k^4+(k+1)^4$. Como $\gcd(k,D)=1$, há $a$ com $a\equiv(k+1)^2/k^2\pmod D$, logo $a^2\equiv-1\pmod D$. Escolha $v\equiv m(1+a)\pmod D$ e $v\equiv0\pmod6$, possível pois $\gcd(D,6)=1$. Então $L=(v^2-2mv+1)/D$ é inteiro. Defina $u=v^2+1+2L$, $z=v+2mL$, $x=u+z$, $y=u+2z$ e $(t,B)=((x-1)/2,(y-1)/2)$. A expansão dá $u^2-2z^2=v^4+1$. Os inteiros $x,y$ são ímpares, e $y\equiv1\pmod3$ porque $v\equiv0$ e $m\equiv1\pmod3$. Para $v$ grande, $B$ é composto, $t<B$ e $T(t)-\widetilde U=v^4/8$.

Escreva $X_m=(2m^2+2m+1)/D$, $Y_m=(2m^2+4m+1)/D$ e $Q_m=Y_m^2/(Y_m^2-X_m^2)=m/2+O(1)$. As duas coordenadas $x/v^2,y/v^2$ valem $X_m+O(1/v),Y_m+O(1/v)$, com constantes uniformes, e portanto $T(B)/\widetilde U=Q_m+O(m^2/v)$. A função $f(W)=e^{2W}/(2\operatorname{li}(e^{2W}))$ satisfaz $f(W)=W-1/2+O(1/W)$ e $f'(W)=2f(W)(1-f(W)/W)=1+O(1/W)$. Para cada $m$ suficientemente grande, tome o único $W_m$ grande com $f(W_m)=Q_m$. Escolher $v$ na progressão módulo $6D$ a distância $O(D)$ de $(2e^{W_m}/Y_m)^{1/2}$ dá $\log B=W_m+O(m^2/v)$. Resulta $T(B)/\operatorname{li}(B^2)=Q_m+O(m^2/v)$, pois $T(B)=(B^2/2)(1+1/B)$. As duas razões são $\asymp m$, de modo que $|\widetilde U-\operatorname{li}(B^2)|=O(B^2/v)=O(B^{3/2})$.
