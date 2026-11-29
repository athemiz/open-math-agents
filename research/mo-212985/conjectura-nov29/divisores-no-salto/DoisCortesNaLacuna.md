# Dois cortes triangulares dentro de uma lacuna prima

Sejam $P(x)$ a soma dos primos até $x$, $T(t)=t(t+1)/2$ e $C(B)=T(B)-P(B)$. Para uma lacuna entre primos consecutivos $q<q'$, tome um corte genuíno $q<B<q'$ com $C(B)=T(t)$. Escreva $h=B-t$, $J=B+t+1$ e $2U=2P(q)=hJ$. [Estimativas anteriores para várias coincidências na mesma lacuna](../../spacing-new-nov29/LowerHitsInPrimeGaps.md)

## Inversão exata a partir de um corte conhecido

Cada segundo corte genuíno $B'>B$ na mesma lacuna corresponde a um inteiro $1\le d<h$, por meio de

\[
 h'=h-d,\qquad k=J'-J=\frac{dJ}{h-d},\qquad
 B'=B+\frac{k-d}{2},\quad t'=t+\frac{k+d}{2}. \tag{1}
\]

A condição necessária e suficiente em $d$ é que $k$ seja inteiro, $k\equiv d\pmod2$, $k>d$ e $B+(k-d)/2<q'$. Para necessidade, $T(t')=C(B')>C(B)$ implica $J'>J$; como $h'J'=hJ$, segue $h'<h$ e (1). Para suficiência, (1) garante $2P(B')=2P(B)=(h-d)(J+k)$ e a diferença $T(B')-T(t')$ é exatamente esse produto dividido por dois. O teste usa o próximo primo genuíno, uma vez obtida a soma no primeiro corte. Em particular, com $D=q'-B-1$, os inteiros a testar satisfazem

\[
 d^2+(J-h+2D)d\le 2Dh,
 \qquad d\le\frac{2Dh}{J-h+2D}.
\]

Há ainda a parametrização coprima. Ponha $c=\gcd(h,h-d)$, $u=h/c$, $v=(h-d)/c$, $a=u-v$ e $b=J/v$. As identidades implicam $b\in\mathbb N$ e

\[
 2U=bc\,uv,qquad \gcd(u,v)=1,\qquad d=ac,\quad k=ab,\quad 2(B'-B)=a(b-c).
\]

Para dois cortes separados por $O(\log B)$, temos $a,c=O(1)$, $u,v\asymp B/\log B$ e $bc\asymp c^2\log B$. Assim os dois fatores coprimos próximos e o cofator do prefixo primo genuíno ficam determinados pelo par de cortes.

## Lacunas de ordem logarítmica

Se $q'-q\le C\log q$ para $C>0$ fixo e há dois cortes, $d=O_C(1)$, pois em (1) $k/d=J/(h-d)\sim4\log B$ e $B'-B=(k-d)/2$. Se $q'-q\le(4-\eta)\log q$ com $\eta>0$ fixo, vale $d=1$ a partir de uma altura suficiente. Nesse caso $k$ é ímpar e

\[
 U=kT(h-1),\qquad B=\frac{k+1}{2}(h-1),\qquad B'=\frac{k+1}{2}h-1. \tag{2}
\]

Estas igualdades seguem de $J=k(h-1)$ e (1). Em particular, uma soma genuína $P(q)$ que não apresenta a forma em (2) exclui o par nessa faixa. A condição ainda exige que os dois índices fiquem estritamente entre os primos consecutivos.

Escreva $w=\log B$ e $R=J/h$. As cotas quárticas para a soma prima dão

\[
 R=4w-4-\frac{5}{4w}+O(w^{-2}),\qquad
 \left|w-\left(R/4+1+5/(4R)\right)\right|<2/w^2
\]

para $B>36.2$ trilhões. A desigualdade com constante $2$ já foi demonstrada diretamente a partir das cotas de Axler. Como $k/d-R=O_C(w^2/B)$ e $\log B-\log q=O_C(\log q/q)$, obtemos a janela necessária

\[
 \left|\log q-\left(\frac{k}{4d}+1+\frac{5d}{4k}\right)\right|
 <\frac{3}{(\log q)^2} \tag{3}
\]

para $q$ suficientemente grande. Por faixa $q\in[X,2X]$ e $C$ fixo, há apenas $O_C(1)$ opções para $d,k$, pois o centro de (3) cresce com inclinação assintótica $1/(4d)$ em $k$. As janelas para $q$ têm comprimento total $O_C(X/(\log X)^2)$. [Estimativa explícita para $R$](../partilha-grande/CommonDivisorWindows.md)

## Quando ambos os valores também são prefixos primos

Suponha agora dois triplos genuínos na mesma lacuna inferior de largura no máximo $C\log q$. Denote seus primos superiores por $p<p'$ e escreva $K=\pi(p')-\pi(p)$. Então, uniformemente para $d$ limitado como acima,

\[
 d k-K^2=2d^2\log\log B+O_C\left(\frac{(\log\log B)^2}{\log B}\right). \tag{4}
\]

Portanto $\log\log B$ deve estar a distância $O_C((\log\log B)^2/\log B)$ da rede $(2d^2)^{-1}\mathbb Z$. Quando $q'-q\le(4-\eta)\log q$, o denominador da rede é $2$. A janela (3) e o teste (4) usam os comprimentos das duas sequências reais de primos. O segundo teste não pressupõe que toda coincidência inferior também apareça na soma prima superior.

De fato, escreva $H=B'-B=(k-d)/2=O_C(w)$ e use

\[
 P(p')-P(p)=T(B')-T(B)=H(B+(H+1)/2).
\]

Como $p\sim B\sqrt w$, há $K=O_C(\sqrt w)$ parcelas primas na diferença. Elas são todas $p+O(p^{3/5})$ porque o intervalo $(p,p+p^{3/5}]$ contém mais que $K$ primos para $p$ suficientemente grande, pelo teorema de Guth e Maynard. Logo $K=HB/p\,(1+O_C(p^{-2/5}+w/B))$. [Guth–Maynard, Corolário 1.3](https://arxiv.org/html/2405.20552v2#S1)

Para expandir essa razão, ponha $z_x=T(x)/P(x)$. A igualdade do primeiro triplo dá

\[
 (p/B)^2=z_p\,(1-1/z_B)\,(1+1/B)\,p/(p+1),\qquad
 z_x=\log x-1/2+O(1/\log x).
\]

Com $p/B\sim\sqrt w$, primeiro obtemos $(p/B)^2=w+(\log w)/2+O(1)$, depois $\log p=w+(\log w)/2+O(\log w/w)$. Substituindo de novo vem

\[
 (p/B)^2=w+(\log w)/2-3/2+O(\log w/w).
\]

Por (3), $H/d=2w-5/2+O(1/w)$. Assim

\[
 \frac{K^2}{d^2}=\frac{(2w-5/2+O(1/w))^2}{w+(\log w)/2-3/2+O(\log w/w)}+O_C(w p^{-2/5})
 =4w-2\log w-4+O_C((\log w)^2/w).
\]

Como $k/d=4w-4+O(1/w)$, segue (4). [Cotas de Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

## Janelas para lacunas mais longas

Ponha $W=\log X$, $F=W^{3/5}(\log W)^{-1/5}$ e fixe $0<2\delta<a<0.212579$. Entre os primos iniciais $q\in[X,2X]$ cujas lacunas têm largura no máximo $e^{\delta F}$, todos os que admitem dois cortes pertencem à união de $O(e^{2\delta F})$ intervalos de comprimento $O(Xe^{-aF})$. A união tem no máximo uma proporção $\exp(-(a-2\delta-o(1))F)$ dos primos iniciais da faixa.

Para provar, use $G(w)=2e^{-2w}\operatorname{li}(e^{2w})$ e

\[
 R_*(w)=2/G(w)-1+\sqrt{(2/G(w)-1)^2-1}.
\]

A estimativa de Bellotti para $\pi$ e soma parcial dão a aproximação para $R$ pela mesma função suave usada no estudo dos divisores comuns, com $|R-R_*(\log B)|\ll e^{-aF}$ e $R_*'(w)=4+O(w^{-2})$. Por (1), $d\ll(q'-q)/w$, logo $k/d-R\ll w(q'-q)/B$. Mudar de $\log B$ para $\log q$ também custa $O((q'-q)/q)$. Ambos erros são menores que $e^{-aF}$, portanto $R_*(\log q)$ fica a essa distância de $k/d$ com $d\le e^{\delta F}$ para $X$ grande. O intervalo total de valores de $R_*(\log q)$ tem comprimento $O(1)$, portanto há $O(e^{2\delta F})$ frações; cada uma induz a janela declarada. [Bellotti, estimativa na p. 3](https://arxiv.org/pdf/2306.10680#page=3) · [Inversão suave do quociente](../partilha-grande/CommonDivisorWindows.md)

As lacunas de largura superior a $e^{\delta F}$ são $O(Xe^{-\delta F})$, porque a soma dos seus comprimentos na faixa é $O(X)$. Com $a=.21$, $\delta=.07$, segue que a fração de todos os primos iniciais em $[X,2X]$ cujas lacunas admitem vários cortes triangulares é $\exp(-(.07-o(1))F)$. Esta última comparação é uma proporção entre lacunas. As fórmulas (1), (3) e (4) são as restrições sobre uma lacuna individual.

O verificador inteiro confere (1) e a parametrização coprima em 5.843 pares de fatores de modelos com $2U\le1600$. Para reproduzir, execute `node check_divisors.js` neste diretório. Os pares de modelos usam uma massa imposta pela fatoração. [Verificador](check_divisors.js)
