# Geradores e alturas nas duas curvas pequenas

Para \(k=9,10\), considere \(E_k:y^2=(x+2k)(x+k)(x+2)\) e \(P_k=(2-2k,2k-4)\). **Cada \(P_k\) é um gerador módulo torção.** Na convenção \(2\widehat h(Q)=\lim_{r\to\infty}4^{-r}h(x([2^r]Q))\), com \(h(u/v)=\log\max(|u|,|v|)\) em coordenadas primitivas, valem
\[
 \begin{aligned}
 h(x(Q))-17&\le 2\widehat h(Q)\le h(x(Q))+10/3,\\
            2\widehat h(P_9)&>0.745,\qquad 2\widehat h(P_{10})>1.145 .
 \end{aligned}
\]
O valor de \(x\) é o do modelo exibido acima. A primeira desigualdade também pode ser usada na origem, com \(h(\infty)=0\). [Verificador exato](conferir_alturas.gp)

## Geradores saturados

A mudança \(X=x+k+1,\ Y=y\) dá \(Y^2=(X-1)(X^2-(k-1)^2)\). Os modelos mínimos são \(336\mathrm e2\) e \(960\mathrm b2\) na notação de Cremona. Os geradores livres publicados são \(G=(0,k-1)\), e a torção tem estrutura \([2,2]\) em cada curva. A imagem de \(P_k\) é \(-G+(k-1,0)\) pela lei de adição. O autor da base confirma a saturação da lista de geradores. [Dados allgens, entradas 336 e 960](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allgens/allgens.00000-09999) · [Cremona, tabela de geradores](https://johncremona.github.io/ecdata/)

## Duas cotas pela duplicação

Ponha \(b=(2k-2)(k-2)\). A duplicação em \(x\) é a razão de
\[
 \begin{aligned}
 f(x)&=(x^2+4x+4-b)^2-8(x+2)(x+k)(x+2k),\\
 g(x)&=4(x+2)(x+k)(x+2k).
 \end{aligned}
\]
Isto segue da fórmula \((z^2-b)^2/[4z(z^2+(3k-4)z+b)]\) para \(z=x+2\) e da volta a \(x\). Homogeneíze \(f,g\) em grau quatro. Cada forma tem soma absoluta dos coeficientes \(\le20121<e^{10}\) nas duas curvas. Assim \(h(x(2Q))\le4h(x(Q))+10\).

Para a cota inferior, tome também \(f_{\rm rev}(s)=s^4f(1/s)\) e \(g_{\rm rev}(s)=s^4g(1/s)\). Em cada curva, as identidades de Bézout inteiras das duas cartas têm a mesma constante positiva \(R\). O verificador obtém e verifica as identidades por multiplicação de polinômios.

| \(k\) | \(R\) | Soma absoluta dos coeficientes de Bézout em \(x\) | Soma na carta reversa |
|---:|---:|---:|---:|
| 9 | \(264290829336576\) | \(339966885888\) | \(7967980495895003136\) |
| 10 | \(1100753141760000\) | \(996256972800\) | \(51561363155189760000\) |

Para uma entrada primitiva \((u,v)\), o máximo divisor comum das saídas homogêneas divide \(R\). A cada primo, use a carta em que o denominador é unidade local. No lugar real, a carta em que o argumento tem módulo no máximo 1 mostra que o máximo absoluto das duas saídas é ao menos \((|R|/10^{20})\max(|u|,|v|)^4\). Portanto \(h(x(2Q))\ge4h(x(Q))-\log(10^{20})\). Telescopar as duas cotas dá os erros \(10/3\) e \(\log(10^{20})/3<17\).

O cálculo de \([256]P_k\) é racional exato. Os pisos de \(\log_2\max(|u|,|v|)\) para sua abscissa são \(70557,108373\). Como \(\log2>693/1000\) pela série de \(\operatorname{atanh}(1/3)\), a cota inferior dá, respectivamente,
\[
 2\widehat h(P_9)>\frac{48879001}{65536000}>0.745,\qquad
 2\widehat h(P_{10})>\frac{75085489}{65536000}>1.145.
\]
Estas desigualdades usam apenas aritmética inteira e limites elementares de logaritmos. O valor informado por PARI em \(\texttt{ellheight}\) sobre \(\mathbb Q\) segue a normalização de Cremona, correspondente a \(2\widehat h\) na convenção acima. [Normalização PARI](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html#ellheight)
