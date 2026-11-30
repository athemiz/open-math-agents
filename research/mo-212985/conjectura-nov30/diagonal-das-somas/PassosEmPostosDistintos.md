# Passos triangulares em postos distintos de uma diagonal

Escreva \(T(n)=n(n+1)/2\), \(P(n)=\sum_{q\le n,\ q\text{ primo}}q\) e \(C(n)=T(n)-P(n)\). Suponha \(Y=P(p)=C(B)\) para um primo \(p\) e um corte não primo \(B\). Defina \(U=P(B)\), \(L=\log B>31.4\) e \(p_j\) como o primo de posto \(\pi(p)+j\). Em particular \(p_0=p\).

**Critério na diagonal.** Se houver índices não nulos \(j,k\), com \(|j|,|k|\le L\) e \(|jk|\le (3/2)\sqrt L\), tais que \(P(p_j)\) e \(P(p_k)+U\) sejam triangulares, então \(Y\) falha no teste triangular. Os postos \(j,k\) podem ser distintos, inclusive de lados opostos de \(p\). As duas massas testadas usam as somas genuínas e o mesmo \(U\). Quando \(j=k\), o intervalo para a diferença inteira na prova estende o critério a \(0<|j|\le (3/2)\sqrt L\).

## As médias dos blocos primos

Ponha \(Z(a)=T(a)/P(a)\), \(w=\log p\), \(\delta_j=P(p_j)-Y\), \(x=\sqrt{8Y+1}\), \(y=2B+1\). Temos \(y^2-x^2=8U\). Usaremos os limites conhecidos

\[
\log a-.52<Z(a)<\log a-.50\quad(\log a\ge29),\qquad
5B<p<1.05B\sqrt L,\qquad Y>.48B^2.
\]

As cotas também dão \(1/\log a<2P(a)/a^2<1.02/\log a\) para \(a\ge B\). Em particular \(w<2L\). [Limites recíprocos](../../PrimitiveCofactor.md) · [Cotas de altura](../divisores-nos-centros/DoisDivisoresNaTravessia.md)

Os intervalos \((p/2,p]\) e \((p,2p]\) contêm mais de \(L\) primos cada. De fato, pela cota anterior, \(P(p/2)<.27P(p)\) e \(P(2p)>3P(p)\). Dividindo as diferenças por \(p\) e \(2p\), respectivamente, as contagens excedem \(.365p/w\) e \(p/(2w)\). Ambas superam \(L\), pois \(p>5B\), \(w<2L\) e \(B>5000L^{9/2}\). Para esta última cota use \(e^L>L^{16}/16!\) e \(31^{23}>(5000\cdot16!)^2\). Logo, para \(|j|\le L\), vale \(p/2<p_j\le 2p\) e

\[
 \left|\frac{\delta_j}{Y}\right|\le\frac{2Lp}{Y}
 <\frac{5L^{3/2}}{B}<\frac1{1000L^3}.
\]

Para \(v=\log a\ge31.4\), temos o recorte mais fino \(|Z(a)-(v-.5-.25/v)|<1.01/v^2\). De fato, escrevendo \(u=1/v\), as cotas de Axler dão \(Z(a)=(1+1/a)v/H\), onde \(H=1+u/2+u^2/2+c u^3\) e \(.3<c<1.325\). O produto de \(H\) por \(1-u/2-u^2/4\) é

\[
 1+(c-3/8)u^3-(c/2+1/8)u^4-(c/4)u^5.
\]

A soma dos módulos dos termos posteriores a 1 é menor que \(u^3\) para \(u\le1/31.4\). Como \(H>1\) e \(v^3/a<9!/v^6<.001\), segue a cota. [Axler, teoremas 1.1 e 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf)

Com \(d=\log(p_j/p)\), a igualdade exata

\[
 \frac{p_j(p_j+1)}{p(p+1)}=\left(1+\frac{\delta_j}{Y}\right)\frac{Z(p_j)}{Z(p)}
\]

dá \(2|d|<1.001|d|/L+2.023/L^3\). Para ver isso, ambos \(Z(p_j),Z(p)\) superam \(L\), pois \(p_j>5B/2\) e \(\log(5/2)>.52\). O recorte fino e a derivada de \(v-.5-.25/v\), menor que 1.001, dão \(|\log(Z(p_j)/Z(p))|<(1.001|d|+2.02/L^2)/L\). O termo \(\log(1+\delta_j/Y)\) tem módulo menor que \(.002/L^3\), e a diferença das correções \(\log(1+1/p_j)\), \(\log(1+1/p)\) tem módulo menor que \(2/p<.001/L^3\). Portanto \(|d|<1.04/L^3\). Consequentemente, para quaisquer inteiros \(-L\le i<j\le L\), a média exata dos \(j-i\) primos que entram em \(P(p_j)-P(p_i)\) pertence a

\[
         (p\exp(-1.04/L^3),\ p\exp(1.04/L^3)).            \tag{1}
\]

## Diferenças de raízes em postos distintos

Para \(z=x,y\) e \(0<|i|\le L\), defina

\[
 A_z(i)=\frac{\sqrt{z^2+8\delta_i}-z}{2i}
 =\frac{4(\delta_i/i)}{\sqrt{z^2+8\delta_i}+z}.
\]

Pela estimativa de \(\delta_i/Y\), o erro relativo dentro da raiz é menor que \(.001/L\). A razão \((\sqrt{z^2+8\delta_i}+z)/(2z)\) tem logaritmo de módulo menor que \(.001/L\), pois é a média de 1 e de \(\sqrt{1+8\delta_i/z^2}\). Com (1), segue \(|\log(A_z(i)/(2p/z))|<.02/L\). Portanto \(|A_z(i)/(2p/z)-1|<.021/L\).

Como \((y^2-x^2)/y^2=(1-y^{-2})/Z(B)\), temos \(.999/L<(y^2-x^2)/y^2<1.02/L\) e \(x/y>.98\). Seguem \(.49/L<1-x/y<.52/L\) e \(2p/x<1.08\sqrt L\). Assim, uniformemente para \(j,k\ne0\) na faixa,

\[
 0<A_x(j)-A_y(k)
 <\frac{2p}{x}\frac{.52+2(.021)}{L}<\frac{.61}{\sqrt L}.   \tag{2}
\]

Se a massa central \(Y\) for triangular e as duas massas deslocadas também forem triangulares, as meias diferenças que entram em \(A_x(j),A_y(k)\) são inteiros, pois as raízes correspondentes são ímpares. Logo a diferença em (2) é um múltiplo de \(1/|jk|\), o que contradiz a cota. Para \(j=k\), a diferença é diretamente múltipla de \(1/|j|\).

## Repetições de classes em dois blocos diferentes

Sejam \(i<j\), \(k<l\) postos relativos de módulo no máximo \(L\), e ponha \(m=j-i\), \(n=l-k\). Se \(\operatorname{lcm}(m,n)^2\le L/\log L\), então não podem ocorrer simultaneamente as duas igualdades de classes

\[
 \operatorname{sf}(x^2+8\delta_i)=\operatorname{sf}(x^2+8\delta_j),\qquad
 \operatorname{sf}(y^2+8\delta_k)=\operatorname{sf}(y^2+8\delta_l).
\]

As duas classes podem ser diferentes entre si. Em particular, os pares ordenados das duas classes são todos distintos na janela de postos \(|i|\le\lfloor\tfrac12\sqrt{L/\log L}\rfloor\). A prova vale para toda diagonal genuína, inclusive quando \(Y\) não é triangular. O caso dos dois vizinhos imediatos em um encontro triangular já foi registrado. [Critério anterior](../norma-do-candidato/DoisVizinhos.md#uma-restrição-entre-os-vizinhos-mesmo-com-produtos-não-quadrados)

Se as classes se repetissem, a quantidade

\[
 D=\frac{F_{i,j}(x^2)}{m^2}-\frac{F_{k,l}(y^2)}{n^2},\qquad
 F_{i,j}(s)=\frac{\bigl(\sqrt{s+8\delta_j}-\sqrt{s+8\delta_i}\bigr)^2}{4}
\]

seria um múltiplo de \(1/\operatorname{lcm}(m,n)^2\). De fato, cada valor de \(F\) é a respectiva parte livre de quadrados vezes o quadrado de uma meia diferença entre coeficientes ímpares. Por racionalização, \(F_{i,j}(s)=16(\delta_j-\delta_i)^2/(\sqrt{s+8\delta_j}+\sqrt{s+8\delta_i})^2\). A cota \(|8\delta_i|/s,|8\delta_j|/s<.001/L^3\) para \(s=x^2,y^2\) e (1) dão

\[
 \left|\log\!left(\frac{F_{i,j}(s)}{(j-i)^2}\frac{s}{4p^2}\right)\right|
 <\frac{2.082}{L^3}.
\]

O erro relativo é menor que \(2.1/L^3\) e o absoluto menor que \(2.45/L^2\), pois \(4p^2/s<1.08^2L\). Logo \(D\) está a distância menor que \(4.9/L^2\) de

\[
 \frac{4p^2}{x^2}-\frac{4p^2}{y^2}
 =\frac{32p^2U}{x^2y^2}
 =\frac{Z(p)}{Z(B)}\frac{p}{p+1}\frac{8Y}{8Y+1}\frac{8T(B)}{8T(B)+1}.
\]

O produto dos três fatores finais difere de 1 por menos de \(.003/L^3\). Como \(\log(p/B)>\log5\), vale \(Z(p)/Z(B)>1+1/L\). Também \(\log(p/B)<\tfrac12\log L+\log 1.05\) implica \(Z(p)/Z(B)<1+.6\log L/L<1.1\), usando \(L-.52>.98L\) e \(\log L>1\). Portanto \(|D-Z(p)/Z(B)|<5/L^2\), e \(1<D<1+\log L/L\). Isso exclui a repetição, pois \(\log L/L\le1/\operatorname{lcm}(m,n)^2\).

## Controles e alcance

| \(p\) | \(B\) | \(P(p)\) | \(U\) | \(C(B)\) | Classes em \(p_{-1},p,p_1\) |
|---:|---:|---:|---:|---:|:---|
| 11 | 9 | 28 | 17 | 28 | \((137,273), (1,1), (329,465)\) |
| 1327 | 564 | 133386 | 25800 | 133530 | \((1056473,1262873), (1,1273489), (1077977,1284377)\) |

O primeiro é o encontro \(T(7)=28\). No segundo, \(P(1327)=T(516)\), mas \(8(P(1327)+U)+1=1273489\) fica entre \(1128^2\) e \(1129^2\). O corte canônico é \(564\), porque \(C(563)=132966<P(1327)<C(564)\). Os dois controles estão abaixo da faixa analítica e usam apenas divisão inteira até a raiz. [Verificador dos exemplos](check_diagonal_examples.py)

Um possível encontro em altura grande também dá \(u^2-2v^2=8(Y-U)+1\), com \(u=2x-y\), \(v=y-x>0\). Como \(x/y>.98\), vale \(0<3v<2u\). A representação já está, portanto, na faixa reduzida da ação da unidade \(3+2\sqrt2\). O tamanho de \(B\) por si só não força um expoente grande de translação por essa unidade, nem uma divisibilidade primitiva correspondente. As estimativas acima usam os incrementos genuínos dos prefixos e separam configurações com quadraturas adicionais. Continua sem prova que toda diagonal posterior a 28 forneça os dois postos exigidos pelo critério ou outra obstrução pontual. [Normalização da norma](../../auditoria_normas_a154587.md#representações-e-distância-até-o-corte)
