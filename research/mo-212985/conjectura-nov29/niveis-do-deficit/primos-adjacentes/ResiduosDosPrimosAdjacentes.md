# Um teste exato com primos consecutivos nos níveis integrais

Escreva \(T(x)=x(x+1)/2\), \(P(b)\) para a soma dos primos até o corte inteiro \(b\) e \(C(b)=T(b)-P(b)\). Interpole linearmente as somas de não primos na contagem de parcelas. Seja \(U(x)\) o posto real no qual essa interpolação atinge \(T(x)\). O déficit \(D(x)=x-U(x)\) é estritamente crescente para \(x\ge1\). Para o nível inteiro \(D(x_k)=k\ge1\), ponha \(S=T(x_k)\), \(B=\min\{b:C(b)\ge S\}\), \(p=\min\{r:P(r)\ge S\}\), \(j=B-\pi(B)\) e \(Y=P(p)\). Escreva \(q\) para o primo seguinte a \(p\). [Definição e monotonicidade](../IntegerLevels.md)

**A qualquer altura, duas congruências de primeira potência nos próprios primos consecutivos decidem o encontro triplo no nível \(k\).** Use o inteiro \(w=k+j\) e teste

\[
 P(p)\equiv T(w)\pmod p,\qquad
 P(q)\equiv C(B)\pmod q.
\]

Também há uma única congruência no primo \(p\). Escolha um não resíduo quadrático \(\nu\) módulo \(p\) e teste

\[
 \big(P(p)-T(w)\big)^2-\nu\big(C(B)-T(w)\big)^2\equiv0\pmod p .
\]

Para todo \(k\ge1\), temos \(p\ge5\). De fato, \(P(3)=C(4)=5\) e \(U(T^{-1}(5))=2\), de modo que \(D(T^{-1}(5))<1\). Quando \(p\equiv3\bmod4\), basta \(\nu=-1\), de modo que a expressão é uma soma de quadrados. Esses testes usam o posto inteiro \(j\), as somas nos extremos e o nível \(k\). As expressões dispensam raízes e a seleção do sinal da norma original.

## Prova e relação com a norma conjugada

O posto interpolado \(U(x_k)\) está em \((j-1,j]\), logo \(w-1<x_k\le w\). Em particular \(w\) é o teto de \(x_k\). Seja \(\theta=w-x_k\in[0,1)\). A interpolação dá \(C(B)-S=B\theta\), enquanto \(T(w)-S=\theta(w+(1-\theta)/2)\). Os dois erros inteiros satisfazem

\[
 a=Y-T(w),\qquad e=C(B)-T(w)
  =\theta\left(B-w-\frac{1-\theta}{2}\right),
 \qquad |a|<p,\qquad 0\le e<B-w<p.                 \tag{1}
\]

Para a primeira cota, \(S\le Y<T(p)\) implica \(w\le p\). Assim \(Y\) e \(T(w)\) estão ambos em \([S,S+p)\). Para a segunda, \(C(2p)\ge1+4+6+\cdots+2p=2T(p)-1>S\), portanto \(B\le2p\) e \(\pi(B)\le p\), pois os primos são 2 ou ímpares. Também \(w\le T^{-1}(C(B))<B\), já que \(D(T^{-1}(C(B)))=T^{-1}(C(B))-j\ge k\). Logo \(1\le B-w=\pi(B)-k\le p-1\), o que dá (1) sem estimativas de distribuição de primos.

A primeira congruência força \(a=0\). Como \(P(q)=Y+q\), a segunda então força \(e=0\), pois \(e<p<q\). O critério com uma congruência também força os dois resíduos nulos. Se \(e\ne0\bmod p\), ele tornaria \(\nu=(a/e)^2\bmod p\). Por (1), os dois resíduos só se anulam juntos quando \(Y=C(B)=T(w)\). Nesse caso \(D(w)=w-j=k\), de modo que \(x_k=w\). A recíproca é imediata.

A norma original pode ser escrita com \(M=B(k+j)+Y-C(B)\) como \(N=M(M+B)-2B^2Y\). Substituir \(M=Bw+a-e\) dá

\[
 N=(a-e)^2+B(2w+1)(a-e)-2B^2a .
\]

No ramo \(a=0\), a norma original módulo \(p\) admite o erro conjugado \(e\equiv B(2w+1)\pmod p\) além de \(e=0\). Como \(e<B-w<p\), o ramo só poderia sobreviver se o resto de \(B(2w+1)\) pertencesse a \([1,B-w-1]\). A forma com não resíduo força \(e=0\) diretamente. Quando \(e=0\), a norma original se reduz a \(a[a-B(2(B-w)-1)]\), o produto com o conjugado do nível racional.

## O que sobrevive a um único resíduo linear

Fixe um prefixo primo genuinamente triangular \(Y=T(t)=P(p)\). Use \(b=\min\{c:C(c)\ge Y\}\), \(j=b-\pi(b)\) e \(e=C(b)-Y\). **O resíduo superior com teto passa em um nível no salto de \(p\) precisamente quando \(0\le e<b-t\).** O nível é \(k=t-j\). Escreva \(r=T^{-1}(C(b-1))\). Temos \(D(r)=r-j+1\), \(D(t)=t-j+e/b\), e

\[
 D(r)<t-j\quad\Longleftrightarrow\quad
 r<t-1\quad\Longleftrightarrow\quad
 C(b-1)<T(t-1)\quad\Longleftrightarrow\quad e<b-t .
\]

Quando a desigualdade vale, \(k\ge1\) pois \(r\ge1\) e \(D(r)\ge0\). Seu cruzamento ocorre em \(r<x_k\le t\), no mesmo segmento inferior. A expressão \(x_k-k=U(x_k)>j-1\) implica \(t-1<x_k\). Como \(t<p\), a altura \(S>T(t-1)=Y-t\) fica no salto superior de \(p\). Reciprocamente, se passar o primeiro resíduo com teto, (1) dá \(Y=T(w)\). O corte \(B\) é também o corte inferior canônico de \(Y\), pois \(C(B-1)<S\le Y\le C(B)\). Então \(0\le e<B-w\) é exatamente a condição acima. O caso \(k=1\) fornece um falso sobrevivente genuíno desse primeiro resíduo. Temos \(B=6\), \(w=4\), \(Y=T(4)=10\), \(C(6)=11\), \(p=5\) e \(q=7\).

Há uma regra complementar usando \(u=\lfloor x_k\rfloor\). Como \(0\le Y-T(u)<p+u+1\le2p\), a congruência \(P(p)\equiv T(u)\pmod p\) deixa duas possibilidades. Se a diferença é zero, \(T(u)\le S\le Y\) força o encontro. Se a diferença é \(p\), então \(T(u)=P(p_-)\), onde \(p_-\) é o primo anterior. O próprio resíduo \(P(q)\equiv T(u)\pmod q\) elimina sempre essa segunda possibilidade. A paridade conhecida de \(P(p)\), que é \(\pi(p)-1\bmod2\), também a elimina, pois \(p\) é ímpar.

O caso falso com piso tem uma caracterização por prefixos genuínos. Dado \(P(v)=T(u)\), seja \(b\) seu corte canônico inferior e \(p\) o sucessor de \(v\). Há um nível falso com piso \(u\) no salto de \(p\) se e só se

\[
 C(b-1)<T(u)<T(u+1)<C(b),\qquad
 \text{equivalentemente } C(b)-T(u)>u+1 .
\]

Com \(j=b-\pi(b)\), \(\delta=T(u)-C(b-1)>0\) e \(m=u-j+1\), vale \(D(u)=m-\delta/b\). Quando \(\delta=b\) o déficit já é integral e cresce menos de uma unidade em \((u,u+1)\), porque \(U\) é estritamente crescente. Quando \(0<\delta<b\), o único possível inteiro em \((D(u),D(u+1))\) é \(m\). A condição \(D(u+1)>m\) equivale a \(U(u+1)<j\), ou seja, \(T(u+1)<C(b)\). Além disso \(u+1\le v<p\), então toda altura estritamente entre os dois triangulares pertence ao salto imediatamente após \(v\). A desigualdade estrita descarta o caso em que o nível tem índice inteiro \(u+1\).

## Verificação finita

O verificador reconstrói os 40.214 níveis até \(B=10^6\) a partir de um crivo de Eratóstenes e somas inteiras. No interior de um segmento inferior, uma massa candidata \(z\) alcança o nível precisamente quando \(M_z(M_z+B)\le2B^2z\), onde \(M_z=Bw+z-C(B)\). Isso vem da comparação \(T^{-1}(z)\ge M_z/B\) e dá uma busca binária do primo terminal sem calcular a raiz do discriminante.

Somente 28 passa nas duas congruências adjacentes, na forma com não resíduo e na congruência com piso. Sozinha, a congruência com teto passa também em 10. A antiga norma módulo \(p\) passa em \(k=30\), \(B=267\), \(p=599\). Os erros inteiros lá são \(a=135\) e \(e=16\). Com o não resíduo \(\nu=7\), a nova expressão deixa resto 260. Entre os dez prefixos triangulares primos catalogados, somente 10 e 28 satisfazem \(e<b-t\), e nenhum satisfaz a condição de falso sobrevivente com piso. O verificador usa os excessos auditados nas dez linhas do catálogo. [Programa](check_adjacent.py) · [Resultados](replay.json) · [Catálogo](../../../two_index_windows.json) · [Auditoria dos cortes catalogados](../../../upper-level-audit/EarlierLevelsAtTriangularPrimeEndpoints.md)

~~~text
python -B check_adjacent.py --check replay.json
~~~

As congruências são decisões exatas para níveis com os extremos determinados. Ainda falta demonstrar a ausência de um nível posterior no qual os dois erros sejam zero.
