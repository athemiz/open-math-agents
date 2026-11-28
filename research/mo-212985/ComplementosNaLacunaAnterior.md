# A lacuna anterior e dois complementos transladados

Seja \(p>3\) primo e \(q\) o primo imediatamente anterior. Escreva \(T(n)=n(n+1)/2\), \(P(n)=\sum_{\ell\le n,\ \ell\ {\rm primo}}\ell\), \(C(n)=T(n)-P(n)\). Suponha \(Y=P(p)=T(t)=C(B)\) e ponha \(U=P(B)\). Defina
\[
 g=p-q,\qquad k=g-1,\qquad M=(p+q)/2.
\]
Para um inteiro \(m\), tome \(R=Y-mU\) e os dois valores
\[
 F=C(p)+mU=T(p)-R,\qquad
 G=C(q)+mU=T(q)+p-R.
\]
A segunda igualdade usa \(P(q)=P(p)-p\). A diferença é \(F-G=kM\), a soma dos \(g-1\) inteiros intermediários, todos compostos.

## Critério aritmético exato

Quando \(F,G>0\), suas partes livres de quadrado são iguais se e somente se existe um inteiro ímpar \(e\) com \(0<k^2+e<2(F+G)\) tal que
\[
 (k^2+e)\bigl(8(P(q)-mU)+1+e\bigr)=4eM^2. \tag{1}
\]
Em um acerto, o segundo fator é exatamente
\[
 (m+1)(2t+1)^2-m(2B+1)^2-8p+e.
\]

Com efeito, ponha \(S=F+G=M^2+g^2/4+2M+g/2-2R\). Se \(F=da^2\) e \(G=db^2\), com \(d\) livre de quadrados e \(a>b>0\), então \(A=d(a-b)^2=S-2\sqrt{FG}\). Assim \(2S=A+k^2M^2/A\). Substituir \(A=(k^2+e)/2\) dá (1), usando \(8M+4g=8p\) e \(R-p=P(q)-mU\). Reciprocamente, (1) dá \(2SA=A^2+k^2M^2\) e
\((S-A)^2=S^2-k^2M^2=4FG\). Logo \(\sqrt{FG}=(S-A)/2\) é racional, portanto inteira. O limite \(A<S\) seleciona a raiz menor e torna \(e\) único.

Em particular \(k^2+e\mid 2k^2M^2\). O caso \(e=-1\) é impossível. Quando \(g=2\), teríamos \(k^2+e=0\). Quando \(4\mid g\), \(M\) é ímpar, mas \(8\mid k^2-1\). Quando \(g>2\) e \(g\equiv2\pmod4\), tome um primo ímpar \(\ell\mid g/2\). Ele divide \(k^2-1=g(g-2)\) e não divide \(k\) nem \(M=p-g/2\), pois \(\ell<p\) e \(p\) é primo.

Além disso, \(d(a-b)^2\) e \(d(a+b)^2\) têm produto \(k^2M^2\). Como \(a-b\) e \(a+b\) têm a mesma paridade e \(d\) é livre de quadrados, se \(v_2(M)\le1\) então ambos \(a-b\) e \(a+b\) são ímpares e \(v_2(A)=v_2(M)\). Se \(v_2(M)\ge2\), ambos são pares e \(4\mid A\). Isso dá os limites na tabela.

| Condição | Resíduo de \(e\) | \(e>0\) implica \(e\ge a_+\) | \(e<0\) implica \(e\le-a_-\) |
| --- | --- | --- | --- |
| \(M\) ímpar | \(1\bmod4\) | 1 | 3 |
| \(v_2(M)=1\) | \(3\bmod8\) | 3 | 5 |
| \(v_2(M)\ge2\) | \(7\bmod8\) | 7 | 9 |

## Exclusão em lacunas de tamanho logarítmico

Seja \(z=Y/U-\lfloor Y/U\rfloor\). Use \(m=\lfloor Y/U\rfloor\) quando \(z\le a_+/(a_++a_-)\) e \(m=\lfloor Y/U\rfloor+1\) no outro caso. Para qualquer \(\varepsilon>0\) fixo e \(p\) suficientemente grande, o produto \(FG\) não é quadrado se
\[
 g\le (\sqrt{a_++a_-}-\varepsilon)\log p.
\]
Os três coeficientes de \(\log p\) são \(2,\sqrt8,4\).

Com \(L=\log p\), o teorema dos números primos e a somação parcial dão \(P(p)\sim p^2/(2L)\) e \(P(B)\sim B^2/(2\log B)\). A igualdade \(Y=C(B)\) então dá \(B^2\sim p^2/L\) e \(2U/p^2\sim L^{-2}\). A mesma estimativa vale para o corte canônico \(B=\min\{b:C(b)\ge P(p)\}\), pois seu excesso é menor que \(B\). [Uma estimativa para \(\pi\) que implica a forma usada aqui](https://arxiv.org/pdf/2306.10680#page=3)

Se o produto fosse quadrado, \(A=(F-G)^2/(\sqrt F+\sqrt G)^2\). Portanto
\[
 \frac{e}{k^2}=\frac{2M^2}{(\sqrt F+\sqrt G)^2}-1
   =\frac{2R}{p^2}+O\!\left(\frac{g}{p}+\frac{R^2}{p^4}\right).
\]
A expansão é uniforme para \(g=O(L)\) e \(|R|\le U\). Tanto \(F\) quanto \(G\) são \(p^2/2-R+O(gp)\), e \(M=p+O(g)\). Em particular
\[
 |e|\le \frac{g^2}{L^2}\left(\frac{|R|}{U}+o(1)\right).
\]
Se \(R\le0\), temos \(\sqrt F+\sqrt G>(p+q)/\sqrt2=\sqrt2M\), de modo que \(e<0\) exatamente. No caso do piso, \(|R|/U=z\le a_+/(a_++a_-)\), o que dá \(|e|<a_+\). No outro caso, \(|R|/U=1-z<a_-/(a_++a_-)\) e \(e<0\), o que dá \(|e|<a_-\). Ambos contradizem a tabela.

A obstrução vale para uma proporção inferior positiva dos primos de cada oitava, pois para \(0<\varepsilon<1\) os que têm \(g>(2-\varepsilon)\log p\) são no máximo \((1/(2-\varepsilon)+o(1))\) da faixa. Somar as lacunas na oitava dá no máximo \(Z+o(Z)\) em \((Z,2Z]\), e o número de primos é assintótico a \(Z/\log Z\). O resultado proíbe a igualdade das duas classes transladadas. A condição exata de coincidência fornece a expressão em \(t,B,p\) em (1), mas dela não se deduz que o produto \(FG\) tenha de ser quadrado. Assim a obstrução não exclui uma coincidência isolada cujas classes transladadas sejam distintas.
