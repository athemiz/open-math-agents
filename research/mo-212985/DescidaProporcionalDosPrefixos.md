# Uma descida proporcional não preserva as três somas

Escreva \(T(n)=n(n+1)/2\), \(P(x)=\sum_{\ell\le x,\ \ell\ {\rm primo}}\ell\) e \(C(B)=T(B)-P(B)\) para \(B\) inteiro. Seja \(p\) primo com \(Y=P(p)=T(t)>0\), e escolha o corte canônico
\[
 B=\min\{b:C(b)\ge Y\},\qquad e=C(B)-Y.
\]
Temos \(0\le e<B\), pois \(B\) é a primeira posição que alcança \(Y\). Em particular \(B\) é não primo e \(t<B\). Também \(t<p\), pois \(P(p)<T(p)\).

Para um fator real variável \(g>1\), ponha
\[
 x_b=B/g,\qquad x_p=p/g,\qquad s=t/g,\qquad
 v=\min(\log g,1),\qquad x_*=\min(x_b,x_p).
\]
O resultado efetivo vale se
\[
                x_*\ge 10^9,\qquad v\ge 4/(\log x_*)^2. \tag{1}
\]
Nessas condições,
\[
 C(\lfloor x_b\rfloor)<T(\lfloor s\rfloor)
       \le T(\lceil s\rceil)<P(\lfloor x_p\rfloor). \tag{2}
\]
A condição (1) inclui todo \(g\ge2\) para o qual \(x_*\ge10^9\). Não se pressupõe um limite superior em \(g\). A prova vale mesmo quando \(e>0\).

## Prova efetiva e margem

Os teoremas 1.1 e 1.2 de Axler dão, para \(x\ge10^9\) e \(w=\log x\),
\[
 \frac1w+\frac1{2w^2}+\frac1{2w^3}+\frac{0.3}{w^4}
 < \frac{2P(x)}{x^2}
 < \frac1w+\frac1{2w^2}+\frac1{2w^3}+\frac{1.325}{w^4}.
\]
O limite inferior vale a partir de \(905\,238\,547\) e o superior a partir de \(110\,118\,925\). Ambos se aplicam a argumentos reais. [Axler, teoremas 1.1 e 1.2](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf)

Compare \(x\) com \(y=gx\). Os termos de segunda e terceira ordem só aumentam a diferença inferior. Logo
\[
 \frac{2P(x)}{x^2}-\frac{2P(y)}{y^2}>
      \frac1w-\frac1{w+\log g}-\frac{1.325}{w^4}
 \ \ge\ \frac{v}{w(w+1)}-\frac{1.325}{w^4}.
\]
Com \(w\ge20\) e \(v\ge4/w^2\), a expressão final é maior que \(v/(2w^2)\), pois \(20/21-1.325/4>1/2\). Portanto
\[
                P(\lfloor x\rfloor)-P(y)/g^2
                                 >\frac{x^2 v}{4(\log x)^2}. \tag{3}
\]
Aplicamos (3) tanto ao par \((x_b,B)\) quanto a \((x_p,p)\). A hipótese (1) no menor argumento implica a condição em ambos.

Para \(r=y/g\ge0\), o erro entre \(T(\lfloor r\rfloor)\) e \(T(y)/g^2\) tem módulo no máximo \(r/2+r/(2g)\le r\), pela identidade \(T(y)/g^2=r^2/2+r/(2g)\). O excesso de \(T(\lceil r\rceil)\) acima de \(T(y)/g^2\) é no máximo \(3r/2+1\). No lado inferior de (2), os pisos de \(x_b\) e \(s\) custam no máximo \(2x_b\) em conjunto. O excesso canônico custa \(e/g^2<x_b/g\le x_b\). Assim temos a margem
\[
            T(\lfloor s\rfloor)-C(\lfloor x_b\rfloor)
                       >\frac{x_b^2 v}{4(\log x_b)^2}-3x_b.
\]
No lado superior, o teto triangular custa no máximo \(2x_p\) porque \(s<x_p\) e \(x_p\ge10^9\). Vale
\[
            P(\lfloor x_p\rfloor)-T(\lceil s\rceil)
                       >\frac{x_p^2 v}{4(\log x_p)^2}-2x_p .
\]
As duas margens são positivas. De fato \(v\ge4/(\log x_i)^2\) e \(x_i/(\log x_i)^4>4\) para \(i=b,p\). A última desigualdade segue da monotonicidade de \(e^w/w^4\) para \(w\ge20\) e de \(2^{20}/20^4>4\).

## Fatores que tendem a um

Há também uma versão assintótica mais apertada, uniforme para fatores \(g\) mesmo quando tendem a \(1\). Escreva \(F(w)=w^{3/5}(\log w)^{-1/5}\). Para qualquer \(0<a<0.212579\) fixo, existe \(A>0\) tal que (2) vale se \(x_*\) for suficientemente grande e
\[
              v\ge A(\log x_*+1)^2\exp(-aF(\log x_*)). \tag{4}
\]
Para demonstrar isso, seja \(I(x)=\int_2^x u/\log u\,du\). O teorema dos números primos com erro de Vinogradov–Korobov e somação parcial dão \(P(x)=I(x)+O_a(x^2e^{-aF(\log x)})\). Pode-se escolher no erro para \(\pi(x)\) um coeficiente ligeiramente maior que \(a\), e separar a integral em \(x^\lambda\) com \(\lambda<1\) suficientemente próximo de \(1\). [Bellotti, consequência do Teorema 1.3 para \(\pi\)](https://arxiv.org/pdf/2306.10680#page=3)

Para \(D(w)=e^{-2w}I(e^w)\), a identidade \(D'(w)=1/w-2D(w)\) e a expansão de dois termos dão \(D'(w)=-1/(2w^2)+O(w^{-3})\). A função é estritamente decrescente para \(w\) grande. Integrando apenas sobre os primeiros \(v\le1\) da diferença de logaritmos, temos
\[
  \frac{P(x)}{x^2}-\frac{P(gx)}{(gx)^2}
       \ \ge\ \frac{v}{4(\log x+1)^2}-O_a(e^{-aF(\log x)}).
\]
A estimativa é uniforme em \(g>1\), pois \(F\) cresce a partir de uma altura absoluta. O limiar \((w+1)^2e^{-aF(w)}\) decresce eventualmente, pois \(wF'(w)\to\infty\). Portanto (4), no menor argumento, absorve o erro para ambos e deixa em cada lado uma margem quadrática \(\gg x_i^2v/(\log x_i+1)^2\). Sob (4) esta margem domina \(3x_i\), pois \(x_i e^{-aF(\log x_i)}\to\infty\). Os mesmos erros de piso, teto e excesso canônico completam a prova.

## A descida pelo índice ordinal na faixa aberta

Ponha \(k=\pi(p)\) e tome \(g=p/k\). A nova ponta superior de (2) é exatamente \(\lfloor p/g\rfloor=k\). Assim \(P(k)\) é a soma genuína dos primos até o ordinal \(k\). Se \(k\) for primo, ele próprio é a nova parcela final.

Para \(B>36\,000\,000\,000\,000\), a hipótese \(x_*\ge10^9\) vale tanto para \(g=2\) quanto para \(g=p/k\), com \(g\ge2\) nos dois casos. De fato as cotas de Axler acima dão \(2P(y)/y^2<1/20\) para \(y\ge B\). Daí \(Y=C(B)-e>B^2/4>P(2B)\), então \(p>2B\). Além disso \(p\le Y<T(B)<B^2\). Como \(\pi(p)>p/\log p\) para \(p\ge17\), segue
\[
              Bk/p>B/\log p>B/(2\log B)>5\cdot10^{11}.
\]
O último passo usa que \(B/\log B\) cresce nesta faixa e que \(\log(36\cdot10^{12})<32\). A desigualdade \(p/k\ge2\) segue de contar somente os ímpares possíveis após 2 e retirar o composto ímpar 9. [Rosser–Schoenfeld, equação (3.5)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)

Para uma hipotética segunda coincidência, a descida proporcional com qualquer \(g\ge2\) também falha se \(B/g<10^9\). A cobertura contínua conhecida deixa somente o valor 28 como possível alvo nessa faixa inferior. Como \(C(9)=28<C(10)\), tal alvo exigiria \(9\le B/g<10\). Mas \(p>2B\) então dá \(p/g>18\) e \(P(\lfloor p/g\rfloor)>28\). Isto usa a cobertura finita apenas para a região dos índices descidos pequenos. Para \(B/g\ge10^9\) basta (1). Nenhum desses resultados descarta descidas que corrijam os índices em escalas diferentes.

## Verificações com prefixos genuínos

O verificador em [verificar_descida_proporcional.py](verificar_descida_proporcional.py) confirma \(P(p)\), \(P(B)\), a primalidade de \(p\), o corte canônico e \(k=\pi(p)\) nos exemplos. Usa Primesum no modo Deleglise–Rivat e Primecount, com uma thread. Os exemplos abaixo têm \(P(p)=T(t)\) exato, com excesso não primo positivo. Nas duas últimas colunas estão, respectivamente, \(T(\lfloor t/g\rfloor)-C(\lfloor B/g\rfloor)\) e \(P(k)-T(\lceil t/g\rceil)\) para \(g=p/k\).

| \(p\) | \(k\) | \(\lfloor Bk/p\rfloor\) | Margem inferior | Margem superior |
| --- | --- | --- | --- | --- |
| 44 467 195 021 | 1 894 541 497 | 395 577 890 | 570 936 425 936 318 | 11 319 215 901 914 077 |
| 3 698 556 899 839 | 132 563 927 578 | 25 339 821 592 | 1 703 165 351 021 303 069 | 41 001 755 717 162 720 178 |
| 8 895 645 933 511 | 309 101 198 255 | 58 158 385 329 | 8 472 407 070 030 382 189 | 211 128 079 978 603 216 415 |

No primeiro exemplo, \(1\,894\,541\,497\) é primo por divisão de tentativa. O verificador também confirma a desigualdade nas seis avaliações com escala \(g=2\) ou \(g=p/k\) dessas três linhas.

Os testes de quadratura nos ordinais não substituem os resíduos prescritos pelos cortes. Por exemplo, em \(p=1327\) temos \(t=516\), \(B=564\), \(k=217\), \(\pi(B)=103\) e \(e=144\). O segundo discriminante é \(1\,273\,489\), quadrado módulo \(217\cdot103\cdot1033=23\,088\,583\) pela raiz \(14\,302\,281\), embora não seja quadrado inteiro. Nos exemplos com \(p=3\,698\,556\,899\,839\) e \(p=8\,895\,645\,933\,511\), o segundo discriminante é quadrado módulo o próprio primo terminal. No último, o discriminante é \(11\,205\,681\,454\,340\,375\,089\,824\,193\), com raiz \(3\,301\,444\,976\,401\) módulo \(p\). O centro canônico é \(2B+1=3\,347\,488\,828\,113\) e não é essa raiz nem sua oposta. Isto identifica a diferença entre um teste de quadratura livre e a congruência com raiz prescrita no corte verdadeiro.
