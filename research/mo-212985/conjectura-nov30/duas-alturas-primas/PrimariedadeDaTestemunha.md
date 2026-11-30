# Testemunhas primas uniformes no fator quadrado

Seja \(B>0\) e escreva \(X=ds^2<4B^2\), com \(X\equiv1\pmod8\), \(s\ge1\) e \(d>1\) livre de quadrados. Assim \(s\) é ímpar e \(d\equiv1\pmod8\). Procuramos um primo \(R\in(B,2B]\) para o qual \(R^2+X\) não seja soma de dois quadrados. As duas afirmações abaixo valem para todo \(s\) admissível, com o limiar de \(B\) independente de \(s\).

- **Incondicionalmente**, dado \(A>0\), a testemunha existe para \(B\) suficientemente grande em função de \(A\) e \(d\le(\log B)^A\). O divisor primo que certifica a obstrução pode ser escolhido menor que uma potência fixa de \(\log B\) que depende de \(A\).
- **Sob GRH** para os três caracteres quadráticos de condutores \(4,d,4d\) especificados abaixo, a testemunha existe para \(B\) suficientemente grande com limiar absoluto, sem restrição adicional sobre \(d\). O divisor primo pode ser escolhido até \((\log B)^5\).

Em cada regime existe uma lista de primos \(R\) que depende de \(B,d\) e detecta, em conjunto, todos os fatores quadrados admissíveis. Uma aplicação incondicional diferente, com progressões em duas escalas de potências de \(B\), dá testemunhas para \(d\le B^\eta\) com algum \(\eta>0\) absoluto. [Faixa incondicional em altura grande](TestemunhasPrimasEmAlturaGrande.md)

## Do divisor pequeno ao primo na janela

Suponha que tenhamos um conjunto finito \(\mathcal Q\) de primos distintos \(q\equiv3\pmod4\), todos com \((-d/q)=1\), cujo produto exceda \(2B\). Como \(s<2B/\sqrt d<2B\), existe \(q\in\mathcal Q\) com \(q\nmid s\). Para esse \(q\), as raízes de \(a^2\equiv-ds^2\pmod q\) são duas classes não nulas opostas. Em cada classe, exatamente uma das \(q\) elevações módulo \(q^2\) continua sendo raiz. De fato, para \(t\) módulo \(q\), \((a+qt)^2+ds^2\equiv a^2+ds^2+2aqt\pmod{q^2}\) e \(2a\) é invertível módulo \(q\).

Se todos os \(q\) são menores que uma potência fixa de \(\log B\), Siegel–Walfisz dá um primo \(R\in(B,2B]\) em cada classe reduzida módulo \(q^2\), uniformemente nessas classes. A diferença das duas somas ponderadas de primos, avaliadas em \(2B\) e em \(B\), é \((1+o(1))B/\varphi(q^2)>0\). Uma elevação que deixa de ser raiz fornece \(v_q(R^2+X)=1\). Se uma soma de dois quadrados é divisível por \(q\equiv3\pmod4\), os dois termos antes de elevar ao quadrado são divisíveis por \(q\), porque \(-1\) não é resíduo módulo \(q\). A valoração 1, portanto, exclui a soma de dois quadrados. [Thorner e Zaman, §1.2, dedução de Siegel–Walfisz](https://arxiv.org/pdf/2108.10878#page=3)

## Escolha da lista por Linnik

Ponha \(L=\log B\). Para cada primo \(\ell_0\mid d\), escolhemos um resíduo não nulo módulo \(\ell_0\), com símbolo de Legendre \(-1\) num único fator de \(d\) e \(+1\) nos demais. Com a condição adicional \(c\equiv3\pmod4\), o teorema chinês dos restos dá uma classe reduzida \(c\pmod{4d}\). Todo primo \(q\equiv c\pmod{4d}\) satisfaz \((q/d)=-1\), com símbolo de Jacobi. A reciprocidade para \(d\equiv1\pmod4\) dá \((d/q)=-1\), e então \((-d/q)=1\).

Pelo teorema dos números primos, \([4L,8L]\) contém \(\asymp L/\log L\) primos. Quando \(d\le L^A\), no máximo \(\log(4d)/\log(4L)=O_A(1)\) deles dividem \(4d\). Escolha um primo \(\ell\) nesse intervalo que não divida \(4d\). Para cada \(b=1,\ldots,\ell-1\), a combinação \(q\equiv c\pmod{4d}\), \(q\equiv b\pmod\ell\) é uma classe reduzida módulo \(4d\ell\). O teorema de Linnik dá um primo nessa classe com \(q\ll(4d\ell)^{5.18}\ll_A L^{5.18(A+1)}\). As \(\ell-1\) classes dão primos distintos e cada um vale pelo menos 3. O produto excede \(2B\) para \(B\) suficientemente grande, pois seu logaritmo é pelo menos \((4L-1)\log3\). A lista \(\mathcal Q\) pode ser fixada por \(B,d\) antes de escolher \(s\). [Xylouris, Teorema 1.1](https://www.impan.pl/shop/publication/transaction/download/product/83078)

## Escolha da lista sob GRH

Nos inteiros coprimos a \(2d\), use \(\chi_4(n)=(-1/n)\) na notação de Kronecker e \(\chi_d(n)=(n/d)\). Os caracteres primitivos correspondentes a \(\chi_4,\chi_d,\chi_4\chi_d\) têm condutores \(4,d,4d\). A hipótese usada é GRH para as funções \(L\) desses três caracteres. Escreva \(\vartheta_0(y)=\sum_{q\le y,\ q\nmid2d}\log q\) e \(\vartheta_\chi(y)=\sum_{q\le y,\ q\nmid2d}\chi(q)\log q\), em ambos os casos sobre primos. A soma dos logaritmos dos primos elegíveis é
\[
 \sum_{\substack{q\le y,\ q\nmid2d\\\chi_4(q)=\chi_d(q)=-1}}\log q
   =\tfrac14\bigl(\vartheta_0(y)-\vartheta_{\chi_4}(y)
                    -\vartheta_{\chi_d}(y)+\vartheta_{\chi_4\chi_d}(y)\bigr).
\]
O termo principal vem do teorema dos números primos, com perda de no máximo \(\log(2d)\) ao remover os divisores de \(2d\). Para um dos três caracteres de condutor \(m\), a fórmula explícita sob GRH dá, uniformemente,
\[
 |\vartheta_\chi(y)|\ll \sqrt y\log^2(2my)
      +\log^2(2m)\log\log(3m)+\log(2d).
\]
A primeira parcela cobre a soma sobre zeros e o erro da truncagem. A segunda cobre os termos em zero da fórmula explícita. A passagem de \(\psi\) para primos custa \(O(\sqrt y\log^2 y)\), e a restrição aos primos coprimos a \(2d\) custa no máximo \(\log(2d)\). [Ernvall-Hytönen e Palojärvi, Teorema 29 e Lemas 17, 18, 21 e 30](https://arxiv.org/pdf/2003.01925)

Tome \(y=L^5\). Como \(m\le4d<16B^2\), os três erros são \(O(L^{9/2})\). O termo principal é \(y+o(y)\), uniformemente em \(d\). Logo a soma dos logaritmos dos primos elegíveis é \((1/4+o(1))L^5\). Como cada logaritmo vale no máximo \(5\log L\), podemos fixar \(\lceil2L\rceil\) desses primos, ainda sem usar \(s\). O produto excede \(2B\), e o módulo \(q^2\) usado na janela de \(R\) é no máximo \(L^{10}\). O passo final em módulo \(q^2\) é incondicional.

## Uma lista independente de \(s\) e o sinal do zero excepcional

Para cada \(q\) da lista fixada, tome os representantes \(1\le a<q\) com \((a/q)=-1\). Fixe um primo da janela em cada uma das classes \(a\) e \(a+q\pmod{q^2}\). Isso exige no máximo \(q-1\) primos por \(q\). Para todo \(s\) admissível, alguma base \(q\) da lista evita \(s\), e exatamente uma raiz da congruência módulo \(q\) tem símbolo \(-1\), pois \((-1/q)=-1\). Pelo menos uma das duas elevações fixadas dessa raiz dá valoração 1. A mesma lista de primos, com tamanho no máximo \(\sum_{q\in\mathcal Q}(q-1)\), serve para todos os \(s\).

Também é possível fixar a lista antes de conhecer \(d\). Basta tomar todos os primos \(q\equiv3\pmod4\) até um limite \(Q\) que cubra a construção correspondente. Isso dá uma lista de no máximo \(Q^2\) primos \(R\) escolhidos só em função de \(B\) e da faixa de \(d\). Neste caso a lista pode ser construída incondicionalmente por Siegel–Walfisz, ainda que a garantia de detecção para todos os \(d\) da faixa maior use GRH.

O sinal também permite substituir a última aplicação de Siegel–Walfisz por uma cota efetiva. Todo caráter real não principal módulo \(q^2\) vem do símbolo de Legendre módulo \(q\), pois o núcleo da redução módulo \(q\) tem ordem ímpar \(q\). Se houver um zero excepcional, nas duas classes escolhidas seu caráter vale \(-1\). Assim o fator \(\lambda\) do Teorema 1.1 de Thorner e Zaman é pelo menos 1. Com \(x=2B\), \(h=B\) e módulo \(q^2\) menor que uma potência fixa de \(\log B\), temos \(\lambda h/\varphi(q^2)\gg B/q^2>x^{32/37+1/100}\) para \(B\) suficientemente grande. O erro relativo tende efetivamente a zero. Cada classe escolhida contém então \(\gg B/(q^2\log B)\) primos. [Thorner e Zaman, Teorema 1.1](https://arxiv.org/pdf/2108.10878#page=1)

Se \(X\) é quadrado, \(R^2+X\) é uma soma de dois quadrados para todo \(R\). Nos regimes acima, exigir essa propriedade para todos os primos da janela caracteriza a quadratura de \(X\). Aplicar o critério ao encontro de somas exige uma obstrução em pelo menos uma das próprias parcelas primas. As duas construções dão a testemunha sob a premissa de que a parte livre de quadrados é maior que 1.
