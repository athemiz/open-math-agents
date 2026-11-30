# Classes que são produtos de dois primos 7 módulo 8

Seja \(d=\operatorname{sf}(ACH)\) a classe de uma possível coincidência tripla, na faixa positiva das três formas, e sejam \(q,r\) primos distintos congruentes a 7 módulo 8. **Se \(d=qr\), então duas das três formas \(A,C,H\) são quadrados.** Em consequência, nenhuma coincidência nessa classe ocorre com \(B\le\exp(10^{259})\). Há ainda uma exclusão em toda altura sempre que um dos dois primos é 7, ou quando \((3/q)=-1\) ou \((3/r)=-1\). Por exemplo, \(d=31r\) é impossível para todo primo \(r\equiv7\bmod8\) diferente de 31. [Formas e coprimalidade](../cinco-termos-reais/CincoTermos.md) · [Classificação efetiva das direções com duas formas quadradas](ClassesPrimas.md)

De forma equivalente, para uma classe desse tipo ainda poder ocorrer em qualquer altura, **ambos os primos devem ser 23 módulo 24**. De fato, para um primo 7 módulo 8 as únicas possibilidades são 7 e 23 módulo 24. A reciprocidade quadrática dá \((3/\ell)=-1\) na primeira e \(+1\) na segunda.

Use os centros ímpares primitivos \(a,b\) e as formas
\[
 A=2a^2-b^2,\qquad C=2b^2-a^2,\qquad H=9b^2-8a^2.
\]
A primeira é coprima às outras duas; \(\gcd(C,H)\) divide 7. Cada parte livre vale 1 módulo 8. Se 7 não aparece com valoração ímpar simultaneamente em \(C,H\), as únicas contribuições ímpares são \(q,r\), uma vez cada. Como ambas são 7 módulo 8, precisam ir para a mesma forma, deixando as demais quadradas.

Se 7 tem expoente ímpar em \(C,H\), ele desaparece do produto livre e nenhum de \(q,r\) pode ser 7. Para as duas partes livres valerem 1 módulo 8, uma deve ser \(7q\) e a outra \(7r\). Isso faria \(A\) quadrado. Contudo \(7\mid C\) implica \(a^2\equiv2b^2\bmod7\), com \(7\nmid b\) pela coprimalidade, e assim \(A\equiv3b^2\bmod7\). O número 3 é não resíduo em 7. Isso exclui o único caso com distribuição entre formas diferentes. [Obstrução em 7 verificada em Lean](ObstrucaoEmSete.lean)

Quando \(q,r\) estão em \(H\), os quatro quadrados \(A,a^2,b^2,C\) estão em progressão aritmética não constante, o que é impossível. Quando estão em \(A\), em cada \(\ell=q,r\) os quadrados \(C,H\) são congruentes a \(3a^2,10a^2\), de modo que \((3/\ell)=(5/\ell)=1\). Quando estão em \(C\), os quadrados \(A,H\) são congruentes a \(3b^2,-7b^2\), portanto \((3/\ell)=1\) em ambos, e \((-7/\ell)=1\) quando \(\ell\ne7\). Se um divisor é 7, a condição \((3/7)=1\) já falha. Essas implicações também excluem em toda altura os casos em que as duas opções de alocação falham por primos diferentes.

No intervalo efetivo \(31{,}4<\log B\le10^{259}\), a única direção com duas formas quadradas admitida pelos limites de altura teria \(C=2b^2-a^2\) com valoração 1 em 23 e 2521. Como \(2521\equiv1\bmod8\), sua classe não é produto de dois primos 7 módulo 8. As coincidências triplas menores já estão cobertas pelo certificado geral. Uma família de duas formas quadradas continua em aberto além do intervalo quando ambas as condições de símbolo de ao menos uma alocação são satisfeitas.
