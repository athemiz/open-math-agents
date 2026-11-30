# O fator da massa inferior no módulo do candidato adjacente

Escreva \(T(t)=t(t+1)/2\), \(P(x)=\sum_{\ell\le x,\,\ell\text{ primo}}\ell\), \(C(B)=T(B)-P(B)\) e \(A(m)=P(m-1)+m\). Fixe um encontro inferior genuíno \(Y=T(t)=C(B)\) e um inteiro candidato \(m>B\). Ponha
\[
 U=P(B),\qquad R=P(m-1)-P(B),\qquad h=B-t,\qquad J=B+t+1.
\]
O intervalo de \(R\) exclui os próprios corte inferior e candidato. Para \(\sigma\in\{1,-1\}\), defina \(d_\sigma=\gcd(U,R,m-\sigma)\).

Há duas exclusões para um candidato isolado, mesmo quando \(m\) é primo.

- **Ramo \(m+1\).** Um primo ímpar \(q\equiv3,5,6\pmod7\) em \(d_{-1}\) exclui \(A(m)=Y\). A divisibilidade \(7^2\mid d_{-1}\) também exclui a igualdade. Se \(7\mid d_{-1}\) num encontro, então \(7\mid h,J\).
- **Ramo \(m-1\).** Se \(h>3\), toda potência de primo \(q^a\mid d_1\) com \(q\ge5\) satisfaz \(q^a\le h+3\). Uma potência que excede \(h+3\) exclui \(A(m)=Y\).

O módulo aqui vem da soma prima inferior \(U\). O teste anterior com fatores de \(B(B+1)\) produz os discriminantes \(-3,5\). O argumento sobre o máximo divisor comum de \(h,J\) também dá informações no prefixo anterior. As condições deste texto alcançam, em particular, potências no fator \(J\) que são coprimas a \(h\). [Teste anterior com \(B(B+1)\)](../../cross248_adjacent_moduli.md) · [Cofatores no prefixo anterior](../../AnteriorCofactors.md)

## Prova inteira

Suponha \(A(m)=Y\). Como \(P(m-1)=U+R\), temos \(Y=U+R+m\) e \(T(B)=Y+U\). Logo \(Y\equiv T(B)\equiv\sigma\pmod{d_\sigma}\). Segue que ambos \(J-h=2t+1\) e \(J+h=2B+1\) têm quadrado congruente a \(\Delta_\sigma=8\sigma+1\pmod{8d_\sigma}\).

Para \(\sigma=-1\), o discriminante vale \(-7\). Por reciprocidade quadrática, \((-7/q)=(q/7)\) para o primo ímpar \(q\ne7\). Se \(q=7\), o quadrado congruente a \(-7\) é zero módulo 7 e é impossível módulo 49. Os dois centros então são múltiplos de 7 e suas soma e diferença mostram \(7\mid J,h\).

Cada potência \(q^a\mid d_\sigma\) de primo ímpar \(q\nmid\Delta_\sigma\) divide exatamente um de \(h,J\). De fato \(q^a\mid 2U=hJ\), e um divisor comum \(q\) de \(h,J\) faria o centro \(J-h\) zero módulo \(q\). Quando \(q^a\mid J\), segue \(h^2\equiv\Delta_\sigma\pmod{q^a}\). Para \(\sigma=1\), \(\Delta_1=9\) e, se \(q\ge5\), a potência tem de dividir uma das parcelas \(h-3,h+3\), que têm máximo divisor comum divisor de 6. Junto com a alternativa \(q^a\mid h\), isso dá o limite \(h+3\) para \(h>3\). Para os dois sinais vale a condição composta
\[
 \gcd(J,R,m-\sigma)_{\mathrm{ímpar}}\mid h^2-\Delta_\sigma.
\]
Com efeito, qualquer divisor ímpar de \(J\) divide \(U\), e basta reduzir o quadrado de \(J-h\) módulo o divisor indicado.

No ramo \(m-1\), se \(3^a\mid d_1\) com \(a\ge1\), cada índice \(r\in\{t,B\}\) satisfaz \(3^a\mid(r-1)(r+2)\). Ambos os fatores são múltiplos de 3 e diferem por 3. Cada índice é \(1\) ou \(-2\) módulo \(3^{\max(1,a-1)}\), logo \(h\equiv0,\pm3\) nesse módulo.

Se \(2^a\mid d_1\) com \(a\ge1\), o fator par de \((r-1)(r+2)\) é múltiplo de \(2^{a+1}\). Portanto \(h\equiv0,\pm3\pmod{2^{a+1}}\). No ramo \(m+1\), se \(2^a\mid d_{-1}\) e \(J\) é par, \(2^{a+1}\mid J\) porque \(h\) é ímpar. Como \((J-h)^2-h^2=J(J-2h)\) é múltiplo de \(2^{a+2}\), obtemos \(h^2\equiv-7\pmod{2^{a+2}}\).

## Aplicação com a última camada da peneira ainda presente

Seja \(q\ge3\) o maior primo até \(\sqrt{m-1}\) e suponha \(B\ge q\). Pare o crivo do intervalo \((B,m)\) no primo anterior a \(q\). Todo composto restante é divisível por \(q\), pois seu menor fator primo é maior que o limiar e não excede \(\sqrt{m-1}\). A soma filtrada, ainda com os múltiplos compostos de \(q\), dá \(R\pmod q\). Assim, se esse mesmo \(q\) divide \(U\) e \(m+1\) e está numa classe proibida módulo 7, basta que a soma já filtrada seja zero módulo \(q\) para excluir o candidato. A última camada dispensada pode incluir o quadrado \(q^2\). Nos outros limiares, ainda é preciso controlar as camadas que não são múltiplas do módulo usado.

## Controles genuínos

Teste nos 20 encontros inferiores já catalogados, usando em cada um o primeiro primo \(p\) com \(P(p)\ge Y\) como candidato \(m\). As condições excluem seis cortes. No maior, \(B=19.124.668.901.030\) e \(m=106.016.100.865.679\), o primo \(3\) divide \(U,R,m+1\) e \(-7\) não é quadrado módulo 3. Em \(B=663.430.730\), o ramo \(m-1\) falha na congruência de \(h\) no fator de \(J\). O verificador faz divisão experimental nos pequenos cortes até o terminal 4091 do catálogo e usa as somas previamente auditadas para os outros cortes. [Catálogo](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Verificador](check_shifted_moduli.py) · [Controles](controls.json)

~~~sh
python -B check_shifted_moduli.py --check controls.json
~~~

As duas exclusões exigem a presença de um fator no máximo divisor comum indicado. Uma igualdade com ambos os máximos divisores comuns unitários é compatível com o teste.
