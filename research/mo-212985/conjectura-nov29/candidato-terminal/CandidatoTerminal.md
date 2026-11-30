# Um divisor que excluiria o próximo primo

Escreva \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\,q\text{ primo}}q\) e \(C(B)=T(B)-P(B)\). Partimos de um encontro inferior verdadeiro, isto é, \(Y=T(t)=C(B)\) com \(B\) não primo. A questão é se o mesmo \(Y\) pode ser soma de um prefixo primo.

Para qualquer inteiro \(m\ge1\), ponha \(A(m)=P(m-1)+m\). A sucessão é estritamente crescente, pois

\[
 A(m+1)-A(m)=1+m\,\mathbf 1_{\{m\text{ primo}\}}.
\]

Em cada primo \(p\), temos \(A(p)=P(p)\). Assim, se \(A\) salta por cima de \(Y\), a soma prima já está excluída. Se \(A(m)=Y\), esse \(m\) é único e o problema se reduz à primalidade do próprio \(m\). Em particular, a conjectura equivale à seguinte afirmação de divisibilidade. Para todo encontro inferior com \(B>1200\) e \(t\ne7\), se \(A(m)=Y\) e \(m>1\), existe um primo \(q\) com \(q^2\le m\) e \(q\mid m\). O caso \(B\le1200\) já foi demonstrado diretamente. [Equivalência formal](TerminalCandidate.lean) · [Resultado para os casos pequenos](../../BaseDaProva.lean)

## Os dois casos no intervalo entre primos consecutivos

Seja \(p\) o primeiro primo cujo prefixo chega a \(Y\) e seja \(u\) o primo anterior. Suponha \(Y>P(u)\) e escreva \(E=P(p)-Y\), \(d=p-u\). Os valores de \(A\) entre \(u+1\) e \(p\), inclusive, são exatamente os inteiros de \(P(u)+u+1\) a \(P(p)\). Isso dá uma partição exata dos casos.

* Se \(E\ge d\), temos \(A(u)<Y<A(u+1)\). Nenhum inteiro realiza \(A(m)=Y\).
* Se \(0\le E<d\), o único candidato é \(m=Y-P(u)=p-E\). Um divisor próprio de \(m\) exclui uma tripla. Se \(m\) é primo, a consecutividade de \(u,p\) implica \(m=p\) e \(E=0\).

O exemplo \(Y=435=T(29)=C(34)\) mostra por que uma prova que usa essa via precisa lidar com o segundo caso. A soma dos primos até 53 é 381. O candidato é \(435-381=54\), divisível por 2. Para \(Y=10\,296=T(143)=C(160)\), a soma até 337 é 10.191 e a parcela que falta é 105, menor que 337. O salto após 337 exclui esse alvo. Já em 28 a parcela que falta depois do primo 7 é 11, precisamente o primo seguinte. [Valores dos prefixos genuínos](../niveis-do-deficit/catalogo/catalog.json)

## Onde procurar o divisor na faixa aberta

Se \(A(m)=T(t)=C(B)\), com \(L=\log B>31.4\), o próprio intervalo \([1,B-t]\) contém todos os possíveis menores fatores de um candidato composto. De fato, \(h=B-t>0\) e \(h(B+t+1)=2P(B)>B^2/L\), logo \(h>B/(2L)\). Por outro lado, se \(m>\lceil2B\sqrt L\rceil=x\), então \(A(m)>P(x)\). Temos \(\log x<2L\) e \(2P(x)>x^2/\log x>2B^2\), o que contradiz \(Y\le T(B)<B^2\). Portanto \(m\le x<h^2\). A última desigualdade segue de \(e^L>12L^{5/2}\) para \(L\ge31.4\), por monotonicidade de \(e^L/L^{5/2}\). As cotas de soma prima usadas aqui valem nessa faixa. [Axler, teorema 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

## Uma congruência usando os primos inferiores

Para um candidato na faixa \(B<m<h^2\), tome qualquer primo \(\ell\le h\). Seja \(S_\ell\) a soma dos inteiros de \((B,m)\) que escapam à divisão por todos os primos até \(h\), omitindo \(\ell\) do teste de divisão. Então

\[
 \ell\mid m\quad\Longleftrightarrow\quad
 S_\ell\equiv 2T(t)-T(B)\pmod\ell.
\]

De fato, todo composto no intervalo tem fator primo menor que \(h\). As parcelas extras de \(S_\ell\) são assim múltiplas de \(\ell\), enquanto os primos do intervalo são todos maiores que \(h\). A soma dos primos no intervalo é \(P(m-1)-P(B)=Y-m-P(B)\), e \(Y-P(B)=2T(t)-T(B)\). Temos \(m>B\) em qualquer possível segundo encontro e também em qualquer candidato na faixa acima de \(L=31.4\), pois \(A(B)\le P(B)+B<C(B)\) pela cota superior \(2P(B)<1.02B^2/L\). [Axler, teorema 1.1](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Escrevendo \(M_\ell=\prod_{q\le h,\,q\ne\ell,\,q\text{ primo}}q\), a inclusão e exclusão dá ainda

\[
 S_\ell=\sum_{d\mid M_\ell}\mu(d)d
 \left(T\!\left(\left\lfloor\frac{m-1}d\right\rfloor\right)
       -T\!\left(\left\lfloor\frac Bd\right\rfloor\right)\right).
\]

O mesmo crivo pode eliminar a soma prima em ambos os extremos. Defina \(W_\ell(x)=\sum_{1\le n\le x,\,(n,M_\ell)=1}n\). Para \(h\le x<h^2\), os termos até \(h\) que sobrevivem são 1 e potências de \(\ell\). Acima de \(h\), os compostos sobreviventes ainda são múltiplos de \(\ell\). Portanto \(W_\ell(x)\equiv 1+P(x)-P(h)\pmod\ell\). Em um candidato com \(A(m)=C(B)\), isso dá a fórmula

\[
 m\equiv T(B)+2-2P(h)-W_\ell(B)-W_\ell(m-1)\pmod\ell .
\]

As duas somas à direita podem ser calculadas por pisos usando apenas os primos até \(h\). O núcleo da omissão de um divisor no intervalo também foi formalizado. [Lema em Lean](DivisorOmitido.lean)

Para excluir uma segunda solução, ainda é preciso demonstrar que **todo** encontro inferior posterior a 28 em que \(A(m)=Y\) fornece um divisor. A congruência faz o teste depender das posições efetivamente ocupadas no intervalo. A identidade \(2P(B)=h(B+t+1)\) por si só não garante que a congruência ocorra para algum \(\ell\). O exemplo 435 fornece um divisor concreto em um caso. A afirmação universal de cobertura continua aberta.
