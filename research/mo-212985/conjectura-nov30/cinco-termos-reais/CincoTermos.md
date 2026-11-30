# Três fatores da soma dos primos que um novo encontro teria de realizar

Seja \(P(n)\) a soma dos primos até \(n\). Em uma coincidência das duas somas, escreva \(S=P(p)=B(B+1)/2-P(B)\) e \(U=P(B)\). Então \(X=8S+1\) e \(X+8U=(2B+1)^2\). Considere a parte livre de quadrados positiva
\[
       d=\operatorname{sf}\big((X-8U)(X+16U)(X+72U)\big).
\]
Usamos \(X>8U\), como ocorre em toda a faixa ainda em aberto. A escolha dos três deslocamentos faz com que os fatores, em um encontro triangular, sejam simultaneamente normas do mesmo corpo quadrático, até o sinal. Uma família infinita de \(d\) passa em todos os testes de solubilidade local da curva abaixo e mesmo assim é impossível para um encontro. Para \(d=73\) as duas curvas elípticas associadas têm posto um. [Limites para os cortes em aberto](../divisores-nos-centros/DoisDivisoresNaTravessia.md) · [Demonstração da finitude por classe](AlturasPorClasse.md).

Suponha \(X=(2t+1)^2\). Divida \(2t+1,2B+1\) pelo seu máximo divisor comum e chame os inteiros coprimos resultantes de \(a,b\). Ambos são ímpares e \(1<r=b/a<\sqrt2\). Depois de remover o fator quadrado comum, os três inteiros são
\[
       A=2a^2-b^2,\qquad C=2b^2-a^2,\qquad H=9b^2-8a^2 .
\]
São positivos e valem 1 módulo 8. O primeiro é o oposto de \(b^2-2a^2\), o segundo é o oposto de \(a^2-2b^2\) e o terceiro é \((3b)^2-2(2a)^2\). Portanto **todo primo que divide \(d\) vale 1 ou 7 módulo 8**. De fato, se 2 é não resíduo em um primo ímpar \(q\), a divisibilidade de uma norma \(m^2-2n^2\) por \(q\) implica \(q\mid m,n\); a retirada do quadrado \(q^2\) e a repetição dão valoração par. A normalização por um quadrado comum preserva essa paridade.

Na lista de encontros genuínos das duas somas, todos os **onze valores maiores que 28** são excluídos por algum dos primos \(3,5,11,13,19\) com valoração ímpar nesse produto. Por exemplo, \(B=77\,569\,266\,495\) tem testemunha 19 e \(B=310\,800\,308\,114\) tem testemunha 13. No encontro menor, \(B=4,\ S=5\), os fatores são \(1,121,401\) e o critério global abaixo exclui \(d=401\). Em \(S=28,\ B=9\), os fatores são \(89,497,1449\) e \(d=145\,337=23\cdot71\cdot89\). A razão \(r=19/15\) dá uma solução racional. [Dados das diagonais](../../auditoria_normas_a154587.json) · [Verificador](conferir_cinco.py).

Para a própria classe de 28, o crivo das três formas determina uma única divisão dos fatores \(23,71,89\). A enumeração exata das direções primitivas até \(10^9\) e um argumento sobre as somas dos primos eliminam todos os múltiplos e todas as direções nessa faixa, com a exceção de 28. [A classe de 28 em todas as alturas](ClasseDe28.md).

O Lean verificou a identidade de norma para o produto, a paridade das valorações inertes e as onze exclusões arquivadas acima de 28, inclusive quatro testemunhas com expoente 3. [Teoremas e tabela em Lean](NormasDosTresTermos.lean).

## Uma família infinita passa localmente e falha na condição global

Suponha que \(d\) seja um produto de primos distintos \(q\equiv1\bmod8\), todos resíduos quadráticos uns dos outros. Para cada \(q\mid d\), exija pelo menos uma das condições
\[
  (3/q)=-1,\qquad\text{ou}\qquad (10/q)=(-7/q)=-1 .
\]
Então **nenhuma coincidência triangular tem esse \(d\)**. O produto vazio \(d=1\) também é impossível.

Com efeito, os fatores têm a forma \(L_j=a^2+j(b^2-a^2)\) para \(j=-1,2,9\). Cada \(L_j\) é coprimo a \(b^2-a^2\), logo \(\gcd(L_i,L_j)\mid j-i\). Nenhum primo ímpar inerte divide \(A\) ou \(C\), pois dividiria \(a,b\). Em particular \(\gcd(A,C)=\gcd(A,H)=1\) e \(\gcd(C,H)\mid7\). Assim a única possibilidade de um primo aparecer em duas partes livres de quadrados é o 7. Mas cada parte livre de quadrados vale 1 módulo 8 e os primos de \(d\) valem 1 módulo 8. O fator adicional 7 em uma dessas partes seria impossível. Portanto cada \(q\mid d\) pertence a exatamente uma delas, e as outras duas partes livres de quadrados são resíduos não nulos módulo \(q\).

Se \(q\) pertence à parte livre de \(A\), temos \(b^2\equiv2a^2\bmod q\), e \(C,H\) se reduzem a \(3a^2,10a^2\). Isso exige \((3/q)=(10/q)=1\). Se \(q\) pertence à de \(C\), então \(A,H\) se reduzem a \(3b^2,-7b^2\) e exigem \((3/q)=(-7/q)=1\). A hipótese elimina as duas opções. Logo \(A,C\) são ambos quadrados. Mas \(A,a^2,b^2,C\) seriam quatro quadrados distintos em progressão aritmética de diferença \(b^2-a^2>0\), contrariando o teorema de Fermat. A mesma conclusão vale para \(d=1\). [González-Jiménez e Xarles, progressões de quadrados](https://mat.uab.es/~xarles/rudin.pdf).

Há exemplos com qualquer número de fatores. Por Dirichlet e pelo teorema chinês dos restos, pode-se escolher cada novo primo congruente a 73 módulo 840 e a 1 módulo cada fator anterior. Pela reciprocidade quadrática eles são resíduos mútuos; as classes módulo 5 e 7 dão \((10/q)=(-7/q)=-1\).

Para verificar o contraste local, a curva de gênero dois correspondente é
\[
     d z^2=F(r),\qquad F(r)=(2-r^2)(2r^2-1)(9r^2-8).
\]
Em toda essa família há pontos reais com \(1<r<\sqrt2\), e pontos em cada \(\mathbb Q_\ell\). Em 2 use \(r=1\) e \(d\equiv1\bmod8\). Em 7 e em cada \(\ell\mid d\), \(r=\sqrt2\) existe localmente. Essa raiz é simples sobre o corpo de característica zero. Em 3, os valores \(F(1)=1\) e \(F(1/3)=17(7/9)^2\) representam as duas classes de unidades, após remover quadrados. Nos primos 5, 11, 13, \(F(1)\) é quadrado e o valor em \(r=2,4,2\), respectivamente, é unidade não quadrada. Em cada um desses primos pode-se levantar uma raiz quadrada não nula da unidade correspondente. Nos demais primos \(\ell\ge17\) a redução é boa: as raízes de \(F\) são distintas e finitas fora de \(2,3,5,7\). O limite de Hasse–Weil \(\ell+1-4\sqrt\ell>0\) fornece ponto na curva projetiva lisa, que se levanta por Hensel. [Poonen, corolário 7.2.1](https://math.mit.edu/~poonen/papers/Qpoints.pdf).

O valor \(73\) passa ainda por dois testes globais de posto positivo. Nos modelos elípticos da [nota sobre alturas](AlturasPorClasse.md), os dois pontos racionais são \((-1089,23562)\) e \((197192/289,28980944/4913)\). Nenhum é de torção, e PARI dá posto exatamente um em ambas as curvas. O impedimento demonstrado aqui recai sobre a existência de uma só razão \(b/a\) com os três fatores exigidos. A exclusão dessas classes e dos onze controles não obriga uma futura diagonal genuína a cair em uma classe proibida.
