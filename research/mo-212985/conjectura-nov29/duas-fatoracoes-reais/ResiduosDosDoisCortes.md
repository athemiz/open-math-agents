# Resíduos do corte inferior nos vizinhos da soma prima

Sejam \(T(n)=n(n+1)/2\), \(P(x)\) a soma dos primos até \(x\) e \(C(x)=T(x)-P(x)\). Para um encontro inferior genuíno \(Y=C(B)=T(t)\), escreva \(U=P(B)\), \(h=B-t\) e \(J=B+t+1\). Então \(2U=hJ\). Seja \(p=p_j\) o primeiro primo com \(P(p)\ge Y\) e seja \(q=p_{j+k}\) um primo de posição diferente. Denote por \(I_k=|P(q)-P(p)|\) a soma dos \(|k|\) primos entre os dois cortes, incluindo o extremo maior.

**Cada um dos 19 alvos do catálogo além de 1 e 28 tem uma testemunha de módulo primo num dos dois vizinhos imediatos de \(p\)**. Os dois casos que exigiam raio 28 ou 52 usando apenas divisores do alvo passam a raio um usando um primo que divide \(T(B)\). Dezoito alvos têm uma testemunha forte com módulo 2, 3 ou 5. O corte \(B=30.808\) tem testemunha com módulo 13. O teste usa \(P(B)\), \(P(q)\) e o salto conhecido. [Catálogo](../../cobertura_36t.json) · [Raio com os divisores do alvo](../testemunhas-de-um-prefixo/README.md) · [Certificado](transported_witnesses.json)

## Transporte pelo corte inferior

Se \(d>1\) divide \(T(B)\), o encontro inferior fornece \(Y\equiv -U\pmod d\). Logo um vizinho com \(P(q)+U\equiv0\pmod d\) e \(I_k\not\equiv0\pmod d\) exclui \(P(p)=Y\). O teste permite um resíduo não nulo para a própria soma \(P(q)\). No caso geral, um encontro no centro exige

\[
                 P(q)+U\equiv \operatorname{sgn}(k) I_k\pmod d.                 \tag{1}
\]

Qualquer desigualdade entre os dois resíduos exclui o encontro, inclusive quando ambos são não nulos. A identidade exata é \(P(q)+U-\operatorname{sgn}(k)I_k-T(B)=P(p)-Y\), portanto a comparação geral equivale a testar o erro no centro módulo \(d\). O raio um do catálogo usa a condição de resíduo zero no vizinho e salto de resíduo não nulo. [Aritmética em Lean](TransportedResidues.lean)

| \(B\) | \(U=P(B)\) | \(p\) | Predecessor \(q\) | \(P(q)\) | \(d\mid T(B)\) | \(P(q)\bmod d\) | \(p\bmod d\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2.923 | 570.145 | 7.937 | 7.933 | 3.698.773 | 2 | 1 | 1 |
| 2.432.340 | 208.375.560.692 | 9.239.887 | 9.239.873 | 2.749.756.674.715 | 3 | 1 | 1 |

Em ambas as linhas, \(U\equiv-1\pmod d\), de modo que o resíduo 1 do predecessor é exatamente o resíduo transportado do alvo. O salto \(p\) tem resíduo 1. Os sucessores imediatos também produzem testemunhas com os mesmos módulos. Para um exemplo de (1) com dois resíduos não nulos, use \(B=2.923\), o predecessor acima e \(17\mid T(B)\). O resíduo observado é 14 e o exigido pelo salto é \(-7.937\equiv2\pmod{17}\). O certificado registra também pelo menos uma comparação de dois resíduos não nulos em cada um dos 19 alvos.

Há cinco famílias naturais. Na tabela \(d\) pode ser qualquer divisor maior que um da segunda coluna. Nas famílias com coeficiente 8, \(d\) é automaticamente ímpar.

| Família | \(d\) divide | Expressão que deve ser zero no centro |
|---|---|---|
| Alvo | \(Y\) | \(P(p)\) |
| Soma prima inferior | \(U=hJ/2\) | \(P(p)-T(B)\) |
| Centro triangular | \((2t+1)^2\) | \(8P(p)+1\) |
| Índice inferior | \(T(B)\) | \(P(p)+U\) |
| Centro inferior | \((2B+1)^2\) | \(8(P(p)+U)+1\) |

Cada expressão é \(A P(p)+c\), com \(A=1\) ou 8. No vizinho a expressão deve ter resíduo \(\operatorname{sgn}(k)A I_k\). Em particular, resíduo zero no vizinho e \(d\nmid I_k\) dão uma testemunha. Essa dedução independe de fatores comuns às duas somas genuínas. Na linha da soma prima inferior pode-se usar qualquer divisor de \(h/\gcd(2,h)\) ou de \(J/\gcd(2,J)\).

## Os módulos 2, 3 e 5 sempre estão disponíveis

Pelo menos um de \(Y,U,T(B)=Y+U\) é par. O primo 3 divide \(Y\) ou \(2t+1\), examinando \(t\bmod3\). Se 5 não divide \(Y(2t+1)T(B)(2B+1)\), então \(t\) e \(B\) têm classe 1 ou 3 módulo 5. Se as classes forem iguais, \(5\mid h\). Se forem distintas, \(5\mid J\). Em ambos os casos \(5\mid U\) por \(2U=hJ\).

Escreva \(E=P(p)-Y\) para o excesso real e \(q_+=p_{j+1}\). Para \(\ell\in\{2,3,5\}\) e \(p>5\), uma família que admite módulo \(\ell\) fornece testemunha forte no predecessor se \(E\equiv p\pmod\ell\), e no sucessor se \(E\equiv-q_+\pmod\ell\). As condições são exatas para cada um desses vizinhos. O salto é um primo maior que \(\ell\), e a expressão observada no vizinho reduz a \(A(E-p)\) ou \(A(E+q_+)\). Assim todo excesso real ímpar é detectado nos dois vizinhos. Se \(p\equiv q_+\pmod3\), todo excesso real não múltiplo de 3 é detectado em pelo menos um deles. Nessa configuração, a ausência de testemunhas fortes implica \(6\mid E\).

## Raridade dos alvos invisíveis em todos os primos das cinco famílias

Para \(U>0\), ponha

\[
R=\operatorname{rad}\bigl(Y U (2t+1)T(B)(2B+1)\bigr).
\]

Todos os restos exigidos no centro se verificam simultaneamente em todos os módulos primos das cinco famílias se e somente se \(R\mid E\). De fato a diferença entre a expressão observada e a expressão no alvo é \(AE\), e \(A\) é invertível para cada módulo testado. Logo \(R\ge p\) garante que todo erro positivo seja visível em algum primo dessas famílias, pois \(0\le E<p\).

Para cada \(\epsilon>0\), entre \(X\le t\le2X\) há **\(O_\epsilon(X^{1/3+\epsilon})\)** índices capazes de falhar esse teste de tamanho. A afirmação inclui os encontros inferiores genuínos, e a sua prova já usa apenas \(Y\) e \(2t+1\). No cruzamento canônico da massa \(T(t)\), o teorema dos números primos e a soma parcial dão \(p\asymp X\sqrt{\log X}\). Os inteiros \(t,t+1,2t+1\) são coprimos dois a dois e \(\operatorname{rad}(t(t+1))\le2\operatorname{rad}(Y)\). Portanto, se \(R<p\), com \(\rho(n)=n/\operatorname{rad}(n)\) vale

\[
\rho(t)\rho(t+1)\rho(2t+1)\gg X^2/\sqrt{\log X}.
\]

Ao menos um dos três valores é \(\gg X^{2/3}(\log X)^{-1/6}\). Para \(0<\alpha<1\), escreva \(\rho(n)^\alpha=\sum_{d\mid n} g(d)\) por meio da função multiplicativa não negativa \(g\), com \(g(\ell)=0\) e \(g(\ell^a)=\ell^{(a-1)\alpha}-\ell^{(a-2)\alpha}\) para \(a\ge2\). O produto de Euler que majora \(\sum_{n\le5X}\rho(n)^\alpha/(5X)\) converge. Para cada primo \(\ell\) sua contribuição além de 1 é no máximo \(\ell^{\alpha-2}/(1-\ell^{\alpha-1})\). Assim a quantidade de \(n\le5X\) acima do limiar é \(O_\alpha(X^{1-2\alpha/3}(\log X)^{\alpha/6})\). Cada \(n\) determina até três índices \(t\), e se escolhe \(\alpha<1\) suficientemente próximo de 1. Para os fatores \(Y\) sozinhos, o argumento correspondente usa duas formas inteiras. [Teste anterior e seu momento de Euler](../testemunhas-de-um-prefixo/CompleteWitnesses.md)

Um primo que falta no centro pode ser transformado em testemunha do tipo resíduo zero num vizinho posterior. Para o módulo fixado, o valor de \(P(q)\bmod d\) que zera a expressão é uma classe prescrita. Uma sequência de \(d\) primos consecutivos congruentes a 1 módulo \(2d\) percorre todas essas classes. A existência de sequências arbitrariamente adiante é a mesma usada no resultado anterior. O argumento de raridade refere-se à visibilidade em algum primo e não dá uma cota uniforme para a distância até esse vizinho.

A forma uniforme do momento no estudo anterior dá ainda \(O(X^{1/3}\exp(C\sqrt{\log X/\log\log X}))\) índices na estimativa de raridade acima. Para ver isso, tome \(\alpha=1-\delta\), com \(\delta=(\log X\log\log X)^{-1/2}\). O logaritmo do produto de Euler fica em \(O(1/(\delta\log(1/\delta)))\). Dividir o momento pelo limiar elevado a \(\alpha\) dá o fator \(X^{1/3+2\delta/3}(\log X)^{\alpha/6}\), o que produz a estimativa. [Estimativa uniforme do momento](../testemunhas-de-um-prefixo/CompleteWitnesses.md)

## Separação de dois rótulos de grande divisor no mesmo cruzamento

Suponha um encontro exato em altura suficientemente grande, ponha \(L=\log p\) e escolha lags não nulos \(k,l\) com \(|k|,|l|\le L\). Seja \(d_t\mid (t+\epsilon)/\gcd(2,t+\epsilon)\) para \(\epsilon\in\{0,1\}\) e seja \(d_J\mid J/\gcd(2,J)\), ambos maiores que um. Suponha que os vizinhos passem os testes \(d_t\mid P(p_{j+k})\) e \(d_J\mid P(p_{j+l})-T(B)\), respectivamente. Então

\[
\left(|k|\frac{t+\epsilon}{d_t}\right)
\left(|l|\frac{J}{d_J}\right)\ge(4-o(1))\sqrt L .                         \tag{2}
\]

Num encontro exato, os rótulos implicam \(d_t\mid I_k\) e \(d_J\mid I_l\). Ponha \(\mu_k=I_k/|k|\) e \(\mu_l=I_l/|l|\). As frações \(\mu_k/(t+\epsilon)\) e \(2\mu_l/J\) têm denominadores reduzidos no máximo iguais aos dois fatores à esquerda de (2).

A expansão \(2P(x)/x^2=1/\log x+1/(2\log^2x)+1/(2\log^3x)+O((\log x)^{-4})\) mostra que cada um dos intervalos \((p-p/L^2,p]\) e \((p,p+p/L^2]\) tem \(\gg p/L^3\) primos. De fato a diferença dos termos suaves para \(P\) é \(\asymp p^2/L^3\), supera os dois erros \(O(p^2/L^4)\) e cada parcela é \(O(p)\). Isso dá \(\mu_k,\mu_l=p+O(p/L^2)\) uniformemente para os lags considerados. No encontro genuíno \(p\sim B\sqrt L\), \(t\sim B\), \(J\sim2B\) e \(h\sim B/(2L)\), pela mesma expansão e por \(2U=hJ\). Por isso

\[
\frac{\mu_k}{t+\epsilon}-\frac{2\mu_l}{J}
=\frac{\mu_k-\mu_l}{t+\epsilon}
 +\frac{\mu_l(h+1-2\epsilon)}{J(t+\epsilon)}
=\frac{1+o(1)}{4\sqrt L}>0.
\]

Frações distintas com denominadores \(a,b\) distam pelo menos \(1/(ab)\), o que prova (2). A restrição depende dos dois produtos reais e vale mesmo se os dois rótulos estiverem no mesmo vizinho. Ela exclui um encontro quando os rótulos mencionados existem e o produto exibido é menor que \(c\sqrt L\) para \(c<4\) fixo. A existência desses rótulos não decorre da separação. [Rótulos anteriores apenas em \(t,t+1\)](../alvo-primitivo/NeighborFactors.md) · [Expansão de \(P\), equação (1.4)](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf#page=3)

## Verificação

O programa reconstrói a vizinhança de cada primo de cruzamento com um crivo segmentado, verifica a não primalidade do corte inferior e avalia \(P(B)\) e cada um dos 40 vizinhos com Deléglise–Rivat. Os dois novos casos e os três maiores cortes também têm os três prefixos recalculados por Lagarias–Miller–Odlyzko. Um crivo completo até \(9.239.933\) confirmou separadamente os seis prefixos dos dois novos casos. O cálculo dos resíduos usa as somas dos vizinhos e o salto local. O predecessor verifica que \(p\) é o cruzamento canônico. A linha de controle em 28 passa nos dois lados.

Execute o comando abaixo para comparar o resultado com o certificado. A opção --write regenera o arquivo. [Verificador](check_transported_witnesses.py)

    python -B check_transported_witnesses.py --primesum CAMINHO

Lean 4.33.1 verificou o transporte por \(T(B)\) e a conclusão da testemunha com resíduo zero, ambos para as somas genuínas da declaração. A auditoria de cada teorema lista apenas propext, Classical.choice e Quot.sound. [Fonte Lean](TransportedResidues.lean)
