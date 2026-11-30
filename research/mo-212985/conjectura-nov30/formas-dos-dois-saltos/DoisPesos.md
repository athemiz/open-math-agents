# Duas equações com somas de primos vizinhas caracterizam um encontro triplo

Sejam \(T(t)=t(t+1)/2\), \(P(n)\) a soma dos primos até \(n\) e \(C(n)=T(n)-P(n)\). Parta de uma coincidência \(Y=T(t)=C(B)\) e tome o primeiro primo \(p\) com \(P(p)\ge Y\). Denote por \(q,r\) os dois primos imediatamente seguintes, em ordem, e ponha \(U=P(B)\). Na faixa em aberto, \(\log B>31.4\).

Use as somas imediatamente antes de \(p\) e depois de cada um dos dois primos seguintes. Para \(s=q,r\), ponha \(Q=P(s)-P(p)\) e forme
\[
 N(Q)=Q\big(8P(p-1)+1\big)+p\big(8(P(s)+U)+1\big).
\]
Os dois pesos são \(Q_1=q\) e \(Q_2=q+r\).

**Teorema.** Na faixa acima, \(Y=P(p)\) se e somente se cada uma das duas equações
\[
                    Q_i a_i^2+p b_i^2=N(Q_i),\qquad i=1,2
\]
admite uma solução em inteiros ímpares positivos. Os pares de incógnitas são independentes. Se as duas soluções existem, são únicas e valem \((2t+1,2B+1)\) nas duas equações. O teorema vale também trocando-se a posição do deslocamento \(8U\) entre as duas somas da definição. Nenhuma hipótese sobre o produto dos discriminantes dos primos vizinhos é necessária.

## Por que os dois pares coincidem

Escreva \(x=2t+1,\ y=2B+1,\ E=P(p)-Y\), com \(0\le E<p\), e
\[
 A=8P(p)+1=x^2+8E,\qquad D=A+8U=y^2+8E .
\]
Os incrementos \(p,Q\) se cancelam na definição de \(N(Q)\), dando \(N(Q)=QA+pD\). Se \(E=0\), os pares \((x,y)\) resolvem as duas equações.

Para a recíproca, as estimativas de soma prima dão \(p>5B,\ p<1.05B\sqrt{\log B},\ t>0.98B,\ B-t<0.52B/\log B\). Em particular \(D<(0.401p)^2+8p<p^2/5\) nessa faixa. Temos \(p<q<r<2p\). Por exemplo, o teorema de Nagura aplicado a \(p+1\) e a \(q+1\) dá \(r<(6/5)^2(p+1)+6/5<2p\). Logo \(2p<Q_2<4p\); sendo par, \(Q_2\) também é primo a \(p\). Como \(p<Q_i<4p\), qualquer solução positiva satisfaz \(a_i^2<2D<p^2\) e \(b_i^2<5D<p^2\). [Estimativas usadas para o cruzamento canônico](../divisores-nos-centros/DoisDivisoresNaTravessia.md) · [Teorema de Nagura](https://doi.org/10.3792/pja/1195570997).

Reduzindo as duas equações módulo \(p\), obtemos \(a_1^2\equiv a_2^2\equiv A\bmod p\). Dois números ímpares entre \(0\) e um primo ímpar que têm o mesmo quadrado módulo esse primo são iguais. De fato, se representassem raízes opostas e distintas, sua soma seria o primo, mas a soma é par. Portanto \(a_1=a_2=a\). Subtraindo as duas equações, segue
\[
                   p(b_2^2-b_1^2)=r(A-a^2).
\]
Agora \(b_1,b_2\) também são ímpares positivos e menores que \(r\). Pelo mesmo argumento, \(b_1=b_2=b\). Conclui-se \(a^2=A,\ b^2=D\). [Rigidez das duas formas em Lean](TwoWeights.lean).

## A distância entre dois pares de quadrados

Se \(E>0\), escreva \(a=x+2u,\ b=y+2v\), com \(u,v\) inteiros positivos. Então
\[
 2E=u(x+u)=v(y+v),\qquad v(y-x)=(u-v)(x+u+v).
\]
O lado esquerdo da segunda identidade é positivo. Logo \(u-v\ge1\) e \(v(y-x)>x\), o que exige \(2E(y-x)>xy\). Mas, com \(L=\log B>31.4\) e as estimativas anteriores,
\[
 2E(y-x)< 2(1.05B\sqrt L)(1.04B/L)<2.184B^2/\sqrt L,
 \qquad xy>3.92B^2 .
\]
Isso exclui \(E>0\). O mesmo raciocínio vale com as duas coordenadas trocadas. O corolário formal reúne a rigidez, os limites das coordenadas e a desigualdade de espaçamento. As estimativas analíticas para o primo de cruzamento fornecem suas hipóteses numéricas. [Equivalência algébrica em Lean](TwoWeights.lean).

## Um teste que depende de representação integral

É possível verificar cada forma sem fatorar \(N(Q)\). Calcule as raízes de \(A\bmod p\). Na faixa acima, há no máximo uma raiz inteira ímpar positiva menor que \(p\). Para esse único \(a\), basta testar se \((N(Q)-Qa^2)/p\) é um quadrado ímpar positivo. A rigidez prova que, se ambas as formas passam, a massa central coincide com o alvo. Com pesos pequenos, testar somente congruências locais pode dar resultados diferentes da representação integral.

Por exemplo, no corte genuíno \(B=160,\ t=143,\ p=347,\ q=349\), a primeira forma de orientação trocada tem \(N=65\,890\,808=2^3\cdot911\cdot9041\). A equação \(349a^2+347b^2=N\) admite solução primitiva em cada \(\mathbb Z_\ell\). Em 2, pode-se tomar \(a=1\) porque \((N-349)/347\equiv1\bmod8\). Nos primos 347 e 349, as raízes não nulas de \(a^2\) e \(b^2\) incluem 71 e 14, respectivamente, e levantam por Hensel. Os dois fatores ímpares de \(N\) satisfazem \((-347\cdot349/\ell)=1\); a forma tem zero não singular módulo cada um deles. Nos demais primos ímpares, a forma binária não degenerada representa todas as unidades, pela sobrejetividade da norma de um corpo finito (ou pela fatoração da forma no caso decomposto). Uma solução real positiva também existe.

Globalmente, \(a\le434\) e \(a\equiv71,276\bmod347\). Os candidatos não negativos são \(71,276,418\); os respectivos valores de \(b^2\) seriam \(184817,113272,14156\), todos estritamente entre quadrados consecutivos. A outra orientação já falha localmente. Em \(Y=28\) as duas formas têm as soluções previstas. O programa também considera representações adicionais que podem ocorrer abaixo da faixa do teorema. No catálogo de 20 coincidências inferiores a partir de 28, separadamente em cada orientação, só \(28\) satisfaz ambas as equações. Os dados vêm de um intervalo já verificado. [Cálculo dos pesos](two_weights.py) · [Catálogo das somas](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json).

### Restrição aritmética entre as duas orientações do primeiro peso

Num encontro, sejam \(g=\gcd(x,y)\), \(H=(B-t)/g,\ J=(B+t+1)/g\). Esses inteiros são coprimos e de paridades opostas, pois \(g\) é ímpar e \(\gcd(B-t,B+t+1)=g\). Denote por \(N_1,N_2\) os valores do primeiro peso nas duas orientações. Com \(M=p+q,d=q-p\), os dois valores \(N_i/g^2\) são \(M(H^2+J^2)\pm2dHJ\). Consequentemente a parte ímpar do seu máximo divisor comum é a parte ímpar de
\[
                \gcd(M,HJ)\,\gcd(d,H^2+J^2).
\]
De fato, num primo ímpar o máximo divisor comum de uma soma e de uma diferença tem a mesma valoração que o máximo divisor comum de seus dois termos. Além disso \(\gcd(M,d)=2\) e \(\gcd(HJ,H^2+J^2)=1\). Na parte diádica, ponha \(c=\gcd(M(H^2+J^2),2dHJ)\). O máximo divisor comum total é \(c\) se os termos divididos por \(c\) têm paridades diferentes e \(2c\) se ambos são ímpares. O teste com os valores observados falha em sete dos 19 cortes falsos do catálogo. Quando \((-pq/\ell)=-1\) em um primo ímpar \(\ell\nmid pq\), a forma primitiva \(q(x/g)^2+p(y/g)^2\) é unidade em \(\ell\), pois sua redução só admite o zero trivial. Isso vale nas duas orientações. [Cálculo independente dos divisores e das representações primitivas](mixed_forms.py).

## Um único prefixo distante para um teste local completo nas duas orientações

Se forem permitidos prefixos posteriores distantes, escolha \(s>p\) tal que \(Q=P(s)-P(p)\) seja múltiplo de \(p\,m^2\), com \(m=\operatorname{lcm}(A,D)\). Tal \(s\) existe para cada corte. Pelo teorema de Shiu, para qualquer módulo fixo \(k=p m^2\) há blocos de \(k\) primos consecutivos, além de \(p\), todos iguais a 1 módulo \(k\). Os \(k\) prefixos nesse bloco percorrem todas as classes e um deles dá o peso desejado. [Shiu, *Strings of Congruent Primes*](https://doi.org/10.1112/S0024610799007863).

Para esse único peso, considere \(Qa^2+pb^2=QA+pD\) e a equação de orientação trocada, com lado direito \(QD+pA\). A solubilidade local das duas em todo \(\mathbb Z_\ell\) implica que \(D\) e \(A\) são quadrados inteiros. De fato, após dividir por \(p\), obtém-se \(b^2\equiv D\bmod m^2\) na primeira e \(b^2\equiv A\bmod m^2\) na segunda, em cada anel local. Se algum \(n\in\{A,D\}\) tivesse \(v_\ell(n)=v\) ímpar, teríamos \(v_\ell(m^2)\ge 2v>v\), o que forçaria \(2v_\ell(b)=v\). Reciprocamente dois quadrados fornecem soluções em inteiros nas duas orientações. O resultado sobre espaçamento identifica esse caso com \(E=0\). O mesmo teste funciona com \(m^2\) substituído por \(m\operatorname{rad}(m)\). O peso é escolhido a partir das massas, e a construção não fornece um limite prático para o primeiro \(s\). Uma variante usando uma orientação fixa e pesos variáveis está demonstrada separadamente. [Pesos de uma orientação](PesosEPrimosLocais.md).

Em um corte falso fixo, os pesos que passam sequer uma das orientações em inteiros têm densidade zero entre os primos futuros. Em uma janela curta com comprimento proporcional a \(\log p\), duas posições consecutivas que passem já forçariam um encontro exato nas condições demonstradas. [Densidade nos pesos distantes](DensidadeDosPesos.md) · [Cota uniforme na janela curta](JanelaDePesos.md).

O critério de duas equações próximas usa solubilidade integral. O critério com peso distante usa solubilidade local em duas orientações. Para concluir a conjectura, resta mostrar que as somas reais dos primos fazem um dos testes falhar em **todo** cruzamento adicional. O certificado do corte \(B=160\) ilustra por que uma prova baseada em poucos testes locais precisa de informação adicional.
