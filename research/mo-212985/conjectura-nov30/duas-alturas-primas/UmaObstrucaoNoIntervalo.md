# Uma obstrução por um só primo entre dois cortes reais

Seja \(X\equiv1\pmod8\) inteiro positivo, \(X<4B^2\), com \(B\) inteiro positivo. Se \(X\) não é quadrado, existem um primo \(q\equiv3\pmod4\) e um inteiro \(B<R\le4B\) tais que
\[
                      v_q(R^2+X)\quad\text{é ímpar}.
\]
Logo \(R^2+X\) não é soma de dois quadrados inteiros. A recíproca é imediata, pois \(X=x^2\) fornece a representação \(R^2+x^2\) para cada \(R\). Isso dá um teste equivalente para uma diagonal \(P(p)=C(B)\) de altura em aberto, usando \(X=8P(p)+1\). Como \(p>5B\), o intervalo \((B,4B]\) fica estritamente entre os cortes \(B\) e \(p-B\). O inteiro \(R\) pode ser composto. [Cotas dos cortes](../divisores-nos-centros/DoisDivisoresNaTravessia.md).

## Um primo pequeno no corpo determinado por \(X\)

Escreva \(X=s^2d\), com \(d>1\) livre de quadrados. Temos \(s\) ímpar, \(d\equiv1\pmod8\), \(d\ge17\). Considere o menor primo \(q\equiv3\pmod4\) para o qual \(q\mid d\) ou \(-d\) é quadrado não nulo módulo \(q\). Esse conjunto é não vazio. De fato, numa classe ímpar \(b\equiv3\pmod4\) pode-se impor \((b/d)=-1\), escolhendo um não resíduo em um fator primo de \(d\) e resíduos quadráticos não nulos nos demais. Dirichlet dá um primo \(q\) nessa classe módulo \(4d\). A reciprocidade quadrática para \(d\equiv1\pmod4\) fornece \((-d/q)=+1\). [Teorema de Dirichlet](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf).

Esse primo mínimo satisfaz **\(q\le2\sqrt{d/3}\)**. Suponha o contrário. Se \(q\mid d\), o inteiro positivo \(d/q\) é \(3\bmod4\) e menor que \(q\). Um de seus fatores primos é \(3\bmod4\) e divide \(d\), contradizendo a escolha. Senão, escolha \(0<r\le q/2\) com \(r^2\equiv-d\bmod q\). Então \(0<c=(r^2+d)/q<q\). A parte ímpar de \(r^2+d\) é \(1\bmod4\), quer \(r\) seja par, quer seja ímpar. A parte ímpar de \(c\) é assim \(3\bmod4\). Ela tem um fator primo \(q'<q\) da classe \(3\bmod4\). Se \(q'\mid d\), ele já é elegível; senão, \(r\bmod q'\) é uma raiz não nula de \(-d\). Em ambos os casos contradiz a minimalidade.

## Colocar uma valoração ímpar no intervalo

Ponha \(a=q^{v_q(s)}\), \(s_0=s/a\) e \(M=aq\). A cota anterior dá \(M\le2\sqrt{X/3}<4B/\sqrt3\). Procure \(R=aj\), pois
\[
                     v_q(R^2+X)=2v_q(s)+v_q(j^2+s_0^2d).
\]
Se \(q\mid d\), qualquer \(j\equiv0\bmod q\) dá valoração 1 no segundo termo. O primeiro múltiplo de \(M\) depois de \(B\) serve.

Se \(q\nmid d\), há duas raízes não nulas opostas de \(-s_0^2d\bmod q\). Em qualquer intervalo semiaberto de comprimento \(2M\) há dois inteiros \(R=aj\) numa mesma classe prescrita de \(j\bmod q\), com os \(j\) diferindo de \(q\). As duas escolhas não podem ambas dar \(q^2\mid j^2+s_0^2d\), pois a diferença dos quadrados é \(q(2j+q)\) e \(q\nmid2j\). Isso já basta quando \(2M\le3B\).

Resta \(M>3B/2\). Aqui \(q\ge7\), pois \(q=3\) daria \(M\le3s<6B/\sqrt{17}<3B/2\). Em \((B/a,B/a+q]\) tome os dois inteiros \(j_1,j_2\) das classes opostas. Sua diferença é não nula módulo \(q\). Se ambos levantassem a raízes módulo \(q^2\), teríamos \(q^2\mid j_1+j_2\). Entretanto,
\[
                  0<j_1+j_2\le 2(B/a+q)<10q/3<q^2 .
\]
Ao menos um deles dá valoração 1, e \(B<aj_i\le B+M<4B\).

## Repetição de testemunhas numa única diagonal

Para o mesmo \(q\), cada intervalo semiaberto de comprimento \(2M\) fornece uma testemunha pelo argumento das duas escolhas consecutivas, sem a restrição adicional sobre \(B\). Consequentemente há pelo menos \(\lfloor(p-2B-1)/(2M)\rfloor\) inteiros \(R\in(B,p-B)\) que esse mesmo primo exclui nas diagonais com \(p>5B\). Nas alturas grandes \(p\asymp B\sqrt{\log B}\), a quantidade cresce ao menos como uma constante vezes \(\sqrt{\log B}\).

Nos treze valores de \(P(p)=C(B)\) registrados na lista auditada, onze controles têm simultaneamente \(p>B\) e \(X\) não quadrado. Em todos eles uma testemunha pode ser escolhida entre os **primos realmente somados** \(B<R\le\min(2B,p)\). O verificador encontra \(q=7\) em oito desses controles; nos outros três ele encontra \(31,43,59\). No exemplo \(B=423\), toma-se \(R=439\), e \(v_7(439^2+593113)=1\). Aqui a construção detecta precisamente que \(593113\equiv3\bmod7\) é um não resíduo. Nos casos restantes da lista, \(B=4,p=3,Y=5\) tem o intervalo invertido e \(B=9,p=11,Y=28\) dá \(X=225\).

Há também um certificado único para a lista inteira: o primo \(103307\). Para cada um dos doze valores \(Y\ne28\) da lista, o símbolo de Legendre \(( (8Y+1)/103307 )\) vale \(-1\). Para 28, a raiz é 15. O Lean verifica diretamente que nessa lista \(2Y=t(t+1)\) é solúvel em inteiros exatamente em 28. O arquivo dos treze valores inclui as alturas e a origem da lista. [Certificado em Lean](TrezeValores.lean) · [Dados das treze coincidências](../../auditoria_normas_a154587.json).

Os doze valores \(X\) não quadrados são, além disso, independentes como classes em \(\mathbb Q^\times/(\mathbb Q^\times)^2\). De fato, as linhas de símbolos de Legendre obtidas nos primos \(11,19,23,31,37,43,59,61,67,73,79,83\), codificando \(+1\) por zero e \(-1\) por um, formam uma matriz de posto doze sobre \(\mathbb F_2\). Nenhum produto não vazio dos doze \(X\) pode ser quadrado. Isso também quantifica quanto o certificado depende dos exemplos escolhidos. Os doze caracteres quadráticos em classes reduzidas módulo \(4\prod X\) dão uma aplicação sobrejetiva em \(\{\pm1\}^{12}\), pois os próprios primos das linhas exibem geradores da imagem. Todas as fibras têm o mesmo tamanho. Pelo teorema dos números primos em progressões fixas, **cada padrão de sinais**, inclusive o padrão com doze \(-1\), ocorre com densidade \(1/4096\) nos primos. O cálculo de posto é reproduzido pelo verificador.

O resultado de intervalo localiza as obstruções sempre que \(X\) já é não quadrado. Para provar a conjectura seria preciso obter uma dessas valorações diretamente das duas somas originais em **toda** nova diagonal, sem usar a hipótese de que \(X\) não é quadrado. Para deslocamentos obrigatoriamente primos, há também resultados uniformes quando a parte livre de quadrados é pequena e uma cota para o número de exceções em altura grande. [Testemunhas primas em altura grande](TestemunhasPrimasEmAlturaGrande.md) · [Limite sob GRH](PrimariedadeDaTestemunha.md) · [Verificador das cotas e das testemunhas](check_interval_witness.py).
