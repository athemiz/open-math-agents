# Uma obstrução global com qualquer número de fatores primos

Considere a classe quadrado-livre \(d\) de uma possível coincidência, construída a partir de \(A=2a^2-b^2,\ C=2b^2-a^2,\ H=9b^2-8a^2\) para os centros primitivos \(1<b/a<\sqrt2\). Escreva \(d=q_1\cdots q_s\) com primos distintos. Suponha que cada primo satisfaça
\[
 q_i\equiv1\bmod8,\qquad (3/q_i)=(5/q_i)=1 .
\]
A cada \(q_i\) associe \(\eta_i=0\) se \((7/q_i)=1\) e \(\eta_i=1\) no caso contrário. Escolha \(\xi_i^2=3,\ \zeta_i^2=10\bmod q_i\) e ponha \(\chi_i=((1+\xi_i)(3+\zeta_i)/q_i)\), usando o símbolo de Legendre. O sinal independe das escolhas de raízes. Ligue \(i\) a \(j\) quando \((q_i/q_j)=-1\). A reciprocidade torna o grafo não orientado. Seja \(L\) seu laplaciano sobre \(\mathbb F_2\) e \(D=\operatorname{diag}(\eta_i)\).

**Se a forma \(u^\mathsf{T}Dv\) restrita a \(\ker L\) é não degenerada e \(\prod_i\chi_i=-1\), então a classe \(d\) é impossível em toda altura.** Se \(L\) tem posto \(s-1\) e exatamente um \(\eta_i\) é 1, a curva \(E_1(d):y^2=x(x+7d)(x+27d)\) tem ainda posto zero quando \(\prod_i\chi_i=-1\). Há famílias infinitas que satisfazem essas hipóteses para cada \(s\ge1\). O primeiro critério também pode excluir classes em curvas com pontos de ordem infinita. [Quociente elíptico da coincidência](../cinco-termos-reais/AlturasPorClasse.md) · [Descida original e calibração](PrimosDePostoZero.md)

## Alocação dos fatores

Os máximos divisores comuns das três formas permitem que só 7 apareça em duas partes livres de quadrados. A presença adicional desse 7 faria uma parte valer 7 módulo 8, já que todos os \(q_i\) são 1 módulo 8. Portanto cada \(q_i\) aparece em uma única parte. Sejam \(c,h\) os vetores indicadores dos primos que vão para \(C,H\); seus suportes são disjuntos. Escreva \(a_*=1+c+h\) para os que vão para \(A\). Para classes livres de quadrados que não contêm \(q_i\), o símbolo de Legendre é a paridade do número de arestas do vértice \(i\) até os primos dessa classe. Os testes locais das três formas dão a tabela seguinte, com 0 para resíduo e 1 para não resíduo.

| Parte que recebe \(q_i\) | Paridade para \(A\) | Paridade para \(C\) | Paridade para \(H\) |
|---|---|---|---|
| \(A\) | livre | 0 | 0 |
| \(C\) | 0 | livre | \(\eta_i\) |
| \(H\) | 0 | \(\eta_i\) | livre |

De fato, em \(A=0\bmod q_i\) as outras formas se reduzem a \(3a^2,10a^2\); em \(C=0\) elas se reduzem a \(3b^2,-7b^2\). Em \(H=0\), use \(9b^2=8a^2\) para obter \(5b^2/4,7b^2/8\). Para um indicador \(v\), a componente \((Lv)_i\) conta os vizinhos no lado oposto àquele a que \(i\) pertence na bipartição de \(v\). A tabela dá
\[
               Lc=Lh=D(c+h),\qquad w=c+h\in\ker L.
\]
Logo \(Dw\in\operatorname{im}L=(\ker L)^\perp\), de modo que \(w\) pertence ao radical da forma restrita. Se o radical é zero, \(w=0\), e a disjunção de suportes dá \(c=h=0\). Mesmo quando o radical não é zero, todo vértice no qual o radical inteiro se anula é forçado a \(A\). A tabela completa só permite \(w\) para os quais \(Dw\) pertence ao espaço gerado pelas colunas \(Le_i\) com \(i\) no suporte de \(w\).

Essa condição de suporte é também suficiente para realizar a tabela local: escolha \(c\) suportado em \(w\) com \(Lc=Dw\), e tome \(h=w+c\). Seus suportes são disjuntos e \(Lh=Dw\). Consequentemente o teorema de exclusão permanece válido sempre que **nenhum** \(w\ne0\) em \(\ker L\) passa nessa condição. Por exemplo, no grafo bipartido completo \(K_{2,2}\) de partes \(U,V\), tome \(\eta=(1,1)\) em \(U\) e \((1,0)\) em \(V\). O radical é gerado por \(w=\mathbf1_U\), mas toda coluna \(Le_i\) com \(i\in U\) está suportada em \(V\), enquanto \(Dw=\mathbf1_U\). Assim a alocação em \(A\) continua forçada.

Se o número de árvores geradoras do grafo é ímpar, o teorema da matriz-árvore dá \(\ker L=\langle\mathbf1\rangle\), e então basta que \(\sum_i\eta_i\) seja ímpar. Para uma floresta, a condição é que cada componente tenha soma ímpar de \(\eta_i\). Isso inclui grafos vazios compostos só de vértices com \(\eta_i=1\).

Para aplicar apenas o teste de alocação a outros primos \(q_i\equiv1\bmod8\), escreva \(\gamma_i=[(3/q_i)=-1]\) e \(\beta_i=[(5/q_i)=-1]\), onde os colchetes são indicadores. Com \(D_\gamma,D_\beta\) as matrizes diagonais, a mesma redução nas três formas dá as duas equações afins
\[
 (L+D)c+(D_\gamma+D)h=\gamma,\qquad
 (D_\beta+D)c+(L+D)h=\beta.
\]
Ausência de solução de suportes disjuntos já exclui \(d\), sem calcular o emparelhamento. Para a fórmula de Smith acima exigimos \(\gamma=\beta=0\).

## O emparelhamento no produto

Quando todos os primos vão para \(A\), o ponto pretendido em \(E_1(d)\) tem classe de 2-descida \(\Lambda=(-d,-2d,2)\). A classe \(\Theta=(d,d,1)\) também está em Selmer. Nos lugares sobre \(2,3,5,\infty\) e nos lugares bons, usam-se os argumentos da prova para primos. Em cada \(q_i\), a cobertura de \(\Lambda\) tem \(h=1,t=0,s^2=10,r^2=27\), e a de \(\Theta\) tem \(h=1,z_2=0,z_0^2=-27,z_1^2=-20\). Em 7, se \(d\) for quadrado localmente, use \(h=1,t=1/\sqrt d,s=3,r=5\) para \(\Lambda\) e \(h=0,z_0=z_1=1,z_2=\sqrt d\) para \(\Theta\). Se for não quadrado, valem os pontos do caso 241, que usam apenas a classe local de \(d\). Isto vale também para uma distribuição hipotética em que as formas não sejam quadradas, pois a solubilidade local das coberturas aqui descritas só depende de \(d\).

Para o teorema de Smith use as classes constantes \(F=(3,10,30)\) e \(F'=(-1,-2,2)\). A primeira difere de \(\Lambda\) por 2-torção, e a segunda é \(\Lambda\Theta\). Assim \(\langle F,F'\rangle=\langle\Lambda,\Theta\rangle\). Tome \(d_0=1\) se \(d\) é quadrado em 7 e \(d_0=241\) caso contrário. Então \(d/d_0\) é quadrado em \(\infty,2,3,5,7\), e as duas classes estão no 2-Selmer de ambos os twists. Em \(d_0=1\), \(\Theta\) é trivial e o emparelhamento vale \(+1\); em 241 vale \(-1=\chi(241)\) pela calibração explícita. No corpo governante \(K(\sqrt{(1+\sqrt3)(3+\sqrt{10})})/K\), com \(K=\mathbb Q(\sqrt3,\sqrt{10},i,\sqrt{-2})\), cada \(q_i\) cinde em \(K\), e seu símbolo de Artin na extensão quadrática é \(\chi_i\). O produto de um ideal acima de cada \(q_i\), e de um acima de 241 no segundo caso, é coprimo ao condutor e tem norma \(dd_0\), que difere de \(d/d_0\) pelo quadrado \(d_0^2\). Este argumento inclui \(241\mid d\). O teorema de variação do emparelhamento dá
\[
                     \langle\Lambda,\Theta\rangle=\prod_i\chi_i .
\]
Se o produto é \(-1\), a classe \(\Lambda\) não vem de um ponto racional. Isso exclui toda a classe \(d\) quando a alocação em \(A\) é forçada. [Teorema 3.2 de Smith](https://arxiv.org/pdf/1607.07860#page=14) · [Campo, tangentes e sinais em 241](PrimosDePostoZero.md)

## Quando o próprio posto é zero

Suponha agora \(\ker L=\langle\mathbf 1\rangle\) e que \(\eta\) tem apenas uma entrada 1. Na 2-isogenia do ponto \((0,0)\), as possíveis classes do primeiro lado são \(k_0=(-1)^e3^f7^g\prod q_i^{v_i}\), onde os expoentes são binários. Em qualquer lugar \(q_i\) com \(\eta_i=0\), as constantes \(-1,3,7\) são quadrados. Se \(q_i\nmid k_0\), a equação local da quártica exige que \(k_0\) ou \(189/k_0\) seja resíduo, portanto ambos. Se \(q_i\mid k_0\), divida pelo fator de uniformização: as duas raízes relevantes após normalizar por \(d/q_i\) são \(-7,-27\), ambas quadradas. Logo \((k_0/q_i)/(d/q_i)\) deve ser resíduo, onde as barras nesta expressão denotam divisões inteiras. Estes dois casos são exatamente \((Lv)_i=0\). Retirar a única linha com \(\eta_i=1\) conserva o posto \(s-1\), porque a única relação entre as linhas é sua soma. Restam no máximo \(2^3\cdot2=16\) classes nesse lado.

Na isógena \(y^2=x(x^2-68dx+400d^2)\), as classes são positivas e o suporte em 2 ou 5 é impossível pelos mesmos testes da descida para primos: todos os \(q_i\) são quadrados locais em 2 e 5. Resta \(k_0=\prod q_i^{v_i}\). Para o único \(q_i\) com \(\eta_i=1\), o discriminante \(16\cdot189\) é não resíduo, logo \(v_i=0\). Sempre que \(q_i\nmid k_0\), a condição local é que \(k_0\) seja resíduo, porque 400 é quadrado. Nos primos com \(q_i\mid k_0\), temos \(\eta_i=0\) e as duas raízes normalizadas \(34\pm6\sqrt{21}=(3\sqrt3\pm\sqrt7)^2\) são resíduos não nulos. Novamente a classe de \((k_0/q_i)/(d/q_i)\) deve ser quadrada. Segue \(Lv=0\) em todas as linhas; a condição \(v_i=0\) no primo distinguido obriga \(v=0\). O Selmer desse lado tem ordem 1.

A sequência exata das isogenias dá dimensão pura do Selmer por 2 no máximo 2. As classes constantes \(F,F'\) têm emparelhamento \(-1\) quando \(\prod_i\chi_i=-1\). Geram então um plano não degenerado, enquanto a imagem dos pontos racionais está no radical. Isso prova posto zero, sem supor finitude do grupo de Tate–Shafarevich.

Mais geralmente, seja \(t\) o número de entradas 1 de \(\eta\) e suponha que apenas a alocação em \(A\) passe no critério exato de suporte. Se \(w\in\ker L\) tem \(Dw=0\), sua condição de suporte vale com a combinação nula, de modo que \(w=0\). Consequentemente a projeção de \(\ker L\) nas \(t\) coordenadas distinguidas é injetiva. No primeiro lado, a mesma condição sobre \(v\) exige que \(Lv\) pertença ao subespaço das \(t\) coordenadas e a \((\ker L)^\perp\). Essa interseção tem dimensão \(t-\dim\ker L\), pela injetividade da projeção. Sua preimagem por \(L\) tem dimensão \(t\). Contando os três fatores constantes, há no máximo \(2^{t+3}\) classes no primeiro lado. No segundo, \(Lv=0\) e \(v\) se anula nas \(t\) coordenadas, portanto \(v=0\). A dimensão pura é no máximo \(t+1\). Se \(\prod_i\chi_i=-1\), o plano de emparelhamento não degenerado retira duas dimensões e dá **posto no máximo \(t-1\)**. Assim o exemplo de posto positivo abaixo, que tem \(t=2\), tem posto exatamente 1.

## Existência dos parâmetros

Um caminho com \(s\) vértices é uma árvore. Pode-se realizá-lo com exatamente um \(\eta_i=1\) e com qualquer escolha de sinais \(\chi_i\). Ao escolher o primo seguinte, a extensão acima de \(K\), junto com \(\sqrt7\), permite fixar os sinais \(\chi_i,\eta_i\) mantendo o primo cindido em \(K\). Os ideais primos ramificados nesse corpo dividem \(2\cdot3\cdot5\cdot7\). A multiquadrática gerada pelas raízes quadradas dos primos anteriormente escolhidos é linearmente disjunta dele, pois cada subextensão quadrática não trivial da multiquadrática ramifica em pelo menos um desses primos. Como a multiquadrática é abeliana de expoente dois, uma interseção não trivial conteria uma subextensão quadrática. Pelo teorema de Chebotarev, as relações de resíduo com os vértices anteriores podem ser prescritas simultaneamente; existem infinitas escolhas a cada etapa. Tomando um número ímpar de sinais \(\chi_i=-1\) obtêm-se as famílias enunciadas. A construção usa condições sobre divisores de \(d\); as somas ainda podem produzir classes com outras fatorações. [Verificação em componentes pequenos e exemplos aritméticos](conferir_produtos.py)

Entre as classes compostas, \(241\cdot1129=272089\) tem grafo de uma aresta e posto zero. O produto \(241\cdot1009\cdot1801=437947369\) tem grafo que é um caminho e também tem posto zero. Uma situação diferente ocorre em \(d=241\cdot3169=763729\), cujo grafo tem dois vértices isolados com \(\eta=1\) em ambos. A forma é não degenerada e a classe marcada é impossível, embora a curva \(E_1(d)\) tenha, por exemplo, o ponto de ordem infinita
\[
 \left(\frac{27355674282961}{167961600},\frac{9400021889801322415591}{2176782336000}\right).
\]
A substituição dá a equação exata e a segunda coordenada é não nula. A torção racional de \(E_1(d)\) é apenas a 2-torção nesses casos. [Prova da determinação da torção](../cinco-termos-reais/AlturasPorClasse.md)

No semiprimo \(1938649=769\cdot2521\), as curvas dos primos individuais têm postos 2 e 1, respectivamente, segundo os limites coincidentes do PARI. Para o produto, a aresta é um não resíduo, há um único \(\eta_i=1\) e o emparelhamento é negativo. A curva tem posto zero. O produto \(299508158281=241\cdot601\cdot769\cdot2689\) realiza o exemplo \(K_{2,2}\) com partes \(\{241,601\}\), \(\{769,2689\}\) e \(\prod\chi_i=-1\). Seu radical é não trivial e o teste exato de suporte exclui a classe em toda altura.
