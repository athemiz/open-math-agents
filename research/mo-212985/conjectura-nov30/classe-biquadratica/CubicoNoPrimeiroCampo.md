# Uma interseção real que passa pelos dois testes locais e falha no primeiro campo

No catálogo das 13 interseções genuínas \(P(p)=C(B)\), a entrada
\[
 B=83.961.758,\qquad p=357.198.967,\qquad Y=3.325.997.869.054.417
\]
passa pelos testes de norma integral local nas duas coordenadas do prefixo anterior. **A primeira coordenada falha globalmente.** Um campo cúbico explícito dá a obstrução sem calcular o grupo de classes. As outras 11 interseções falsas já falham localmente nessa primeira coordenada. A entrada restante é o encontro genuíno em 28. [Catálogo auditado](../../auditoria_normas_a154587.json) · [Verificador inteiro](check_cubic_overlap.py)

## Os dois discriminantes e suas normas locais

Ponha \(U=P(B)=198.790.576.151.744\), \(W=P(p-1)=Y-p\) e
\[
\begin{aligned}
 A_1&=8W+1=26.607.980.094.843.601=56.533\cdot470.662.800.397,\\
 A_2&=8(W+U)+1=28.198.304.704.057.553=13\cdot2.169.100.361.850.581.
\end{aligned}
\]
Os quatro fatores são primos distintos. Em particular, os dois radicandos são livres de quadrados e ambos valem 1 módulo 8. A identidade \(Y+U=T(B)\) dá diretamente
\[
 \xi_2=\frac{2B+1+\sqrt{A_2}}2\in\mathcal O_{\mathbb Q(\sqrt{A_2})},
 \qquad N(\xi_2)=2p.
\]
O elemento é raiz do polinômio mônico \(z^2-(2B+1)z+2p\) e suas duas imagens são positivas.

Na primeira coordenada, \((A_1/p)=+1\) e \((2p/\ell)=+1\) para os dois primos \(\ell\mid A_1\). Em 2 e \(p\), a álgebra local se decompõe e o par \((1,2p)\) tem norma \(2p\). Nos ramificados ímpares, basta levantar uma raiz de \(2p\) no corpo de base. Em qualquer outro primo ímpar a norma-alvo é unidade e a congruência \(a^2-A_1b^2=2p\) tem solução, pois as duas listas de resíduos que entram na equação têm \((\ell+1)/2\) valores cada. A derivada de pelo menos uma coordenada é unidade e dá o levantamento. No lugar real tome as imagens \(1,2p\). As soluções são primitivas em cada primo ímpar, pois a norma tem valuação no máximo 1. Em 2, com \(s=\sqrt{A_1}\in\mathbb Z_2^\times\), o par \((1,2p)\) dá as coordenadas ímpares \(x=1+2p\) e \(y=(1-2p)/s\) em \((x+y\sqrt{A_1})/2\).

O terceiro campo quadrático \(\mathbb Q(\sqrt{A_1A_2})\) também admite norma integral primitiva \(2p\) localmente em todos os lugares. O produto divide-se nos mesmos dois primos 2 e \(p\), e os seus ramificados ímpares são exatamente a união das duas listas acima. Nos fatores de \(A_2\) o símbolo \((2p/\ell)\) é \(+1\), tanto pela existência de \(\xi_2\) como pelo cálculo direto. Essas afirmações tratam a solubilidade local das equações de norma com coordenadas livres, que é o teste em estudo. A triangularidade do próprio \(Y\) é uma condição adicional, e aqui \(8Y+1\) não é quadrado. [Primitividade e levantamento em 2](NormaElementar.md)

A solução racional no primeiro campo pode ser verificada diretamente. Com
\[
 (X,V,Z)=(3.045.254.562.641,13.435,79.108.878),
 \qquad X^2-A_1V^2=2pZ^2,
\]
o elemento \((X+V\sqrt{A_1})/Z\) tem norma \(2p\). O critério quadrático do denominador não se aplica aos dois ramificados possíveis. Em ambos, 2, \(p\) e o outro fator de \(A_1\) são não resíduos. A obstrução global que funciona neste caso tem ordem 3. [Critério do denominador](NormaElementar.md)

## Um campo cúbico com discriminante \(A_1\)

Considere
\[
 f(X)=X^3-X^2-27.843.060X-43.568.239.712.
\]
O programa calcula \(X^p\bmod f\) sobre \(\mathbb F_p\). Em ordem de graus 0, 1, 2, os coeficientes são \((6.136.370,259.035.715,79.118.028)\). O máximo divisor comum de \(f\) e \(X^p-X\) é 1, portanto \(f\) é irredutível módulo \(p\) e sobre \(\mathbb Q\).

Se \(z\) é raiz de \(f\), em \(F=\mathbb Q(z)\) ponha
\[
 w=\frac{z^2-2665z-18.561.152}{1148}.
\]
Os produtos na base \((1,z,w)\) têm as coordenadas
\[
\begin{array}{c|rrr}
 z^2 &18.561.152 &2665 &1148\\
 zw  &-5.120.792 &1901 &-2664\\
 w^2 &54.506.490 &-8872 &-1901 .
\end{array}
\]
Logo o reticulado gerado por esta base é um anel de inteiros algébricos de posto 3. De fato, a multiplicação por qualquer de seus elementos tem matriz inteira, e seu polinômio característico é mônico. O discriminante de \((1,z,z^2)\) é \(1148^2 A_1\) e a troca de base tem determinante \(1/1148\). Assim o discriminante do anel é \(A_1\). Por ser livre de quadrados, a base é do anel maximal.

Em 2 temos \(z^2=z\), \(zw=z\), \(w^2=w\) na álgebra residual. Os três idempotentes \(z,w-z,1-w\) são ortogonais, somam 1 e formam uma base. Portanto 2 se decompõe completamente em \(F\). Em \(p\), que não divide o índice 1148, a irredutibilidade de \(f\) prova que \(p\) é inerte em \(F\).

## O testemunho de Frobenius de ordem 3

O fecho de Galois \(L\) de \(F\) tem grupo \(S_3\), pois \(f\) é cúbico irredutível e seu discriminante não é quadrado. O subcampo fixo pelas permutações pares é \(K_1=\mathbb Q(\sqrt{A_1})\), portanto \(L/K_1\) é cíclica de grau 3.

Fora de \(A_1\), a extensão cúbica é não ramificada, e a composição de suas conjugadas continua não ramificada localmente. Em cada primo divisor de \(A_1\), o índice 1148 é coprimo ao primo e o máximo divisor comum de \(f,f'\) módulo o primo tem grau 1. A fatoração residual tem uma raiz dupla e outra simples. A ramificação no campo cúbico tem índices 2 e 1 pelo critério de Dedekind. Como os primos excedem 3, a inércia no fecho de Galois é cíclica de ordem 2 e age como transposição. Sua interseção com \(A_3\) é trivial. Assim \(L/K_1\) é não ramificada em todo primo finito. O discriminante positivo de \(f\) dá três raízes reais, logo \(L\) é totalmente real e os lugares infinitos também se decompõem.

O Frobenius de 2 em \(L\) é trivial porque os três fatores residuais do campo cúbico têm grau um. O de \(p\) é um 3-ciclo. Consequentemente 2 e \(p\) se decompõem no subcampo quadrático \(K_1\), cada primo sobre 2 tem imagem trivial em \(\mathrm{Gal}(L/K_1)\), e cada primo sobre \(p\) tem imagem não trivial. Um inteiro algébrico de norma \(2p\) em \(K_1\) teria ideal igual ao produto de um primo de cada par. Esse ideal tem imagem não trivial no símbolo de Artin de \(L/K_1\), enquanto os ideais principais têm imagem trivial nessa extensão abeliana não ramificada e totalmente real. Isso exclui todas as orientações dos dois primos. [Isomorfismo de Artin para o corpo de classes não ramificado](https://arxiv.org/pdf/1806.06250#page=7)

O polinômio foi localizado com PARI pelo campo refletido \(\mathbb Q(\sqrt{-3A_1})\). A verificação usa somente seus coeficientes, a base explícita, as potências modulares e as fatorações inteiras dadas. Ela não depende de uma estimativa de grupo de classes nem de GRH. Com `--primesum`, também recompõe \(P(B)\) e \(P(p-1)\) por Deléglise–Rivat e Lagarias–Miller–Odlyzko. [Verificador](check_cubic_overlap.py)

~~~sh
python -B check_cubic_overlap.py
~~~
