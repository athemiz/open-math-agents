# Quantos restos normalizados podem vir de cortes primos reais

Fixe \(k=41\). Para \(Y=P(p)=C(B)\) escreva \(U=P(B)\), \(X=8Y+1\), \(G=\gcd(X,U)\), \(m=(X-82U)/G\). Quando o encontro também é triangular, \(m>0\) em toda altura ainda aberta. Para \(M\) grande, **o número de valores distintos de \(m\) entre \(M\) e \(2M\) que podem ocorrer é \(O(M/\log M)\)**. Entre esses valores, **o número de primos é \(O(M/(\log M)^2)\)**. Em particular, a proporção entre os primos que são possíveis restos de encontros reais tende a zero. A contagem considera valores de \(m\). Ela permite que um valor venha de mais de um corte e não dá um limite absoluto para \(B\). O argumento abaixo vale igualmente para todo \(k\ge1\) fixo em altura suficientemente grande, com constantes dependentes de \(k\).

## Forma do par primitivo na altura real

Defina \(g=\gcd(B-t,B+t+1)\), \(u=(B-t)/g\), \(v=(B+t+1)/g\) e \(L=\log B\). Então \(m=u^2+v^2-43uv\). Pelo balanço \((B-t)(B+t+1)=2U\) e pela soma dos primos \(U\sim B^2/(2L)\), temos
\[
                 u/v\sim 1/(4L),\qquad m\sim v^2 .
\]
Além disso \(m\le(2B+1)^2\), portanto, quando \(M\le m\le2M\), os pares primitivos pertencem a um retângulo com
\[
                    1\le u\ll\sqrt M/\log M,\qquad 1\le v\ll\sqrt M .
\]
Contar os pontos inteiros prova a primeira cota, independentemente de \(g\). Visto do corte, temos ainda \(m/u^2\sim16L^2\) e \(u\ge1\): o resto normalizado de qualquer encontro suficientemente alto cresce pelo menos como \((16-o(1))L^2\). [Balanço e estimativas para as somas reais](../diagonal-das-somas/PassosEmPostosDistintos.md).

Para a [prova por convergentes](UmConvergentePorRaiz.md), isso também restringe a posição real dos geradores de norma \(m\). Selecione o associado totalmente positivo com \(\gamma/\sqrt m=\exp(s)\) e \(-\tfrac12\log\alpha\le s<\tfrac12\log\alpha\), \(\alpha=(43+\sqrt{1845})/2\). Ponha \(\rho=(2B+1)/(g\sqrt m)=(1-90U/(2B+1)^2)^{-1/2}=1+O(1/L)\). Em altura suficientemente grande, uma órbita compatível exige
\[
          \rho=\cosh |s|+\frac{\alpha+1}{\alpha-1}\sinh |s|,\qquad
                          |s|\le\log\rho=O(1/L).
\]
De fato, no associado com expoente \(j\), a diferença assinada de coordenadas dividida por \(\sqrt m\) é \((\alpha/z-z)/(\alpha-1)\), com \(z=\alpha^j\exp(s)\). É estritamente decrescente em \(z\), e vale \(1,-1\) em \(z=1,\alpha\). Para \(\rho>1\) tendendo a 1, as duas soluções ficam imediatamente à esquerda de 1 e à direita de \(\alpha\). Reduzindo módulo as potências de \(\alpha\) elas dão a fórmula. A estimativa da lacuna real é necessária mesmo quando a norma inteira existe.

## Contagem dos valores primos

Escreva \(F(u,v)=u^2-43uv+v^2\) e conte todos os pares do retângulo, de lados inteiros \(A\ll\sqrt M/\log M,\ V\ll\sqrt M\). Para cada primo ímpar \(q\nmid1845\) decomposto em \(\mathbb Q(\sqrt{205})\), as soluções \(F=0\bmod q\) são duas retas distintas, com \(2q-1\) pontos no total. Nos produtos quadrado-livres \(d\) desses primos, ponha \(g(d)=\prod_{q\mid d}(2q-1)/q^2\), usando \(g(1)=1\) somente nesta contagem. O teorema chinês dos restos e a contagem de cada classe no retângulo dão
\[
        \#\{(u,v):d\mid F(u,v)\}=A V g(d)+R_d,\qquad
           |R_d|\ll 2^{\omega(d)}(\sqrt M+d).
\]
Se \(F\) é primo em \([M,2M]\), não se anula em nenhum dos primos selecionados até \(z=M^{1/20}\).

Para verificar a cota de crivo, ponha \(h(q)=g(q)/(1-g(q))\), estenda multiplicativamente aos produtos permitidos e faça \(H(z)=\sum_{d\le z}h(d)\) sobre esses produtos, incluindo 1. Vale \(H(z)\gg\log z\). Com efeito, para \(w=z^\eta\) e \(\eta>0\) pequeno e fixo, o produto \(\prod_{q\le w}(1+h(q))\asymp\log w\) pelos produtos de Mertens nas classes decompostas. Na distribuição dos divisores obtida normalizando esse produto, cada primo entra com probabilidade \(g(q)\). O valor médio de \(\log d\) é \(\sum_{q\le w}g(q)\log q\ll\log w\). Escolhendo \(\eta\) suficientemente pequeno, pelo menos metade do peso tem \(d\le z\). [Williams, Mertens em progressões aritméticas](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).

Use os pesos de Selberg \(\lambda_d\) nos produtos \(d\le z\). Para explicitar a conta, determine-os por
\[
       y_r=\sum_{r\mid d}\lambda_dg(d)=\mu(r)h(r)/H(z).
\]
A inversão de Möbius dá \(\lambda_1=1\) e \(|\lambda_d|\le1\): ao inverter, o módulo é \(\prod_{q\mid d}(1+h(q))\sum_{s\le z/d,(s,d)=1}h(s)/H(z)\), cujo numerador conta produtos distintos até \(z\). Além disso
\[
           \sum_{d,e}\lambda_d\lambda_e g([d,e])
        =\sum_r y_r^2/h(r)=1/H(z)
\]
porque \(1/g((d,e))=\sum_{r\mid(d,e)}1/h(r)\). Para um par que evita todos os primos selecionados até \(z\), \((\sum_{d\mid F}\lambda_d)^2=1\). Somar os quadrados sobre o retângulo limita o número de pares sobreviventes por
\[
              A V/H(z) + O\bigl(z^4(\sqrt M+z^2)\bigr)
                         \ll M/(\log M)^2 .
\]
Na cota de erro usaram-se no máximo \(z^2\) pares de pesos, \([d,e]\le z^2\) e \(2^{\omega([d,e])}\le z^2\). Isso prova a alegação também para o número de valores primos distintos. Para outro traço fixo \(n=k+2\), basta usar os primos que decompõem \(n^2-4\), omitindo seus divisores e 2.

A condição puramente algébrica para \(n=43\) admite um conjunto de primos de densidade \(1/16\); a posição das coordenadas imposta pela soma real restringe os possíveis valores primos à cota mais forte acima. Ainda assim o argumento deixa possíveis restos primos e compostos em altura arbitrária. [Condição de classe e exemplo certificado](ClasseDoRestoGrande.md).
