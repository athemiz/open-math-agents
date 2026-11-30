# Um único campo pode detectar todas as parcelas superiores

Na diagonal genuína \(S=P(p)=C(B)\), ponha \(X=8S+1\) e \(y=2B+1\). Suponha que um primo ímpar \(d\mid y\) satisfaça \((X/d)=-1\). Então para **todo** inteiro ímpar \(R\) coprimo a \(d\), o inteiro positivo
\[
                       N=y^2+dXR^2
\]
tem algum primo ímpar inerte em \(\mathbb Q(\sqrt{-d})\) de valoração ímpar. Esse único campo exclui o encontro em cada parcela superior elegível. O primo inerte pode depender de \(R\).

De fato, \(v_d(N)=1\) e \(N/d\equiv XR^2\bmod d\). Se \(N\) fosse norma no corpo local ramificado \(\mathbb Q_d(\sqrt{-d})\), essa unidade teria de ser quadrado módulo \(d\): em \(a^2+db^2\) as duas valorações têm paridades diferentes, e valoração 1 obriga \(b\) unidade e \(d\mid a\). Pode-se inclusive obter o primo inerte global por reciprocidade quadrática, sem um teorema de normas.

* Se \(d\equiv3\bmod4\), então \((-d/q)=(q/d)\) para primos ímpares \(q\ne d\). O símbolo de Legendre de \(N/d\) no primo \(d\) vale \(-1\). Para \(d\equiv3\bmod8\), temos \(N\equiv4\bmod8\), logo o expoente de 2 é par. Para \(d\equiv7\bmod8\), 2 já é resíduo em \(d\). Em ambos os casos algum fator primo ímpar tem o sinal exigido e expoente ímpar.
* Se \(d\equiv1\bmod4\), temos \(v_2(N)=1\), e \(n=N/(2d)\) é ímpar e coprimo a \(d\). Por reciprocidade, \((-d/n)=(-1/n)(n/d)\). Como \(n\equiv1\bmod4\) se \(d\equiv1\bmod8\), e \(n\equiv3\bmod4\) se \(d\equiv5\bmod8\), vale \((-1/n)=(2/d)\). Além disso \((n/d)=(2/d)(X/d)\). O produto é \(-1\); a multiplicatividade do símbolo de Jacobi dá o primo requerido.

O argumento só garante expoente ímpar. No exemplo \(B=423,\ d=7\), uma fatoração completa dá até expoente 1 em pelo menos um primo inerte para todos os 64 primos \(R\) de \((423,846]\). [Controles inteiros](Controles.md).

Entre os onze encontros documentados maiores que 28, a hipótese vale em nove. Os primeiros divisores \(d\) que servem em ordem crescente dos cortes são \(829,7,13171,13417,390289,539947,13,241,5\), omitindo \(B=142511,14793444\), cujos divisores não servem. Por exemplo, em \(B=414\), o próprio \(2B+1=829\) é primo e pertence ao prefixo superior até \(p=967\). Nos demais oito casos listados o divisor pertence ao prefixo inferior. Para um corte arbitrário, falta demonstrar que os divisores de \(2B+1\) ou algum outro teste sempre fornecem uma obstrução. [Verificador](conferir_divisores.py) · [Teorema para uma fração uniforme de parcelas](ParcelasNasDuasSomas.md).
