# A exceção 31 com \(P\le50.000.000\)

A classificação inteira exclui ambos os sinais do caso \(V_0=31\) quando \(P=(B-t)/g\le50.000.000\). Dois métodos deram os mesmos 2.419.554 pares modulares, dos quais 1.900.975 coprimos. Nenhum par admitiu a altura e o determinante exigidos. [Registro de produção](producao.json)

Esta é a parte com \(P\) pequeno da classificação. As entradas são a [redução pela norma](../norma-do-candidato/CofatorDaNorma.md), as [identidades dos fatores dos centros](../norma-excepcional/LadoDosCentros.md) e a [janela mais estreita de \(\rho\)](../intervalo-da-excecao/IntervaloLocal.md). O cálculo usa as duas somas primas por meio dessas condições necessárias.

## Cobertura

Ponha \(Q=(B+t+1)/g\) e escreva \(r=(v-u)/2=ca_0^2\), \(s=(v+u)/2=(62/c)b_0^2\), com \(c=2^e31^f\in\{1,2,31,62\}\). Temos \(PQ=62D\), \(D\equiv1\bmod8\), \(g=a_0b_0\) e

\[
 \gcd(P,Q)=1,\qquad rQ-sP=\pm16,\qquad 2B+1=(P+Q)a_0b_0.
\]

São ímpares \(a_0,b_0\), e \(\gcd(D,a_0b_0)=1\) porque uma divisão comum também dividiria \(8m\) e seria menor que o primo \(m\). Pelas posições de 2 e 31 no determinante, \(P=C_P d_1\), \(Q=C_Q d_2\), com \(C_P=2^e31^{1-f}\), \(C_Q=62/C_P\), e \(d_1,d_2\) ímpares. De \(D=d_1d_2\equiv1\bmod8\) segue \(d_1\equiv d_2\bmod8\).

Se \(\lambda=Q/P\), a identidade \((\lambda-1)^2/(4\lambda)=\rho\pm m/U\), com \(m/U<10^{-20}\), dá

\[
 257.77777536960<\lambda<257.77777584964,\qquad
 2\,656\,318\,684\,147\cdot10^{16}<B<2\,656\,319\,920\,115\cdot10^{16}.
\]

Para \(B\), inverte-se o modelo de \(Z\) com a margem de erro de \(2.65\cdot10^{-9}\). A verificação racional usa a faixa estreita de \(\rho\) e os extremos de \(\log B\) já utilizados na classificação. A identidade

\[
 c P a_0^2=\frac{2B+1}{(1+\lambda)\big((b_0/a_0)/c\big)}
\]

dá \(100\,683\,000\cdot10^{18}<c P a_0^2<100\,683\,100\cdot10^{18}\). As extremidades das três faixas são conferidas em [Python](compare_reference.py).

## Os dois métodos

- **Frações contínuas.** Use \(j=2320P-9Q\), para o qual \(1735324P<10^{11}j<2167360P\). Para cada \(c,j\), a equivalência \((2320C_P-9C_Q)d_1\equiv j\bmod72C_Q\), com \(d_1\) ímpar, dá uma progressão a cortar pela faixa de \(j/P\) e pelo teto em \(P\). Para a coprimalidade, \(\gcd(P,j)=\gcd(P,9Q)\). Se esse máximo divisor não é 1, a única possibilidade de \(\gcd(P,Q)=1\) é que seja 3 ou 9 e que \(Q\) seja coprimo a 3. Dado um par coprimo, \(b_0/a_0\) é convergente de \(\alpha=(c/P)\sqrt D\) pelo critério de Legendre. O erro é \(16/[(62/c)P a_0^2(\alpha+b_0/a_0)]<1/(2a_0^2)\). O caso de \(D\) quadrado já é impossível pelo [determinante normalizado](../norma-excepcional/SuporteDoDivisorComum.md). Os convergentes são calculados em inteiros e testados até o teto de \(a_0\).
- **Congruências quadráticas.** Percorra \(P=C_Pd_1\) diretamente e enumere \(Q\equiv C_Qd_1\bmod8C_Q\) dentro da janela estrita de \(Q/P\). Teste \(\gcd(P,Q)\) pelo algoritmo de Euclides. Para cada \(P,Q\), percorra os ímpares \(a_0\) na janela de \(c P a_0^2\), alargada para \([100\,682\,900,\ 100\,683\,200]\cdot10^{18}\). Com \(A=cQ/2\), \(M=(62/c)P/2\), a condição é \(A a_0^2\equiv\pm8\bmod M\). O resíduo e sua diferença avançam por somas módulo \(M\) quando \(a_0\) aumenta de dois. Quando a congruência passa, uma divisão e uma raiz quadrada inteira verificam se \((A a_0^2\mp8)/M\) é \(b_0^2\) para um ímpar \(b_0\). Este método não usa frações contínuas.

Ambos verificam \(\gcd(D,a_0b_0)=1\) e a altura pelos inteiros. A comparação Python é independente da enumeração de \(j\) e da recorrência da raiz quadrática. Ela usa uma busca direta pelos valores de \(Q\) e as expansões euclidianas dos dois extremos de um encerramento racional de \((c/P)\sqrt D\) com 100 casas. Os extremos têm de concordar em todos os quocientes até o teto do denominador. As contagens e os passos de frações contínuas concordaram para \(1\le P\le10^6\) e para \(1.999.999.000\le P\le2.000.000.000\). [Registro da comparação Python](comparacao-python.json)

## Limites da aritmética

O programa de frações contínuas aceita \(P\le2\cdot10^9\). Então \(D=PQ/62<258(2\cdot10^9)^2/62<2^{64}\) e \(N=31^2D<2^{74}\). A fração contínua representa cada quociente completo como \((\sqrt N+h)/d\), com \(0\le h\le\lfloor\sqrt N\rfloor\), \(0<d<2\sqrt N<2^{38}\) e \(d\mid N-h^2\). A atualização \(h'=kd-h\), \(d'=(N-h'^2)/d\) preserva essas propriedades. De fato \(k=\lfloor(\lfloor\sqrt N\rfloor+h)/d\rfloor\) dá \(h'\le\lfloor\sqrt N\rfloor\), e \(k\ge1\) implica \(h'\ge0\) se \(d\ge h\). Se \(d<h\), use \(kd>\sqrt N+h-d>h\). Como o quociente seguinte é maior que 1, \(d'<2\sqrt N\). A multiplicação para o denominador seguinte do convergente é testada antes de usar seus 64 bits inferiores.

Como \(j\ge1\), temos \(P\ge46140\). Da janela vem \(a_0<2^{36}\). Um numerador de convergente com denominador \(a_0\) satisfaz \(b_0/a_0<\alpha+1<128\), logo \(b_0<2^{43}\). No método direto, a fórmula de \(b_0^2\) dá o mesmo limite. Os produtos para o determinante, os quadrados e \(2B+1\) ficam abaixo de \(2^{128}\). A raiz em ponto flutuante é apenas um valor inicial, corrigido por comparação inteira dos quadrados.

No método direto, \(P\le50.000.000\) garante \(M\le1.550.000.000\). As multiplicações antes das reduções dos resíduos são menores que \(4M^2\le9.61\cdot10^{18}<2^{64}\). Para a posição dos extremos de \(Q\) calcula-se separadamente a parte inteira \(257P\), de modo que o restante da multiplicação também cabe em 64 bits.

## Reprodução

Execute os comandos nesta pasta. Os dois métodos levaram aproximadamente 0,28 s e 0,85 s no ambiente do certificado, fora a compilação. O piloto por frações contínuas até \(P=10^8\) levou cerca de 0,52 s e também retornou zero, mas o corte de produção é exatamente \(50.000.000\).

~~~sh
go build -o centros.exe centros.go direto.go
./centros.exe -max 50000000
./centros.exe -direct -max 50000000
python -B compare_reference.py ./centros.exe
python -B compare_reference.py ./centros.exe --min 1999999000 --max 2000000000
~~~
