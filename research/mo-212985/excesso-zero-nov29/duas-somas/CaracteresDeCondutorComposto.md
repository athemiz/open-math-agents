# Caracteres de condutor composto para as duas somas primas

Escreva \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\,q\text{ primo}}q\) e \(C(b)=T(b)-P(b)\). Para cada \(t\) inteiro positivo, tome os primeiros cortes genuínos \(B=B(t)\) e \(p=p(t)\) que alcançam \(T(t)\) em \(C\) e \(P\), respectivamente. O inteiro

\[
R(t)=P(p)-P(B)+T(B)-2T(t)
\]

é a soma dos dois excessos não negativos. Portanto \(R(t)=0\) equivale ao encontro triplo. O novo teste combina congruências por primos de tamanho \(\exp(O((\log X)^{2/5}(\log\log X)^{6/5}))\) e conserva apenas caracteres aditivos de condutor igual ao produto desses primos. Ele recupera a contagem exata na oitava \([X,2X)\) com erro absoluto somável. O segundo momento dos mesmos caracteres mostra que tomar os módulos das somas exponenciais já custa pelo menos \(1-o(1)\). [Problema original](https://mathoverflow.net/questions/212985) · [Filtros anteriores com um ou dois primos](../../TwoFormsAtSquareRootModuli.md)

## Um filtro finito com controle de erro

Fixe inteiros \(X,H\ge2\). Seja \(\mathcal A=\{X\le t<2X:R(t)\le H\}\), \(K=|\mathcal A|\), \(N=\#\{t\in\mathcal A:R(t)=0\}\) e

\[
S(\alpha)=\sum_{t\in\mathcal A}e^{2\pi i\alpha R(t)}.
\]

Tome os \(J\) primos de \([Q,2Q]\), com \(Q>1\), e todas as escolhas de \(k\) primos distintos, com \(1\le k\le J\). Denote por \(m\) o produto dos primos escolhidos e por \(\mathbb E_m\) a média uniforme nessas escolhas. Defina

\[
Z=\mathbb E_m\frac1m\sum_{\substack{a\bmod m\\(a,m)=1}}S(a/m),\qquad
\lambda=\mathbb E_m\frac{\varphi(m)}m,\qquad
r=\min\!\left(J,\left\lfloor\frac{\log H}{\log Q}\right\rfloor\right),\qquad
\eta=(r/J+1/Q)^k.
\]

Os termos em \(a\) e \(-a\) mostram que \(Z\) é real. Vale a desigualdade explícita

\[
|Z-\lambda N|\le (K-N)\eta . \tag{1}
\]

Para prová-la, o teorema chinês dos restos dá, para qualquer inteiro \(u\),

\[
W_m(u)=\frac1m\sum_{\substack{a\bmod m\\(a,m)=1}}e^{2\pi iau/m}
      =\prod_{q\mid m}(\mathbf1_{q\mid u}-1/q).
\]

A unidade que aparece na decomposição de cada frequência local permuta os resíduos não nulos. Assim \(\mathbb E_mW_m(0)=\lambda\). Para \(0<|u|\le H\), no máximo \(r\) primos da lista dividem \(u\). Na expansão do produto que limita \(|W_m(u)|\), cada fator é limitado por \(\mathbf1_{q\mid u}+1/Q\). Ordene aleatoriamente a escolha dos \(k\) primos. A probabilidade de que \(j\) posições prescritas contenham só divisores de \(u\) é no máximo \((r/J)^j\), pois a escolha é sem reposição. Somando os termos da expansão obtemos \(\mathbb E_m|W_m(u)|\le\eta\). A soma sobre \(t\) dá (1).

O mesmo cálculo controla o segundo momento. Seja \(D=\#\{(t,s)\in\mathcal A^2:R(t)=R(s)\}\). Cada diferença não nula está em \([-H,H]\), logo

\[
\left|\mathbb E_m\frac1m\sum_{\substack{a\bmod m\\(a,m)=1}}|S(a/m)|^2-\lambda D\right|
\le (K^2-D)\eta . \tag{2}
\]

Como \(|S|\le K\) e \(D\ge K\), para \(K>0\) segue que

\[
\mathbb E_m\frac1m\sum_{\substack{a\bmod m\\(a,m)=1}}|S(a/m)|
\ge \lambda\frac{D}{K}-\left(K-\frac{D}{K}\right)\eta . \tag{3}
\]

## Escalas na oitava

Ponha \(L=\log X\), \(F=L^{3/5}(\log L)^{-1/5}\) e \(H=\lfloor Xe^{-cF}\rfloor\), para uma constante \(c>0\) suficientemente pequena. A discrepância conjunta já demonstrada para as fases dos cortes dá \(K\sim H^2/(4X\sqrt L)\). Esse é o único resultado prévio de distribuição usado para aplicar (1)–(3) nesta escala. [Contagem no triângulo dos excessos](../../DensityHeuristicAtExactPrimePrefixes.md) · [Discrepância conjunta](../../determinant241_bilateral.md)

Fixe \(A>8/c\), tome \(Q=\exp(A L\log L/F)\) e

\[
k=\left\lfloor\frac{L-(3c/2)F}{\log Q}\right\rfloor.
\]

Temos \(\log Q=o(F)\) e \(k\log L=(1/A+o(1))F\). O teorema dos números primos dá \(J\sim Q/\log Q\), em particular \(J\gg k\) e \(r/J+1/Q=O(L/Q)\). Segue, uniformemente nos produtos selecionados, que

\[
\log m = L-(3c/2)F+o(F),\qquad
\eta\le \exp\bigl(-L+(3c/2+1/A+o(1))F\bigr),\qquad
1-k/Q\le\lambda\le1.
\]

Em particular cada \(m<H\) para \(X\) grande, e \(K\eta\ll e^{-cF/4}\). Por (1), \(Z/\lambda=N+O(e^{-cF/4})\). A soma dos erros converge para \(X=2^j\). Assim, para qualquer \(j_0\) suficientemente grande, para cada \(j_1\ge j_0\) a diferença entre as somas de \(N_{2^j}\) e de \(Z_{2^j}/\lambda_{2^j}\) sobre \(j_0\le j\le j_1\) é limitada em valor absoluto pela soma das cotas de (1) divididas por \(\lambda_{2^j}\). A soma dessas diferenças por oitava converge absolutamente quando \(j_1\to\infty\). Em particular, \(\limsup_j Z_{2^j}<1\) equivale à existência de apenas um número finito de encontros. Para provar a unicidade de 28 por essa via seria preciso uma cota assinada com limiar efetivo e cobertura finita até esse limiar.

Por (3) a média com valores absolutos é pelo menos \(1-o(1)\), mesmo na ausência de encontros. Todos os caracteres aditivos na soma têm condutor exatamente \(m\), embora cada fator primo seja \(e^{o(F)}\). A estimativa em separado das somas em caracteres de módulo \(q\) não controla o produto de suas fases no mesmo pivô. Até uma cota de ordem \(\sqrt K\) em cada frequência composta deixaria uma cota absoluta crescente. Uma estimativa que resolva o problema precisa distinguir, nessa média, os sinais da frequência no excesso conjunto.

## Formulação usando primeiro o corte primo

Na escala acima, uma vez fixado o primo \(p\), existe no máximo um candidato \(t\in\mathcal A\) com esse corte. Com efeito, \(0\le P(p)-T(t)\le H<t+1\), logo \(t\) é a parte inteira da inversa de \(T\) em \(P(p)\). O inverso inteiro também funciona no sentido contrário. Se seu excesso superior é \(\le H<p\) e \(t\) está na oitava, então \(P(p)-p<T(t)\le P(p)\), logo \(p\) é o corte canônico.

Seja \(B_0\) o primeiro não primo com \(C(B_0)\ge P(p)\), e \(B_-\) seu antecessor não primo. Se \(C(B_-)<T(t)\), o corte inferior é \(B_0\). Se \(C(B_-)\ge T(t)\), ele é \(B_-\). De fato, \(B_->H\) para \(X\) grande, pois \(B_-\sim X\) em ordem de grandeza pelo teorema dos números primos, e a soma imediatamente antes de \(B_-\) é \(C(B_-)-B_-<P(p)-H\le T(t)\). Essa indexação usa a triangular imediatamente abaixo ou igual à soma até \(p\) e no máximo dois cortes inferiores adjacentes. Em ambas as soluções de inversão, a fase contém as duas somas primas genuínas e o teste \(R\le H\).

## Precisão ainda necessária

A discrepância conjunta atual tem erro normalizado \(O(e^{-\kappa F})\), dado relativamente ao número de pivôs. Em uma janela de excessos de largura unitária, a previsão contínua para a contagem conjunta é da ordem de \(1/(X\sqrt L)\). O erro disponível em contagem é \(O(Xe^{-\kappa F})\). Mesmo uma cota de discrepância normalizada da forma \(O(X^{-1+\epsilon})\) daria erro crescente \(O(X^\epsilon)\). Uma cota uniforme \(o(X^{-1})\) para todos os retângulos é impossível, pois um retângulo de área arbitrariamente pequena pode conter um átomo de peso \(1/X\). Uma estimativa específica à origem continua possível em princípio.

Cilleruelo e Luca demonstram equidistribuição das partes fracionárias de \(\sqrt{P(p)}\). Guth e Maynard controlam contagens de primos em intervalos curtos para todos os inícios a partir do expoente \(17/30+\epsilon\) e para quase todos a partir de \(2/15+\epsilon\). Gafni e Tao dão cotas para os conjuntos excepcionais. Essas estimativas tratam a distribuição marginal ou incrementos das contagens. Nenhuma das três avalia os caracteres assinados acima após selecionar conjuntamente os dois cortes pelo limiar \(R\le H\). A melhor cota anterior em termos do corte primo superior, \(O(X^{2/3}e^{-0.001F})\) por oitava, também cresce. A convergência da soma ponderada dos encontros nessa cota é compatível com soluções isoladas. [Cilleruelo e Luca, Teoremas 2 e 4](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/Sum%20of%20primes.pdf) · [Guth e Maynard, Corolários 1.3–1.4](https://arxiv.org/html/2405.20552v2#S1) · [Gafni e Tao](https://arxiv.org/html/2505.24017v1) · [Cota anterior para as três somas](../../ThreeWayCurvatureBound.md)

## Controles finitos

O verificador recompõe as listas genuínas a partir de um crivo, calcula os dois momentos com racionais exatos e compara com a soma direta das exponenciais complexas. Na segunda oitava, a enumeração diretamente nos cortes primos coincide com a enumeração pelos índices triangulares. [Verificador](check_conductors.py)

| Oitava | \(H\) | Primos usados | \(k\) | \(K\) | \(N\) | \(Z\) | Segundo momento |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| \([4,8)\) | 4 | 2, 3 | 2 | 2 | 1 | \(1/2\) | \(1\) |
| \([2048,4096)\) | 630 | 11, 13, 17, 19 | 2 | 18 | 0 | \(795/46189\) | \(2028107/138567\) |
