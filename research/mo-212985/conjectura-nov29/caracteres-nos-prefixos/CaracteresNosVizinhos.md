# Símbolos quadráticos nos prefixos primos externos

Seja \(Y=C(B)=T(t)\) um encontro inferior genuíno com \(B\ge4\) não primo. Escreva \(U=P(B)\), e tome o primeiro primo \(p=p_j\) tal que \(P(p)\ge Y\). O excesso \(E=P(p)-Y\) está em \([0,p)\). Para cada primo \(q\) vizinho, ponha

\[
A_q=8\bigl(Y+P(q)-P(p)\bigr)+1,\qquad D_q=8P(q)+1=A_q+8E .
\]

O deslocamento \(P(q)-P(p)\) é a soma local, com sinal, das parcelas entre os dois primos. Nos vizinhos imediatos ele é \(-p\) ou \(p_{j+1}\). Logo \(A_q\) pode ser calculado sem consultar a soma absoluta em \(p\). [Problema original](https://mathoverflow.net/questions/212985)

**Para os dois vizinhos imediatos, os dois produtos \(A_qD_q\) são quadrados se e somente se \(P(p)=Y\).** Isso vale em qualquer altura. Na auditoria dos 19 alvos inferiores conhecidos que não são encontros triplos, cada um dos dois produtos é não quadrado. Ao acrescentar \(8U\) a ambos os fatores de cada produto, o mesmo acontece nos 19 casos. Os 76 desacordos nesses quatro testes têm testemunhas com primos \(\ell\le29\). [Auditoria](audit.json)

## No máximo uma concordância em uma janela de primos genuínos

Para \(E>0\) e \(A>0\), defina

\[
f_E(A)=A+4E-\sqrt{A(A+8E)}
      =\frac{16E^2}{A+4E+\sqrt{A(A+8E)}}.
\]

Para \(A,E\) inteiros, \(A(A+8E)\) é quadrado se e somente se \(f_E(A)\) for inteiro. Por derivação e racionalização,

\[
-f'_E(A)=\frac{f_E(A)}{\sqrt{A(A+8E)}}>0,\qquad
-f'_E(A)\le \frac{8E^2}{A^2}.
\]

Assim, se os valores \(A_q\) crescem em uma janela e ocupam um intervalo de comprimento \(W\) cujo mínimo é \(A_{\min}>0\), a condição \(8p^2W<A_{\min}^2\) garante que no máximo um \(f_E(A_q)\) possa ser inteiro. A mesma regra vale para os produtos \((A_q+8U)(D_q+8U)\).

Também há uma prova inteira para dois valores \(A<A'\). Se os dois produtos forem quadrados, escreva \(u=f_E(A)\) e \(v=f_E(A')\), ambos em \([1,4E]\). Temos \(u(2A+8E-u)=v(2A'+8E-v)=16E^2\). Subtrair dá

\[
(u-v)(2A+8E-u-v)=2v(A'-A).
\]

O segundo fator à esquerda é pelo menos \(2A\), de modo que \(u-v\ge1\) e \(A\le v(A'-A)\). A equação de \(v\) também dá \(A'v\le8E^2\). Assim dois produtos quadrados exigem \(AA'\le8E^2(A'-A)\), independentemente de cálculo de derivadas. O teorema inteiro compila em Lean 4.33.1 com os axiomas propext, Classical.choice e Quot.sound. [Prova Lean](TwoShiftedProducts.lean)

Para os vizinhos imediatos \(q=p_{j-1},p_{j+1}\), temos \(W=8(p+p_{j+1})<24p\) por Bertrand. Para \(p\ge905\,238\,547\), Axler dá \(P(p)>p^2/(2\log p)\), de modo que \(Y-p>P(p)-2p>2p^{3/2}\). Para conferir a última desigualdade, ponha \(w=\log p>18\). Temos \(\sqrt p/(2w)>w^2/96>27/8\) pelo termo cúbico da exponencial, e \(2/\sqrt p<1\). Logo \(A_{\min}>16p^{3/2}\), e \(8p^2W/A_{\min}^2<192/256\). Para \(p<905\,238\,547\), todo encontro inferior pertinente está no catálogo usado na auditoria. De fato \(C(B)\ge T(\lfloor B/2\rfloor)\) pelo 1 e pelas parcelas pares a partir de 4, e \(Y\le P(p)\le T(p)\), logo \(B\le2p+1\). Quando \(E=0\) todos os produtos são quadrados. [Axler, teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3) · [Cobertura](../../ContinuousCoverage36200.md)

Mais geralmente ponha \(L=\log p\) e \(R=\lfloor p/(64L^2)\rfloor\). Em todo corte superior suficientemente grande, os \(R\) primos vizinhos de cada lado ficam em \([p/2,2p]\) pelo teorema dos números primos. Assim os \(A_q\) ocupam um intervalo de largura no máximo \(32pR\), cujo mínimo é ao menos \(3p^2/L\) para \(p\) grande, pois \(Y\sim p^2/(2L)\). A variação de \(f_E\) é no máximo \(256R L^2/(9p)<1\). Portanto **se \(E>0\), no máximo um dos \(2R\) produtos é quadrado**. O mesmo vale separadamente para a coordenada com \(8U\) adicionado.

Há uma restrição com as duas coordenadas em um único vizinho. Se ambos os produtos naquele vizinho são quadrados e \(E>0\), a distância entre os seus defeitos inteiros é pelo menos 1. Por integração da cota para a derivada,

\[
1\le f_E(A_q)-f_E(A_q+8U)\le
\frac{64E^2U}{A_q(A_q+8U)}.
\]

Uniformemente na janela acima, \(A_q\sim4p^2/L\) e \(U\sim p^2/(2L^2)\), usando \(B\sim t\sim p/\sqrt L\) nas duas relações genuínas. Portanto uma concordância quadrada dupla num vizinho exige \(E\ge(1/\sqrt 2-o(1))p\), salvo no encontro exato.

## Um módulo que testemunha muitos vizinhos de um mesmo alvo

Chame \(\ell\) de testemunha estrita quando

\[
\left(\frac{A_q}{\ell}\right)\left(\frac{D_q}{\ell}\right)=-1.
\]

Para um produto quadrado isso nunca ocorre. Para um produto ímpar não quadrado \(M\equiv1\bmod8\), o lema harmônico de não resíduos, deduzido de Burgess, dá \(\sum 1/\ell\gg_\epsilon1\) sobre os primos com \(\ell\le M^{1/(4\sqrt e)+\epsilon}\) e \((M/\ell)=-1\), uniformemente em \(M\) suficientemente grande. É aplicado ao produto inteiro, o que exclui automaticamente todos os divisores dele dos sinais estritos. [Cota harmônica e prova](../../excesso-zero-nov29/discriminante/TerminalWitnessDensity.md#harmonic-mass-of-prime-nonresidues)

Todos os produtos \(A_qD_q\) na janela são \(1\bmod8\) e de ordem \(p^4/L^2\). Para cada \(\eta>1/\sqrt e\), use o lema com \(1/(4\sqrt e)+\epsilon<\eta/4\). Se \(E>0\), ao menos \(2R-1\) dos vizinhos recebem massa harmônica \(\gg_\eta1\) de testemunhas \(\ell\le p^\eta\). Somando primeiro pelos vizinhos e depois pelos módulos, e usando \(\sum_{\ell\le p^\eta}1/\ell=O_\eta(\log\log p)\), obtemos **um mesmo primo \(\ell\le p^\eta\) que é testemunha estrita para \(\gg_\eta R/\log\log p\) dos vizinhos genuínos**. O primo é escolhido pelos sinais efetivamente observados, e a afirmação não o restringe aos divisores estruturais do corte inferior.

## Correlação exata num ciclo de resíduos

Fixe um primo ímpar \(\ell\) e escreva \(\chi\) para o seu caráter quadrático, com valor zero em zero. Em um ciclo completo de massas primas com incremento uma unidade módulo \(\ell\), os valores \(x=A_q\bmod\ell\) percorrem todas as classes. Ponha \(a=8E\bmod\ell\) e \(c=8U\bmod\ell\). Se \(a=0\), nenhuma das duas coordenadas pode exibir testemunha. Se \(a\ne0\), o número exato de testemunhas numa coordenada é \((\ell-1)/2\), pois a soma \(\sum_x\chi(x(x+a))=-1\) tem dois termos nulos.

Quando também \(c\ne0\), as duas coordenadas juntas testemunham em \(3\ell/4+O(\sqrt\ell)\) das classes, uniformemente em \(a,c\). Fora das até quatro raízes nulas, a ausência de testemunha nas duas coordenadas tem indicador

\[
\tfrac14(1+\chi(x(x+a)))(1+\chi((x+c)(x+c+a))).
\]

As duas somas quadráticas valem \(-1\). A soma quártica tem módulo no máximo \(3\sqrt\ell\) quando \(c\ne a,-a\), por Weil. Se \(c=a\) ou \(c=-a\), há uma raiz dupla. Tirar o seu quadrado na soma, e corrigir apenas o termo dessa raiz, dá módulo no máximo 2. A contagem de testemunhas simultâneas por essa via requer um ciclo completo ou outra informação sobre os incrementos genuínos. Se \(c=0\), as duas coordenadas coincidem. [Weil, *On some exponential sums*](https://doi.org/10.1073/pnas.34.5.204)

Em particular, se \(E>0\) e algum primo estrutural ímpar \(\ell\) não divide \(E\), qualquer corrida futura de \(\ell\) primos consecutivos numa única classe reduzida módulo \(\ell\) fornece \((\ell-1)/2\) testemunhas na primeira coordenada. O deslocamento local que define \(A_q\) deve ser conhecido desde o corte \(p\). Essa conclusão permite prescrever a família de módulos no argumento por ciclos, enquanto a cota de Burgess dá testemunhas próximas com módulos variáveis.

## Corridas genuínas com dois sinais prescritos

Em toda oitava \([H,2H]\) suficientemente grande há um primo auxiliar \(\ell\asymp c_0\log\log\log H\) e uma corrida de \(\gg\log\ell\) postos primos consecutivos com

\[
\chi_\ell(8S_j+1)=\chi_\ell(8(S_j+U)+1)=-1 .
\]

Os intervalos superiores completos estão dentro da mesma célula inferior de \(U=P(B(t))\) e \(d=B(t)-t\) constantes. Há também uma corrida com ambos os sinais \(+1\) e as mesmas propriedades de congelamento dos dados inferiores. Na primeira, os prefixos desses postos são todos não triangulares. Na segunda, todos os prefixos passam pelos dois testes de quadrado desse módulo.

Para provar, escolha \(\ell\) por Bertrand e use blocos de \(2\ell\) primos consecutivos em \(1\bmod\ell\) na versão com congelamento da prova de Maynard. A cota de blocos e o descarte dos que tocam uma transição inferior continuam válidos com \(2\ell\) no comprimento, tomando \(c_0\) pequeno. [Blocos de Maynard e controle das transições](../residuos-soma-superior/DistribuicaoEmBlocos.md)

Fixe \(k=\lfloor(1/4-\delta)\log_2\ell\rfloor\) com \(0<\delta<1/4\). Para um início de corrida, os \(2k\) argumentos dos caracteres, como funções do primeiro resíduo \(x\), são os deslocamentos \(x+8i\) e \(x+8i+c\), \(0\le i<k\), onde \(c=8U\bmod\ell\) é fixo. Se houver duplicatas, remova-as. Para prescrever o mesmo sinal em todos os \(m\le2k\) deslocamentos restantes, a expansão do produto dos indicadores dá \(\ell/2^m+O(m\sqrt\ell+m)\) inícios, uniformemente nos deslocamentos. Cada soma não vazia é estimada por Weil porque as raízes são distintas. Os termos nulos corrigem no máximo \(m\) pontos. Como \(\ell/2^{2k}\ge\ell^{1/2+2\delta}\), existem inícios para ambos os sinais. Os primeiros \(\ell\) postos visitam todos os resíduos e os postos restantes permitem completar a corrida.

## Auditoria

O verificador usa as duas somas vizinhas arquivadas em cada caso. Em cada coordenada, calcula os dois fatores inteiros e procura um primo que dê sinais estritamente opostos. Os quatro produtos são quadrados em 28, e os 76 produtos dos 19 outros alvos são não quadrados. O maior primeiro primo testemunha é 29. O verificador também confere 119.548 correlações transladadas em campos de ordem prima até 113, incluindo 3.124 quárticas com raiz dupla. [Somas genuínas dos dois vizinhos](../duas-fatoracoes-reais/transported_witnesses.json) · [Verificador](check_outer_symbols.py) · [Resultados](audit.json)

    python -B work/conjectura-nov29/caracteres-nos-prefixos/check_outer_symbols.py
