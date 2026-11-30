# As massas primas normalizadas cruzam por saltos

Escreva \(P(x)=\sum_{q\le x,\ q\text{ primo}}q\), \(T(t)=t(t+1)/2\) e \(C(B)=T(B)-P(B)\). Tome um corte não primo \(B\), e seja \(p\) o primeiro primo com \(P(p)\ge C(B)\). Ponha \(U=P(B)\), \(V=P(p)\), \(L=\log B\) e
\[
 F_x(\lambda)=\frac{P(\lambda x)}{P(x)},\qquad
 D(\lambda)=F_B(\lambda)-F_p(\lambda),\qquad 0<\lambda<1.
\]
Em particular, o caso \(V=C(B)\) usa uma igualdade exata entre as duas somas genuínas. Estas definições valem sem triangularidade.

**As massas relativas não têm uma ordem única sob dilatação.** Já há cortes genuínos com \(P(p)=C(B)\) em que \(D\) passa de positivo a negativo num primo da faixa superior e volta a positivo num primo da faixa inferior. Nas duas passagens, o salto pode atravessar zero sem jamais atingi-lo. Isso acontece também em altura arbitrária nos cortes canônicos \(B=q+1\), com \(q\) primo, quanto aos dois sentidos de passagem. A afirmação de ausência de zero nessa faixa exige a condição aritmética abaixo.

## O sinal perto do último primo e numa janela maior

O teorema dos números primos dá \(U\sim B^2/(2L)\), \(C(B)\sim B^2/2\), \(V\sim B^2/2\) e \(p\sim B\sqrt L\). De fato, \(0\le V-C(B)<p\) pela escolha canônica. Como \(p=o(P(p))\), segue \(V\sim C(B)\). Daí, escrevendo \(w=\log p\), segue primeiro \(B^2\sim p^2/w\) e então \(w-L\sim\tfrac12\log L\) e \(w\sim L\). [Axler, equações (1.3) e (1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Seja \(q\) o último primo até \(B\). Para \(\lambda\) imediatamente abaixo de \(q/B\), a cauda inferior contém apenas \(q\). A cauda superior consiste nos primos num intervalo que termina em \(p\), de comprimento \(H\asymp (B-q)\sqrt L\). Suponha \(B-q=o(\log L)\). Brun–Titchmarsh dá \(O(H/\log H)=o(\sqrt L)\) primos na cauda superior, pois \(\log H\ge (1/2+o(1))\log L\). Portanto
\[
 D\big((q/B)^-\big)=\frac{P(p)-P(pq/B)}{V}-\frac{q}{U}
       =-(2+o(1))\frac L B<0.                             \tag{1}
\]
Não há primo superior exatamente em \(pq/B\) para \(p>B\): se fosse \(r\), então \(pq=Br\) implicaria \(p\mid r\) e \(r=p\), seguido de \(q=B\). Logo a definição lateral não altera a soma superior da fórmula. Imediatamente à direita de \(q/B\), a cauda inferior é zero e a superior ainda contém \(p\). Em particular \(D(q/B)>0\). Para qualquer \(B<p\) não primo, também \(D(1-1/(2p))=p/V>0\). [Montgomery e Vaughan, equação (1.12)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Há outro sinal positivo antes desses saltos. Fixe \(17/30<\theta<0.99\) e ponha \(a=B^{\theta-1}\). Em ambos os cortes \(x=B,p\), o intervalo \(((1-a)x,x]\) tem comprimento \(ax\) dentro da faixa do Corolário 1.3 de Guth e Maynard, com folga no expoente inferior para um \(\epsilon>0\) fixado. As bordas fracionárias custam no máximo dois inteiros. A contagem é \(ax/(\log x)(1+O(L^{-3}))\), pois trocar \(\log((1-a)x)\) por \(\log x\) custa \(O(a/L)\) relativamente. Cada primo pesa \(x(1+O(a))\). A expansão de \(P(x)\) dá, uniformemente nos dois cortes,
\[
 \frac{P(x)-P((1-a)x)}{P(x)}
   =2a\left(1-\frac{1}{2\log x}+O(L^{-2})\right).
\]
Em consequência,
\[
 D(1-a)=a\left(\frac1L-\frac1w+O(L^{-2})\right)
       \sim\frac{a\log L}{2L^2}>0.                       \tag{2}
\]
Como \(1-a<q/B\) sob a hipótese de (1), o sinal cai e volta a subir dentro de \((1-a,1)\). Para \(B=q+1\) isso ocorre para todos os primos \(q\) suficientemente grandes. As estimativas provam os sinais para os próprios cortes canônicos, inclusive na faixa de um possível encontro. [Guth e Maynard, Corolário 1.3](https://arxiv.org/html/2405.20552v2#S1)

## Aritmética no cruzamento

O numerador inteiro de \(D(\lambda)\), com denominador \(UV\), é
\[
 N(\lambda)=U R_p(\lambda)-V R_B(\lambda),\qquad
 R_x(\lambda)=P(x)-P(\lambda x).
\]
Os saltos em \(\lambda\) crescente são \(-Ur\) em \(r/p\) para cada primo superior \(r\), e \(+V s\) em \(s/B\) para cada primo inferior \(s\). As duas malhas não têm nenhum ponto de salto comum, pelo mesmo argumento de \(ps=Br\) acima. Assim a transição de positivo para negativo exige um salto superior, possivelmente precedido por um platô zero. A transição de (1) em \(q/B\) é estrita e feita por um salto inferior.

Com \(G=\gcd(U,V)\), todo zero com massas de cauda positivas exige
\[
 U/G\mid R_B(\lambda),\qquad V/G\mid R_p(\lambda).
\]
Em particular, se \(G\le \tfrac13 B^{1-\theta}\), então **não há zero em \([1-a,1)\)** para \(B\) suficientemente grande. De fato, \(R_B(\lambda)\le R_B(1-a)=(2+o(1))aU<U/G\). Se \(R_B(\lambda)=0\), então \(R_p(\lambda)\ge p>0\). Neste regime ambos os saltos de sinal são estritos. Sem a hipótese sobre \(G\), um zero interior nessa janela requer \(G\ge (1/2-o(1))B^{1-\theta}\). O critério exato, em qualquer altura e sem aproximação, é \(R_B(\lambda)<U/G\).

Há duas exclusões efetivas quando de fato aparece um zero interior numa diagonal genuína \(V=C(B)\):

- Se \(R_B(\lambda)=q\) e \(U\nmid V\), a igualdade normalizada implica \(U/G=q\), logo \(q\mid U\). Isso exclui \(V=T(t)\), pois o último primo inferior nunca divide \(P(B)\) quando \(C(B)\) é triangular. Para ver diretamente na altura de (1), ponha \(h=B-t\) e \(J=B+t+1\). Num triplo \(hJ=2U\) e \(h\sim B/(2L)\). Então \(h<q<J<2q\), logo \(q\nmid U\). [Resultado em toda altura](../../LastPrimeOfATriangularNonprimeSum.md)
- Seja \(A\) a parte de \(R_p(\lambda)\) composta dos fatores primos até \(B\), com multiplicidades. Num triplo \(t<B\), e todo fator primo de \(V=T(t)\) é no máximo \(t+1\le B\). Logo um zero exige \(V/G\mid A\). Assim um zero observado com \(A<V/U\) exclui o triplo. Em particular, se \(p>B\) e \(V>U\), um zero com \(R_p(\lambda)=p\) exclui o triplo. Se \(V>2U\) e a cauda superior consiste nos dois primos \(r,p\), ambos maiores que \(B\), cuja média é prima, a parte \(A\) é 2 e vale a mesma exclusão.

Essas condições usam uma igualdade normalizada em um ponto interior. Os sinais obrigatórios podem atravessar zero por um salto e os exemplos abaixo verificam exatamente esse comportamento.

## Controles com \(P(p)=C(B)\)

Cada linha da tabela mostra um salto em direção crescente de \(\lambda\). Os sinais são calculados nos inteiros antes e depois do salto.

| \(B\) | \(p\) | Ponto | Antes, \(N(\lambda^-)\) | Depois, \(N(\lambda)\) |
|---:|---:|:---|---:|---:|
| 9 | 11 | \(7/11\) | 110 | −9 |
| 9 | 11 | \(7/9\) | −9 | 187 |
| 414 | 967 | \(947/967\) | 13012227 | −905832 |
| 414 | 967 | \(409/414\) | −14912073 | 14211999 |
| 499848655087 | 2597969646739 | \(2597969645903/2597969646739\) | 7935965499722050666547346298925180 | −4344661391100533168095350011354422 |
| 499848655087 | 2597969646739 | \(499848655081/499848655087\) | −10957965973050523230196087138985566 | 49122507578936736393612385752183948 |

No encontro triplo de valor 28, \(U=17\), \(V=28\) e \(G=1\). Os dois saltos atravessam zero sem atingi-lo. No controle maior, \(U=4727009382187794716334\), \(V=120197329614203475099994\), \(G=34\) e a cauda inferior na primeira linha grande tem massa \(2999091930280<U/G\). Assim nenhum ponto entre o salto superior mostrado e 1 atinge zero. No controle de corte 414, \(U=14697\), \(V=71208\) e \(G=207\). A cauda inferior entre os dois saltos mostrados é 409, coprimo a \(U/G=71\). Pela divisibilidade exata, também nesse intervalo não há zero.

O verificador calcula as massas com os algoritmos de Deléglise–Rivat e Lagarias–Miller–Odlyzko, e também com Eratóstenes nos casos pequenos. Para as caudas, faz um crivo segmentado com base até a raiz quadrada e compara as razões por produtos inteiros. Os pares são do catálogo de igualdades entre os prefixos primo e não primo. [Catálogo](../../prime_nonprime_overlap_levels.json) · [Verificador](conferir_dilatacao.js)

```powershell
node conferir_dilatacao.js /caminho/para/primesum
```

As inversões refutam o pareamento que moveria toda a massa das duas distribuições normalizadas em uma única direção. Usar o cruzamento para excluir uma tripla exigiria uma razão adicional para atingir um valor inteiro específico durante esses saltos. Os controles deixam explícita essa lacuna.
