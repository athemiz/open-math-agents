# Dois resíduos com o crivo superior truncado

Seja \(Y=T(t)=C(B)\) um encontro inferior genuíno, onde \(T(t)=t(t+1)/2\), \(P(x)\) soma os primos até \(x\) e \(C(B)=T(B)-P(B)\). Seja \(p\) o primeiro primo com \(P(p)\ge Y\), com excesso \(E=P(p)-Y\in[0,p)\). Escreva \(D=2Y-T(B)\). O objetivo é excluir \(E=0\) usando a soma crivada no intervalo real acima de \(B\).

Para todo candidato suficientemente grande, pode-se parar o crivo \(0.1p^{1/6}(\log p)^{2/3}\) abaixo de \(\sqrt p\). Uma igualdade exige que o resíduo canônico de uma única soma truncada pertença aos inteiros pares em \([0,p/10]\). Também se pode usar apenas as somas truncadas nos dois primos externos ao candidato, com uma restrição sobre a diferença de seus resíduos. A regra dá certificados em candidatos individuais sempre que o resíduo fica fora da faixa exigida.

## A deficiência da correção omitida

Para um primo ímpar \(x>B\) e um limiar inteiro \(2\le z\le B\) com \(z^2\ge B\) e \(z^3\ge x\), ponha

\[
W_z(x)=\sum_{\substack{B<n<x\\P^-(n)>z}}(x-n),\qquad
V_z(x)=\sum_{\substack{z<a\le b,\ ab<x\\a,b\ {\rm primos}}}(x-ab).
\]

Aqui \(P^-(n)\) é o menor fator primo. Semiprimos sobreviventes em \((B,x)\) são exatamente os produtos da segunda soma, incluindo quadrados de primos. Com \(E_x=P(x)-Y\), a igualdade inferior dá \(P(x-1)-P(B)=D+E_x-x\). Logo

\[
W_z(x)+D=x\bigl(1+\pi(x-1)-\pi(B)\bigr)+V_z(x)-E_x.
\tag{1}
\]

Para testar \(E=0\), calcule o resíduo \(R_p=(W_z(p)+D)\bmod p\) em \([0,p-1]\). Se \(K_p<p\) é uma cota superior de \(V_z(p)\), então uma igualdade exige \(R_p\) par e \(0\le R_p\le K_p\). Cada defeito \(p-ab\) é par e positivo. A centralização pela parcela terminal produz um peso individual no máximo \(2\sqrt p(\sqrt p-z)\).

Uma cota inteira reproduzível usa os fatores candidatos de uma roda \(M\) composta de primos até \(z\). Para \(X\ge x\), ponha

\[
\mathcal A_X=\{a\in\mathbb Z:z<a\le\lfloor(X-1)/(z+1)\rfloor,\ \gcd(a,M)=1\},
\qquad K_x=\sum_{\substack{a,b\in\mathcal A_X\\a\le b}}(x-ab)_+ .
\tag{2}
\]

Todo par primo omitido já está em \(\mathcal A_X\). A cota vem de aritmética inteira, sem decidir a primalidade dos fatores candidatos. Para calcular \(W_z(x)\bmod x\), pode-se usar um crivo segmentado ou a recorrência ponderada de Legendre, somente no anel de resíduos.

## A escala uniforme em que a correção cabe no resíduo

Ponha \(s=\sqrt p\) e \(h=s-z\), com \(h\to\infty\) e \(h=o(s)\). Todos os fatores possíveis estão em \((s-h,p/(s-h)]\), cuja extremidade direita é \(s+(1+o(1))h\). Para todo número fixo de subdivisões desse intervalo em partes de comprimento proporcional a \(h\), Brun–Titchmarsh limita sua contagem de primos em cada parte a \((2+o(1))\) vezes o comprimento dividido por \(\log h\). A estimativa é uniforme nas origens dos intervalos. [Montgomery e Vaughan, *The large sieve*](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Nas coordenadas \(a=s+hi,b=s+hj\), temos \((p-ab)_+/(sh)=(-(i+j))_++o(1)\), uniformemente na região dos fatores. A soma ordenada é limitada por uma soma de Darboux superior da função \((-(i+j))_+\), com densidade superior \(2h/\log h\) por unidade em cada coordenada. Primeiro leve \(p\) ao infinito para uma divisão fixa e depois refine a divisão. A pequena faixa adicional depois de \(1\) pode ser incluída num intervalo fixo \([-1,1+\varepsilon]\) e depois retirada fazendo \(\varepsilon\to0\). A integral em \([-1,1]^2\) vale \(4/3\). Para a soma não ordenada, tome metade da soma ordenada e acrescente metade da diagonal. Há \(O(h/\log h)\) fatores na diagonal e cada termo vale \(O(sh)\), total de ordem inferior. Portanto

\[
V_z(p)\le \left(\frac83+o(1)\right)\frac{\sqrt p\,h^3}{(\log h)^2}.
\tag{3}
\]

Em particular, para \(h\sim c p^{1/6}(\log p)^{2/3}\), vale \(V_z(p)\le(96c^3+o(1))p\). O valor \(c=1/10\) deixa a cota estritamente abaixo de \(p/10\) para \(p\) grande. O teorema dos números primos e a definição do cruzamento dão \(p\sim B\sqrt{\log B}\). Nessa escala, \(z^2>B\), \(z^3>p\) e \(z<B\) em toda altura suficiente. A fórmula (2) dá uma cota finita sem depender de um início efetivo para (3).

## A diferença nos primos externos

Sejam \(u<p<v\) os vizinhos primos imediatos de \(p\), com \(B<u\), e use o mesmo \(z\) para os três extremos. Como \(E_u=E-p\) e \(E_v=E+v\), defina

\[
R_u=(W_z(u)+D-p)\bmod u,\qquad R_v=(W_z(v)+D)\bmod v,
\]

sempre como resíduos canônicos. Sob \(E=0\), esses resíduos são \(V_z(u)\bmod u\) e \(V_z(v)\bmod v\). Se \(K_u<u\) e \(K_v<v\), ambos têm de ser pares, satisfazer suas cotas individuais e verificar

\[
0\le R_v-R_u\le K_v-K_u . \tag{4}
\]

Aqui as duas cotas em (2) devem usar a mesma lista \(\mathcal A_v\). Com efeito, a deficiência de cada produto \(ab\) cresce entre os dois cortes por \((v-ab)_+-(u-ab)_+\ge0\). A soma sobre os semiprimos genuínos é limitada pela soma sobre os pares candidatos. Se nenhum produto da lista cair em \((u,v)\), a diferença genuína é múltipla de \(v-u\), pois então cada produto sobrevivente contribui zero ou exatamente \(v-u\).

Pode-se usar uma faixa analítica em (4) em lugar da roda. O número de pares primos omitidos até \(v\) é \(O(h^2/(\log h)^2)\), por Brun–Titchmarsh na faixa dos fatores. O teorema de Baker, Harman e Pintz dá \(v-u=O(p^{21/40})\). Assim \(\sqrt v-\sqrt p\) e \(\sqrt p-\sqrt u\) são \(o(h)\) na escolha de \(h\) acima. A cota (3) se aplica também a \(u,v\) com o mesmo limiar e garante que as duas deficiências cabem nos módulos. Como cada parcela cresce no máximo \(v-u\), a faixa necessária para \(R_v-R_u\) tem comprimento \(O((v-u)p^{1/3}(\log p)^{-2/3})\), em particular \(O(p^{103/120}(\log p)^{-2/3})\). [Baker, Harman e Pintz, Teorema 1](https://doi.org/10.1112/plms/83.3.532)

## Controles em cortes genuínos

No encontro inferior \(B=1\,877\,617\), \(t=1\,808\,976\), o primo central é \(p=7\,065\,041\). Usando \(z=2651\), as deficiências omitidas têm cota total \(5470\) pela roda de \(2,3,5,7\). O crivo direto fornece \(R_p=1\,099\,962\), que exclui o alvo embora ainda haja produtos omitidos. No maior corte arquivado, com \(p=106\,016\,100\,865\,679\), o limiar \(z=10\,296\,222\) deixa 190 inteiros até \(\lfloor\sqrt p\rfloor\). A cota da roda é \(2\,524\,504\,094\,754\) e o resíduo é \(67\,570\,031\,166\,849\). Esse último resíduo foi conferido a partir do excesso arquivado e dos semiprimos genuínos na faixa dos fatores.

Os 19 encontros inferiores arquivados posteriores a 28 são excluídos tanto pelo teste central quanto pelo teste dos vizinhos. Para \(p\le10^7\), o verificador calcula diretamente as somas truncadas em 11 linhas do catálogo. Nas alturas maiores, usa os prefixos arquivados para reconstruir os resíduos e auditar a obstrução. Os limiares do catálogo usam \(z=\lfloor\sqrt p\rfloor-\max\{1,\lfloor(p\lfloor\log_2p\rfloor^4/10^7)^{1/6}\rfloor\}\), com \(z=3\) em 28, onde o teste admite a igualdade. Ainda é necessário obter um resíduo fora das faixas para cada candidato desconhecido. [Catálogo das somas](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Vizinhos genuínos](../../conjectura-nov29/duas-fatoracoes-reais/transported_witnesses.json) · [Verificador](conferir_camada.py) · [Correções pela tangente e por graus superiores](TangenteECurvatura.md)
