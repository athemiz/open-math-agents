# Monotonicidade dos quocientes pelos índices

Sejam \(p_i\) o \(i\)-ésimo primo e \(b_j\) o \(j\)-ésimo inteiro positivo não primo, incluindo 1. Escreva \(P(x)=\sum_{p\le x}p\), \(C(x)=T(x)-P(x)\) para \(x\) inteiro, e

\[
 U_i=\frac{\sqrt{8P(p_i)+1}}i,\qquad
 V_j=\frac{\sqrt{8C(b_j)+1}}j.
\]

Sem hipótese sobre os zeros de zeta, \(U_{i+1}>U_i\) para todo \(i\ge4\) e \(V_{j+1}<V_j\) para todo \(j\ge2\). Ambos os limiares são os menores possíveis. Em encontros \(P(p_i)=C(b_j)\) com esses índices, \(j/i\) cresce estritamente quando o valor comum aumenta. Em encontros com um triangular, \(A/i\) cresce na lista dos primos e \(A/j\) decresce na lista dos não primos, onde \(A=2t+1\) e \(T(t)\) é o valor comum.

## As diferenças exatas

Para uma soma \(W\) de \(n\) termos seguida pelo termo \(b\), a diferença entre os dois quocientes quadrados tem numerador

\[
 n^2(8(W+b)+1)-(n+1)^2(8W+1)
 =8n(nb-2W)-8W-2n-1
\]

sobre o denominador positivo \(n^2(n+1)^2\). Ponha \(S(x)=x\pi(x)-2P(x)\). A desigualdade de Mandl dá \(S(p_i)\ge0\) para \(i\ge9\). [Axler, equação (1.7) e referência à prova de Dusart](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

No caso primo, sejam \(p=p_i\) e \(b=p_{i+1}\). Tem-se \(i b-2P(p)=S(b)+b\ge b\) para \(i\ge8\). Portanto o numerador é no mínimo \(8(i b-P(p))-2i-1>0\), pois cada primo anterior é pelo menos uma unidade menor que \(b\). Para \(i=1,\ldots,7\) os numeradores exatos são

\[
                   -27,\ -45,\ -63,\ 175,\ 125,\ 619,\ 473.
\]

No caso não primo, sejam \(B=b_j\), \(i=\pi(B)\), e \(b=b_{j+1}\). A identidade \(2C(B)=Bj+B+S(B)\) segue de \(j=B-i\). Se \(B\ge4\), há dois casos, pois \(B+1\) ou \(B+2\) é par e não primo.

* Se \(b=B+1\), então \(j b-2C(B)=-i-S(B)<0\) para \(B\ge23\). Com efeito, se \(p_i\le B\) é o último primo, \(S(B)=S(p_i)+i(B-p_i)\ge0\) por Mandl.
* Se \(b=B+2\), \(q=B+1\) é primo e \(S(B)=S(q)+B+1-i\). Assim \(j b-2C(B)=-i-1-S(q)<0\) quando \(q\ge23\), por Mandl no índice de \(q\).

Nos dois casos o numerador é negativo. Para os demais valores basta verificar as diferenças iniciais, inclusive \(B=22\):

| \(B\) | 1 | 4 | 6 | 8 | 9 | 10 | 12 | 14 | 15 | 16 | 18 | 20 | 21 | 22 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Numerador | 5 | −13 | −47 | −225 | −475 | −509 | −527 | −1041 | −1659 | −1581 | −1455 | −2433 | −3547 | −3229 |

Os dois índices aumentam estritamente ao longo dos encontros \(P=C\), pois ambas as somas são estritamente crescentes em seus índices próprios. A identidade \(j/i=U_i/V_j\) no encontro dá o sinal reivindicado. Os encontros em 5 e 28 têm ambos \(j/i=1\), de modo que o limite inferior de índices importa.

## Faixa explícita no intervalo posterior a 45,50025 trilhões

Use \(B_0=45\,500\,250\,000\,000\) e \(B=b_j\ge B_0\). Escreva \(L=\log B\), \(s=1/L\), \(\Pi=\pi(B)/B\) e \(D=2P(B)/B^2\). Os limites de Axler para a contagem e para a soma de primos dão

\[
\begin{aligned}
a_-&=s+s^2+2s^3<\Pi<a_+=s+s^2+\tfrac{23}{10}s^3,\\
d_-&=s+\tfrac12s^2+\tfrac12s^3+\tfrac3{10}s^4
 <D<
 d_+=s+\tfrac12s^2+\tfrac12s^3+\tfrac{53}{40}s^4.
\end{aligned}
\]

Em particular \(S(B)>B^2/(2L^2)\) pela diferença \(\Pi-D>\tfrac12s^2+\tfrac32s^3-\tfrac{53}{40}s^4>\tfrac12s^2\). Os mesmos limites valem para \(x\ge B_0\), com \(B\) substituído por \(x\). [Axler, Proposição 3.11 e Corolário 3.7 para \(\pi\)](https://arxiv.org/pdf/1703.08032) · [Axler, Teoremas 1.1 e 1.2 para \(P\)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

A faixa efetiva mais estreita é

\[
             L-\frac94-\frac2L
          <\frac1{V_j-2}
          <L-\frac94-\frac1L.                                    \tag{1}
\]

De fato \(V_j=2\sqrt{(1+1/(2B))^2-D}/(1-\Pi)\). Para \(L\ge31\), o termo \(B^{-1}+1/(4B^2)\) é menor que \(s^5\), usando \(e^L>L^{12}/12!\) e \(31^7>2\cdot12!\). Assim \(V_j\) fica estritamente entre \(2\sqrt{1-d_+}/(1-a_-)\) e \(2\sqrt{1-d_-+s^5}/(1-a_+)\).

Para conferir os sinais na comparação, ponha \(E_c=1-\tfrac94s-cs^2\). Depois de quadrar quantidades positivas, a desigualdade superior \(V_j<2+s/E_2\) segue da positividade de
\[
 (2E_2+s)^2(1-a_+)^2-4 E_2^2(1-d_-+s^5).
\]
A inferior \(V_j>2+s/E_1\) segue da positividade de
\[
 4E_1^2(1-d_+)-(2E_1+s)^2(1-a_-)^2.
\]
Divida cada polinômio por \(s^3\), descarte os termos positivos de grau maior que zero e substitua \(s\le 1/31\) nos termos negativos. Os limites inferiores racionais são
\[
\begin{aligned}
 &\frac7{20}-\frac{3341}{40\cdot31^2}-\frac{21553}{200\cdot31^3}>\frac14,\\
 &\frac54-\frac{1447}{40\cdot31}-\frac{977}{20\cdot31^4}
       -\frac{983}{10\cdot31^5}-\frac{72}{31^6}-\frac{16}{31^7}
       >\frac2{25}.
\end{aligned}
\]
Esses sinais dão (1). Para certificar \(\log B_0>31.44\), escreva \(B_0=2^{45} u\) com \(1<u<2\). Em \(\log 2\) e \(\log u\) use as primeiras oito parcelas positivas da série \(2\sum_{\ell\ge0} z^{2\ell+1}/(2\ell+1)\), \(z=(v-1)/(v+1)\) para \(v=2,u\). A soma racional para \(45\log 2+\log u\) excede \(786/25\).

Os mesmos dados dão margens quantitativas nas diferenças. Para \(B\ge B_0\), \(S(B)>2B\) pois \(e^L>L^3/6>4L^2\). No caso não primo, \(j b-2C(B)\le B-S(B)<-S(B)/2\) e \(j+1\le2j\). Segue \(V_j^2-V_{j+1}^2>S(B)/j^3\ge1/(2BL^2)\), e portanto \(V_j-V_{j+1}>1/(12BL^2)\), já que (1) dá \(V_j+V_{j+1}<6\). No caso primo \(p_i\ge B_0\), \(i p_{i+1}-2P(p_i)\ge S(p_i)\). Com \(P(p_i)\le i p_i/2\), \(S(p_i)>2p_i\) e \(i<2p_i/\log p_i\), o numerador é maior que \(4iS(p_i)\). Resulta \(U_{i+1}^2-U_i^2>(\log p_i)/(16p_i)\).

## Busca por denominador reduzido

Em \(T(t)=C(B)\) escreva \(A/j=(2m+k)/m\) em forma reduzida. Então \(k>0\), \(k\) é ímpar e \(\gcd(k,2m)=1\), pois \(A=2t+1\) é ímpar e o divisor comum retirado também é ímpar. Por (1),
\[
 \frac mk>31.44-\frac94-\frac2{31.44}>\frac{233}8 .
\]
Assim \(m\ge30\) para \(k=1\), e \(m\ge88\) para \(k=3\). Para \(m\le87\) só se precisa considerar \(k=1\). Mais precisamente, se \(q=m/k\) e \(z=q+9/4\), os únicos candidatos a \(B\) satisfazem
\[
 \frac{z+\sqrt{z^2+4}}2<\log B<\frac{z+\sqrt{z^2+8}}2 ,
\]
pois (1) equivale a \(1/L<L-z<2/L\). Isso dá um intervalo finito para cada fração, com largura logarítmica \(O(1/q)\). Para \(m\le M\) o teto comum é menor que \(e^{M+3}\).

Para testar uma fração, avalie exatamente
\[
  m^2(8C(B)+1)-(2m+k)^2\bigl(B-\pi(B)\bigr)^2.
\]
Seu sinal é o de \(V_j-(2m+k)/m\). A busca binária em \(B\) usa o primeiro inteiro em que o sinal deixa de ser positivo, entre limites arredondados para fora da faixa anterior e respeitando \(B\ge B_0\). Nos primos, \(C\) e \(B-\pi(B)\) permanecem constantes. Um zero aparece pela primeira vez em um não primo, exceto se o intervalo começar no meio de um patamar, caso em que se verifica também o extremo válido do patamar. Como a raiz quadrada de um inteiro que é racional é inteira, um zero já força \(m\mid j\) e uma soma triangular. Se o sinal passou diretamente a negativo, a fração está excluída em toda a cauda. A busca usa um oráculo exato para \(\pi\) e \(P\), com \(O(\log B_{\max})\) avaliações por fração. Seu custo depende da altura dos argumentos do oráculo.

Quando há um zero inferior, teste a condição superior em separado buscando o primeiro \(p\) com \(P(p)\ge C(B)\) e comparando os valores. Para \(B\ge B_0\) pode-se começar com \(B\le p\le B^2\), pelas mesmas cotas explícitas de Axler e \(C(B)<T(B)<B^2\). Em uma faixa multiplicativa fixa de \(B\), (1) limita os numeradores para cada \(m\) a \(O(1+m/(\log B)^2)\), de modo que a monotonicidade limita o número de coincidências inferiores com \(m\le M\) nessa faixa a \(O(M+M^2/(\log B)^2)\).

Há uma busca análoga para uma razão prescrita \(j/i=a/b\) em forma reduzida nos encontros \(P=C\). Use \(i=b g,j=a g\). A expressão \(U_{bg}-(a/b)V_{ag}\) é estritamente crescente quando \(bg\ge4,ag\ge2\), e o sinal é o de \(P(p_{bg})-C(b_{ag})\), que se compara exatamente. Por isso o teste tem no máximo um candidato para cada razão. Para obter um limite superior explícito acima do fronte, \(U_i^2>\log p_i\) e \(V_j<3\) pelas cotas de Axler, de modo que um encontro com \(j/i=a/b\) requer \(\log p_i<9(a/b)^2\). A triangularidade do valor comum é uma condição adicional neste teste.

Essas buscas excluem famílias finitas de direções quando o oráculo confirma os sinais. A monotonicidade sozinha permite um encontro isolado em uma direção ainda não testada.
