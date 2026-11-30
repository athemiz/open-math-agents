# Busca da exceção 31 pelos fatores dos centros

Na exceção \(V_0=31\), ponha \(P=(B-t)/g\), \(Q=(B+t+1)/g\), \(r=(v-u)/2\), \(s=(v+u)/2\), com as definições de [Suporte do divisor comum](SuporteDoDivisorComum.md). Os pares são coprimos e satisfazem

\[
 PQ=62D,\qquad rs=62g^2,\qquad rQ-sP=\pm16,\qquad 2B+1=g(P+Q).
\]

A combinação da faixa analítica e da equação de Pell exclui todos os \(P\le10^6\). Para dar a escala de uma busca maior, a contagem por congruências até \(P=46\,346\,398\) dá \(7\,968\,562\) pares modulares nos quatro valores de \(c\), antes da coprimalidade. Até \(P=462\,000\,000\), a mesma contagem dá \(791\,829\,883\). Essas duas contagens foram obtidas somando comprimentos de progressões. A equação de Pell foi testada apenas até \(P=10^6\).

## Progressões dos fatores \(P,Q\)

Use a [faixa analítica original](NormaExcepcional31.md), que dá \(65.449323814751<\log B<65.449324280044\). A faixa correspondente já certificada para \(\lambda=Q/P\) é

\[
 257.77777468960<\lambda<257.77777652965<2320/9 .
\]

Escreva \(c=2^e31^f\in\{1,2,31,62\}\), \(r=ca_0^2\), \(s=(62/c)b_0^2\), \(g=a_0b_0\). O determinante fixa os fatores de 2 e a posição do 31. Com \(C_P=2^e31^{1-f}\), \(C_Q=62/C_P\), temos \(P=C_P u,\ Q=C_Q v\), com \(u,v\) ímpares. De \(D=uv\equiv1\bmod8\) segue \(v\equiv u\bmod8\), pois \(u^2\equiv1\bmod8\).

Para \(j=2320P-9Q\), ponha

\[
 \delta_1=2320-9(257.77777652965),\qquad
 \delta_2=2320-9(257.77777468960).
\]

São positivos e \(\delta_1P<j<\delta_2P\). Dado \(j\), a congruência necessária e suficiente para que \(Q\) tenha a forma acima, com \(u\) ímpar, é

\[
 (2320C_P-9C_Q)u\equiv j\pmod {72 C_Q}.
\]

Substituir \(u=2n+1\) dá uma só progressão para \(n\) quando a congruência é solúvel. Para um teto \(X\), só entram \(1\le j<\delta_2 X\). Corta-se a progressão por \(j/(\delta_2 C_P)<u<j/(\delta_1 C_P)\) e \(u\le X/C_P\). Isso permite contar blocos inteiros por divisão. No piloto até \(10^6\), os quatro totais modulares são \(931,929,930,930\), dos quais \(739,748,739,756\) são pares coprimos.

## Convergentes e janela de \(B\)

Para cada par coprimo \(P,Q\) e cada \(c\) permitido, ponha

\[
 \alpha=\sqrt{\frac{cQ}{(62/c)P}}=\frac cP\sqrt D .
\]

O determinante obriga

\[
 \left|\alpha-\frac{b_0}{a_0}\right|
 =\frac{16}{(62/c)P a_0^2(\alpha+b_0/a_0)}
 <\frac{1}{2a_0^2}.
\]

O último passo usa \(P\ge35980\) e \(\alpha>2c\). Como \(a_0,b_0\) são coprimos, o critério de Legendre inclui \(b_0/a_0\) entre os convergentes de \(\alpha\). O caso racional já foi excluído, pois \(D\) não pode ser quadrado.

Para calcular a fração contínua com inteiros, use \(N=31^2D\), com denominador inicial \(q=31^{2(1-f)}u\) e deslocamento inicial \(h=0\). Então \(\alpha=(\sqrt N+h)/q\) e \(q\mid N\). Em cada etapa o quociente inteiro é \(k=\lfloor(\lfloor\sqrt N\rfloor+h)/q\rfloor\). O próximo deslocamento é \(h'=kq-h\) e o próximo denominador é \(q'=(N-h'^2)/q\). O piloto para no primeiro convergente com denominador acima do limite que decorre de

\[
 a_0^2=\frac{2B+1}{(P+Q)(b_0/a_0)}.
\]

O verificador usa a faixa de \(b_0/a_0\) dada pela faixa original de \(\rho\) e os extremos inteiros certificados \(2\,656\,318\,684\,147\cdot10^{16}<B<2\,656\,319\,920\,115\cdot10^{16}\). Testa ambos os sinais do determinante e exige \(\gcd(D,a_0b_0)=1\). Nenhum convergente passou no piloto.

Se for útil testar uma faixa maior, cada par \(P,Q\) dá uma janela própria muito mais curta. A identidade exata é

\[
 Z(B)=\frac{(P+Q)^2}{4PQ}-\frac1{8U}.
\]

Na faixa de \(\log B\), a correção \(1/(8U)<10^{-50}\) e o erro entre \(Z(B)\) e o modelo \(Z_0(\log B)\) é menor que \(2.65\cdot10^{-9}\). Como \(Z_0'>0.999\), a janela local de \(\log B\) tem largura menor que \(5.31\cdot10^{-9}\). Além disso,

\[
 \left|\frac{(b_0/a_0)^2}{\alpha^2}-1\right|=\frac{16}{rQ}<2\cdot10^{-26}.
\]

Isso segue de \(r/g=\sqrt{62/(s/r)}>0.49\), \(Q/(P+Q)>257/258\) e \(B>10^{27}\). Portanto a janela local de \(a_0\) tem razão entre extremos menor que \(1+2.66\cdot10^{-9}\). Ela contém no máximo dois convergentes, pois \(q_{i+2}>2q_i\) depois dos denominadores unitários. No máximo um pode satisfazer o determinante. Se dois o satisfizessem, a distância entre as frações distintas seria pelo menos \(1/(a_1a_2)\), enquanto a fórmula do erro dá menos que \(\big(a_1^{-2}+a_2^{-2}\big)/P\).

## Custo de combinar com a busca pelo menor fator quadrado

As faixas certificadas dão

\[
 P a_0^2=\frac{2B+1}{(1+Q/P)(b_0/a_0)}
  <\frac{1.007\cdot10^{26}}{c}.
\]

Logo, se um ramo testa \(a_0\le A_c\), o outro precisa testar apenas \(P<1.007\cdot10^{26}/(c(A_c+1)^2)\). Um teto \(A_c=10^6\) deixaria tetos de \(P\) da ordem de \(10^{12}\) a \(10^{14}\). Um corte \(P=462\,000\,000\), por exemplo, exigiria testar \(a_0\) até cerca de \(4.67\cdot10^8/\sqrt c\) no outro ramo. As contagens acima incluem apenas os pares modulares anteriores ao teste de Pell. Uma cobertura completa ainda depende de tornar os dois ramos viáveis.

~~~sh
python -B check_small_centers.py 1000000 --pilot
python -B check_small_centers.py 46346398
python -B check_small_centers.py 462000000
~~~

[Verificador e contador](check_small_centers.py)
