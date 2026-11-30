# Fatores primos que crescem com a altura nos três ramos

Num encontro acima da fronteira finita, escreva \(Y=T(t)=C(B)=P(p)\), \(U=P(B)\), \(M=Y-28\), \(A=U-17\). Considere um inteiro \(k\ge1\) com \(|M-kA|\le k\). A [classificação e a verificação da transição](JanelaDesde28.md) dão \(k\ge607\). Ponha \(n=4k+2,\ h=B-t,\ J=B+t+1\). Na tabela, \(s=M-kA\), \((a,b)\) é a semente reduzida da recorrência e \(V\) é a massa à qual se aplicam os divisores primos.

| \(s\) | \((a,b)\) | \(t_0,B_0\) | \(V\) |
|---|---|---|---|
| \(0\) | \(2,17\) | \(7,9\) | \(U-17\) |
| \(108\) | \(1,34\) | \(16,17\) | \(U-17\) |
| \(125-k\) | \(1,36\) | \(17,18\) | \(U-18\) |

**\(V\) tem ao menos quatro divisores primos distintos. Dois deles são pelo menos**
\[
                  \frac{\log B-\log36}{2\log(4k+2)}-1 .
\]
Em particular, esse limite é assintótico a \(\log B/(2\log\log B)\). O primeiro desses dois primos satisfaz a cota com o denominador \(\log(4k+2)\) no lugar do dobro. Os resultados são uniformes nos três ramos. Para qualquer conjunto fixo de primos, basta então uma busca finita para tratar os encontros desses ramos em que \(V\) só tem fatores no conjunto.

Escreva \(X_0=a,\ X_1=b,\ X_{j+1}=nX_j-X_{j-1}\) para \(j\in\mathbb Z\). Temos \(\{h,J\}=\{X_i,X_{i+1}\}\) para algum \(i\). Em ambos os sentidos \(B\le36 n^{|i|}\), por indução na recorrência. No sentido direto \(X_{i+1}\le b n^i\); no reverso \(X_{-r}\le a n^r\) para \(r\ge1\). A janela de altura dá \(L=\log B>n/4\). Para \(n\ge2430\), \(n/4>\log36+76\log n\). A diferença cresce, e a comparação na ponta segue de \(\log 36<4,\ \log2430<7.9,\ 4+76(7.9)<2430/4\). Portanto \(|i|>76\).

Para \(F_0=0,F_1=1,F_{j+1}=nF_j-F_{j-1}\), vale \(X_i=bF_i-aF_{i-1}\). Defina \(R_i=bX_{i+1}-aX_i\). Como \(F_i^2-F_{i-1}F_{i+1}=1\),
\[
             2V=X_iX_{i+1}-ab=F_i R_i,\qquad
             \gcd(F_i,R_i)\mid b^2-a^2 .
\]
Todos os primos nesse último inteiro são no máximo 37. Em todas as sementes, \(R_i\) e \(F_i\) têm paridades opostas, pois \(n\) é par, \(a,b\) têm paridades opostas e \(F_i\equiv i\bmod 2\). Chame os fatores positivos após a divisão por 2 do fator par de \(F^*,R^*\).

Em cada linha \(T(t)-T(t_0)=kV\) e \(T(B)-T(B_0)=(k+1)V\). Na fatoração de suas duplas diferenças, os dois fatores em cada par distam \(2t_0+1=b-a\) e \(2B_0+1=b+a\), respectivamente. Esses dois inteiros são coprimos e livres de quadrados em todas as linhas. Para \(\ell^e\mid V\) com \(\ell\) ímpar fora de \((b-a)(b+a)\), em cada par algum fator recebe a potência completa. A diferença desses fatores é um de \(h\pm a,h\pm b\). Quando \(\ell\) divide uma das duas distâncias, perde-se no máximo uma potência no par correspondente e nenhuma no outro, pois ambas as distâncias são livres de quadrados e coprimas. Para \(\ell=2\) os pares têm paridades opostas e não há perda. Logo \(\ell^e\le37(h+36)\). Aqui \(h>36\) pela cota \(h=2U/J>B/(2L)\) em altura aberta.

Na órbita direta, \(|R_i|/2=(bJ-ah)/2\), e na reversa \(|R_i|/2=(aJ-bh)/2\) nessa altura. A razão \(J/h\) excede \(n/2\) nos dois casos: no primeiro passo longe da semente ela é \(n-a/b\) ou \(n-b/a\), e dali em diante a transformação é \(z\mapsto n-1/z\). Portanto \(R^*\ge |R_i|/2>37(h+36)\). Consequentemente \(R^*\) possui pelo menos dois primos distintos.

Finalmente, ponha \(r=|i|\). Para \(r\) par, o teorema de Bilu, Hanrot e Voutier fornece divisores primitivos distintos em \(F_r\) e \(F_{r/2}\), ambos divisores de \(F_r\). Para \(r=2v+1\) ímpar, \(F_r=(F_{v+1}+F_v)(F_{v+1}-F_v)\). Os dois fatores são ímpares e coprimos. São os termos de índice \(r\) dos pares de Lehmer \((\sqrt\alpha,\sqrt{\alpha^{-1}})\) e \((\sqrt\alpha,-\sqrt{\alpha^{-1}})\), com \(\alpha=(n+\sqrt{n^2-4})/2\). Cada termo tem um primo primitivo. Esses pares têm produto \(\pm1\), quadrado da soma \(n\pm2\) e quociente que não é raiz da unidade. Em todos os casos, um primo primitivo \(\ell\) de índice \(j\) satisfaz \(j\mid\ell-1\) ou \(j\mid\ell+1\): a razão das raízes é de ordem \(j\) e pertence ao grupo multiplicativo do corpo residual primo ou ao subgrupo de norma um do seu corpo quadrático. Para os pares de Lehmer a razão é \(\pm\alpha\); para Lucas, \(\alpha^2\). O divisor primitivo está fora de \(2(n^2-4)\). Como \(r/2>38\), os dois primos encontrados são maiores que 37 e não dividem \(R^*\). Isso dá as cotas enunciadas e os quatro primos. [Demonstração detalhada para a primeira semente](../blocos-desde-28/BlocoPrimoInferior.md) · [Bilu, Hanrot e Voutier, teorema 1.4](https://doi.org/10.1515/crll.2001.080).
