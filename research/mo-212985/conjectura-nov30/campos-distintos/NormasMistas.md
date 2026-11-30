# Normas mistas nos campos dos vizinhos

Seja \(p\) o primo terminal de um possível encontro, \(q\) o sucessor primo, \(U=P(B)\) e \(S=P(p)\). Os dois centros pretendidos são \(2t+1\) e \(2B+1\). Escolha \(x\) entre os dois centros para o prefixo anterior e \(y\) entre os dois para o posterior. As escolhas podem ser iguais ou distintas. Use \(U_x=0\) quando \(x=2t+1\) e \(U_x=U\) quando \(x=2B+1\), e analogamente para \(U_y\). Defina

\[
 A=8(S-p+U_x)+1,\quad C=8(S+q+U_y)+1,\quad D=AC,\qquad
 \widehat A=x^2-8p,\quad \widehat C=y^2+8q .
\]

Aqui \(A,C\) vêm dos prefixos genuínos e \(\widehat A,\widehat C\) dos índices do candidato. Suponha \(D\) não quadrado e \(\widehat A,\widehat C>0\). Seja \(K=\mathbb Q(\sqrt D)\).

**Num encontro exato, para todo inteiro \(k\),**

\[
 H(k)=(p k^2+q)^2+\frac{k}{2}(kx+y)(p k y-qx)
 \tag{1}
\]

**é uma norma racional de \(K\)**. Se \(\ell\) é um primo ímpar inerte em \(K\) e aparece com valoração ímpar em \(H(k)\), a forma exclui o candidato. O teste atravessa o passo antecessor e o sucessor, e não exige que as classes quadráticas coincidam. No controle real \(B=564\), funciona mesmo quando os dois campos do par têm geradores inteiros das normas exigidas separadamente.

## Identidade no campo quadrático do produto

Se o encontro é exato, \(A=\widehat A,\ C=\widehat C\). No compositum dos campos dos dois vizinhos, os elementos

\[
 \alpha_-=(x+\sqrt A)/2,\qquad \alpha_+=(y+\sqrt C)/2
\]

têm as normas \(2p,-2q\). Quando os campos são distintos e quadráticos, a norma relativa para \(K\) da soma \(k\alpha_-+\alpha_+\) é

\[
 \rho(k)=2(pk^2-q)+\frac{k}{2}(xy-\sqrt D).
\]

De qualquer forma, o mesmo elemento explicitamente dado pertence a \(K\). Desenvolver sua norma quadrática com \(D=(x^2-8p)(y^2+8q)\) dá \(N_{K/\mathbb Q}(\rho(k))=4H(k)\). Portanto \(H(k)=N_{K/\mathbb Q}(\rho(k)/2)\), inclusive quando a soma tem norma zero. Num primo ímpar inerte, a norma de um elemento não nulo tem valoração par, pois o grau residual é 2. [Condições separadas para as duas normas](../classe-biquadratica/CriterioCubico.md)

Para \(x=y=z,\ k=1\), a norma prevista reduz a

\[
             (p+q)^2-(q-p)z^2.
\]

Se esse inteiro vale zero e \(K\) é quadrático, o encontro também é impossível. De fato, \(\rho(1)\ne0\) porque seu coeficiente de \(\sqrt D\) é não nulo. Para o par cruzado \(x=2t+1,\ y=2B+1\), o peso \(k=1\) dá \((p+q)^2+(B+t+1)(p y-qx)\) e o peso \(k=-1\) dá \((p+q)^2+(B-t)(p y+qx)\).

## Quando um primo inerte auxiliar é garantido

Escreva \([n]\) para a classe de \(n\) em \(\mathbb Q^\times/\mathbb Q^{\times2}\). Fora dos primos divisores de

\[
                    2pqD\,\widehat A\,\widehat C\,(q x^2+p y^2),
\]

existe um primo inerte que obstrui algum peso se e somente se

\[
                       [D]\notin\langle[\widehat A],[\widehat C]\rangle .
 \tag{2}
\]

Se (2) vale, a extensão multiquadrática dos três radicais tem um automorfismo que fixa as duas raízes previstas e troca o sinal de \(\sqrt D\). Os primos desse Frobenius têm densidade pelo menos \(1/8\). Eles tornam \(\widehat A,\widehat C\) quadrados não nulos no corpo residual e são inertes em \(K\). [Reciprocidade e densidade de Chebotarev](https://www.jmilne.org/math/CourseNotes/cft.html)

Para um desses primos \(\ell\), sejam \(a_\pm=(x\pm\sqrt{\widehat A})/2\) e \(c_\pm=(y\pm\sqrt{\widehat C})/2\) em \(\mathbb F_\ell\). O polinômio \(4H(k)\) é o produto dos quatro fatores \(ka_\epsilon+c_\delta\). As quatro razões \(-c_\delta/a_\epsilon\) são distintas. Uma igualdade com troca de apenas um sinal é impossível, pois \(a_+a_-=2p,\ c_+c_-=-2q\) e os radicais são não nulos. Uma igualdade com troca dos dois sinais exigiria \(x^2\widehat C=y^2\widehat A\), excluída por \(x^2\widehat C-y^2\widehat A=8(q x^2+p y^2)\). Escolha uma raiz e levante \(k\) de modo que a valoração de \(H(k)\) seja exatamente 1. Entre as \(\ell\) classes de levantamento módulo \(\ell^2\), só uma faria a valoração aumentar. Isso produz o impedimento de norma.

Reciprocamente, se um peso tem \(H(k)\equiv0\bmod\ell\), uma dessas quatro razões pertence a \(\mathbb F_\ell\). A fatoração agora pode ser lida em \(\mathbb F_{\ell^2}\). Se algum radical previsto não é quadrado, Frobenius troca pelo menos um sinal da razão e muda seu valor pela distinção acima. Logo ambos os radicais previstos são quadrados módulo \(\ell\). Se \([D]\) pertencesse ao espaço por eles gerado, \(\ell\) também se decomporia em \(K\). O critério caracteriza os impedimentos inertes fora da lista finita. Ainda podem existir outros impedimentos quando (2) falha.

## Quando todos os quatro pares passam o critério genérico

Parta agora de um encontro inferior genuíno \(Y=T(t)=C(B)\). As quatro entradas previstas e as quatro observadas formam retângulos com diferenças \(8U\) entre centros e \(8N\), \(N=p+q\), entre passos. Da previsão para a observação, cada entrada muda pelo mesmo \(8E\), com \(E=P(p)-Y\).

Suponha independentes as quatro classes previstas \(a_0,a_1\) nos antecessores e \(c_0,c_1\) nos sucessores. Use notação aditiva para as classes e chame \(A_i,C_j\) as observadas. Se (2) falha nos quatro pares, escreva

\[
              A_i+C_j=\lambda_{ij}a_i+\mu_{ij}c_j,
              \qquad \lambda_{ij},\mu_{ij}\in\mathbb F_2 .
\]

Ao somar as quatro equações, a independência força \(\lambda_{i0}=\lambda_{i1}=\lambda_i\) e \(\mu_{0j}=\mu_{1j}=\mu_j\). Assim existe uma única classe \(\tau\) com

\[
              A_i=\tau+\lambda_i a_i,\qquad C_j=\tau+\mu_j c_j .
\]

Todo primo de \(\tau\) divide \(UN\). Para provar isso, tome uma base ímpar \(\ell\nmid UN\) e suponha que sua valoração na classe \(\tau\) seja ímpar. Ela pode dividir no máximo duas entradas previstas, e nesse caso estão numa diagonal, pois as diferenças nas arestas são \(8U,8N\). Se ela não ocorre com valuação ímpar nas duas entradas previstas efetivamente usadas, então divide pelo menos três entradas observadas, o que forçaria \(\ell\mid U,N\). Na única outra possibilidade, divide as duas entradas previstas de uma diagonal e as duas observadas da diagonal oposta. As duas diferenças diagonais impõem \(\ell\mid U+N,U-N\), também impossível. A base 2 não ocorre, pois as entradas são ímpares.

Em particular, se \(\gcd(U,N)\) é potência de 2 e o produto dos quatro radicandos previstos é coprimo com \(UN\), então \(\tau=0\). De fato, qualquer base ímpar de \(\tau\) ficaria ausente das quatro previsões e dividiria as quatro entradas observadas, logo dividiria \(\gcd(U,N)\). Se as quatro entradas observadas são não quadrados, segue \(\lambda_i=\mu_j=1\) e cada entrada observada tem a respectiva classe prevista.

Na faixa em aberto \(L=\log B>31.4\), basta então que **uma** parte livre de quadrados prevista seja pelo menos \(1.16L\) para obter \(E=0\). Se \(E>0\), uma entrada prevista \(d v^2\) e sua observada \(d w^2\) teriam \(w\ge v+2\), pois \(v,w\) são ímpares. Portanto \(8E=d(w^2-v^2)>4\sqrt{d(dv^2)}\). Como \(dv^2>(1.95B)^2\), \(E<p\) e \(p<1.05B\sqrt L\), seria necessário \(d<4(1.05/1.95)^2L<1.16L\) em todas as quatro entradas. Assim, sob as hipóteses de independência e coprimalidade desta seção, os impedimentos genéricos de norma decidem exatamente a presença de excesso. [Cotas de altura do cruzamento canônico](../divisores-nos-centros/DoisDivisoresNaTravessia.md)

## Um controle em que as normas separadas existem

No cruzamento \(P(1327)=T(516)=133386\), o corte canônico não primo é \(B=564\), com \(U=25800\) e sucessor \(q=1361\). Use \(x=1033,\ y=1129\), isto é, o antecessor superior e o sucessor inferior. Os radicandos observados são \(A=1056473\) e \(C=1284377\). No primeiro campo, \((1033+\sqrt A)/2\) já é um gerador de norma \(2654\). No segundo, o gerador inteiro

\[
 \frac{20173486306595082390694345+
       17800602325345736609887\sqrt C}{2}
\]

tem norma \(-2722\). Este é um dos ideais que admitem a norma livre no certificado de órbitas. [Geradores e órbitas no sucessor](../ordens-dos-vizinhos/OrbitasDosCoeficientes.md)

No entanto, com \(k=-1\) a norma mista prevista é \(H(-1)=146621952=677\cdot216576\), e \(677\nmid216576\). Temos \(AC\equiv212\bmod677\), um não resíduo quadrático. O peso \(k=1\) dá outro impedimento, \(H(1)=106969214=1601\cdot66814\), com \(AC\equiv319\bmod1601\) também não resíduo. Assim a norma mista fornece uma condição mesmo depois das duas normas integrais livres do par escolhido.

O verificador recompõe esse controle por divisão experimental até \(1361\) e confere os dois geradores. Para os outros controles, usa os prefixos e sucessores arquivados. São 29 cortes genuínos distintos entre os catálogos inferior e superior, com \(28\) contado uma vez. Os pesos \(k=\pm1\) detectam 26 dos 28 falsos com primos até 10.000. Procurar um peso a partir da condição (2) dá uma testemunha com \(\ell\le269\) para cada um dos 28 falsos. O encontro \(28\) passa. [Verificador](check_cross_norms.py) · [Catálogo inferior](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Catálogo superior](../../upper-level-audit/results.json)

~~~sh
python -B check_cross_norms.py
~~~

Resta provar uma obstrução para todo possível segundo encontro. A condição (2) pode ser decidida para um candidato individual, mas sua verificação nos controles não implica sua ocorrência em toda altura.
