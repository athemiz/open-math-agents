# Fatores do complemento quando o índice tem uma parte diádica grande

Escreva \(Y=T(t)=P(p)\), onde \(T(t)=t(t+1)/2\), \(p\) é primo e \(P\) soma os primos. Ponha \(V=C(p)=T(p)-P(p)\). Num encontro triplo, seja também \(Y=C(B)\), com \(B\) o último não primo, e \(U=P(B)\). Use \(m_t=t+\mathbf1_{t\ {\rm ímpar}}=2^a m\), com \(m\) ímpar. Assim \(v_2(Y)=a-1\). Se \(\varepsilon=1\) para \(t\) ímpar e \(\varepsilon=-1\) para \(t\) par, então

\[
 D=p-t,\qquad E=p+t+1,\qquad DE=2V,\qquad E-D=2m_t-\varepsilon .
\]

Denote por \(n_{S'}\) a parte de \(n\) que resta após remover todas as potências de primos de \(S\). Há três restrições sobre o complemento \(V\).

- Se os fatores primos de \(m_t\) pertencem a um conjunto fixo \(S\) que contém 2, então, para todo \(\delta>0\), \(V_{S'}>E^{1-\delta}\) em toda altura suficientemente grande. Em particular \(\liminf \log V_{S'}/\log V\ge1/2\) ao longo dessa família, e o maior fator primo de \(V\) tende ao infinito.
- Se a parte ímpar de \(Y\) é potência de um único primo \(q\), então, em qualquer triplo, \(q\nmid U\). Se \(q\mid V\), temos \(p+1=kq\), \(v_q(V)=1\) e \(v_2(V)=v_2(k)-1=O(\log a)\). O complemento possui algum outro primo ímpar. Abaixo obtemos uma cota mais forte para sua parte fora dos \(q\) e dos primos de \(k+\varepsilon\).
- Fixe \(A,H\ge0\). Se \(m\le a^A\) e \(v_2(V)\ge a-1-\lfloor H\log_2 a\rfloor\), então a parte de \(V\) fora dos primos pequenos é grande efetivamente. Essa conclusão vale sem supor que a parte ímpar de \(Y\) tenha apenas um primo.

Nas duas últimas famílias, para \(0<c<1\) fixo, podemos retirar todos os primos até

\[
 y=c\,\frac{\log a\,\log\log a}{\log\log\log a}
\]

além dos fatores do multiplicador pequeno identificado abaixo. Se \(K\) é o cofator restante, então \(\log K\ge a^{1-c-o(1)}\). Sem retirar o intervalo adicional de primos, obtemos \(\log K\ge a^{1-o(1)}\). Assim há um primo de \(V\) acima de \(y\), fora da lista dos fatores retirados. Em particular, dentro de cada família o complemento não pode ter só fatores abaixo de \(y\) e os fatores expressamente retirados.

## Um conjunto fixo de primos sem hipótese sobre a valoração de \(V\)

Ponha \(R=2m_t\). O vetor \((D,E,R)\) é primitivo, pois \(E-D-R=-\varepsilon\). Use as quatro formas \(X_1,X_2,X_3,X_2-X_1-X_3\) no lugar real e nos lugares de \(S\). Cada escolha de três formas tem determinante de módulo um. A hipótese sobre \(m_t\) faz de \(R\) uma unidade de \(S\), e a quarta forma vale \(\pm1\). O produto dos valores absolutos nos lugares selecionados é \(D_{S'}E_{S'}=V_{S'}\). Para \(V_{S'}\le E^{1-\delta}\), o teorema de Schlickewei em dimensão três coloca os vetores em finitos subespaços racionais próprios. Aqui a norma máxima é \(E\) em toda altura suficientemente grande. [Teorema de Schlickewei, formulação de Evertse, Teorema 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1)

Como \(P(p)=T(t)\), o teorema dos números primos dá \(p/t\sim\sqrt{\log t}\). Logo \(E/D\to1\), \(R/D\to0\) e \(R\to\infty\). Um plano fixo \(\alpha D+\beta E+\gamma R=0\) que contivesse alturas ilimitadas exigiria \(\alpha+\beta=0\). A relação remanescente \((\beta+\gamma)R=\beta\varepsilon\) exigiria \(\beta+\gamma=0\) e depois \(\beta=0\). Portanto nenhum desses planos admite alturas ilimitadas, provando a primeira cota. Como \(E^2\sim 2V\), segue a proporção \(1/2\). A altura dessa primeira cota não é efetiva. O resultado usa apenas o prefixo primo triangular, inclusive quando \(B-t\) é grande. [Argumento anterior para o produto dos dois complementos normalizados](../suporte-dos-cortes/FixedPrimeSupport.md)

## Quando a parte ímpar de \(Y\) é uma potência de primo

Como \(t,t+1\) são coprimos, seu membro ímpar vale \(q^b\) e o par vale \(2^a\), salvo quando o membro par é uma potência de 2 vezes uma potência de \(q\) e o ímpar é 1. Esse último caso daria \(t=1\) e não produz prefixo primo. Se \(q^b+1=2^a\) e \(b>1\) é ímpar, a expansão fatora o lado esquerdo em \(q+1\) vezes um ímpar maior que 1. Se \(b\) é par, o lado esquerdo vale 2 módulo 8. Em \(q^b-1=2^a\), um divisor ímpar \(d>1\) de \(b\) produz novamente um fator ímpar maior que 1 pela soma geométrica. Para \(b>1\) potência de 2, os fatores \(q^{b/2}-1,q^{b/2}+1\) são duas potências de 2 à distância 2. São 2 e 4, e a única exceção é \((q,b,a)=(3,2,3)\). Ela dá \(T(8)=36\), entre os prefixos \(P(11)=28\) e \(P(13)=41\).

Logo, para um prefixo primo genuíno, \(b=1\), \(m=1\) e \(q=2^a-\varepsilon\). O primo \(q\) é \(t\) ou \(t+1\). Em qualquer segundo triplo \(h=B-t\) satisfaz \(h+1<t\), pelas cotas conhecidas no corte inferior. Um fator primo comum de \(U\) e \(Y\) teria de dividir \(h-1,h\) ou \(h+1\). Assim \(q\nmid U\). Em 28 a mesma conclusão vem de \(q=7\), \(U=17\). [Fatores comuns dos dois prefixos primos](../../excesso-zero-nov29/divisores-entre-somas/SharedPrimeFactors.md)

Se \(q\mid V\), então \(q\mid T(p)=Y+V\), logo \(q\mid p+1\), pois \(p>q\) é primo em todo segundo triplo. Escreva \(p+1=kq\). O inteiro \(k\) é par. Temos \(k\ge6\) por \(p>5B\) e \(q\le B\). Também \(k\le 3\sqrt a\). Para essa última cota, \(p^2<t(t+1)\log p\) pela cota inferior da soma de primos. A função \(x^2/\log x\) é crescente aqui e, no ponto \(t^2\), excede \(t(t+1)\). Logo \(p<t^2\), depois \(p<2t\sqrt{\log t}\le 2q\sqrt a\). As cotas se aplicam acima da fronteira do segundo triplo, que em particular dá \(a\ge10\). Assim \(k+1<q\) e \(v_2(k)<a\). [Cota inferior de \(p/B\)](../escala-do-complemento/README.md) · [Cota inferior para a soma de primos, Axler, Teorema 1.2](https://www.numdam.org/item/10.5802/jtnb.1081.pdf#page=3)

Separando o membro par \(F\) e o ímpar \(Q\) de \(\{D,E\}\), obtemos

\[
 Q=q(k+\varepsilon),\qquad
 F=q(k-\varepsilon)-1=2^a(k-\varepsilon)-\varepsilon k.
\]

Logo \(v_q(V)=1\) e \(v_2(V)=v_2(k)-1\). O fator \(k+\varepsilon>1\) é ímpar e menor que \(q\), então \(V\) tem outro primo ímpar. O encontro 28 tem \(q=7\nmid V=38\). Essas observações excluem em toda altura um triplo no qual as partes ímpares de \(Y\) e \(V\) são potências do mesmo único primo.

À razão \(F/[2^a(k-\varepsilon)]\) aplica-se o lema abaixo com \(r=a\), \(M=k-\varepsilon\) e \(A_0=k+\varepsilon\). A diferença em relação a um tem módulo não nulo e menor que \(2^{1-a}\). Tomando \(S\) como no lema e retirando ainda \(q\) de \(V\), o cofator é exatamente \(F_{S'}\), pois \(V=qA_0 F/2\), \(q\notin S\) em altura grande e \(q\nmid F\). Em particular, em toda altura suficientemente grande \(V\) tem um terceiro primo ímpar que não divide \(k+\varepsilon\).

## Quando ambos os valores superiores têm valorações altas

Se \(m\le a^A\) e \(v_2(V)\ge a-1-\lfloor H\log_2 a\rfloor\), tome \(r=a-\lfloor H\log_2 a\rfloor\), positivo em altura grande. Como \(Y+V=T(p)\), segue \(2^r\mid p+1\). Escreva \(p+1=2^r k\) e \(J=2^{a-r}m\). Então o fator ímpar e o fator par de \(2V\) são, respectivamente,

\[
                  F=2^r(k+\varepsilon J)-1,\qquad 2^r(k-\varepsilon J).
\]

Os multiplicadores são positivos e de tamanho polinomial em \(a\), pois \(p<2t\sqrt{\log t}\) e \(\log t=O_A(a)\). Aplique o lema com \(M=k+\varepsilon J\), \(A_0=k-\varepsilon J\). Aqui \(K=V_{S'}=F_{S'}\). Essas cotas são efetivas e não exigem que \(m_t\) seja exatamente uma potência de 2.

Em particular, se \(v_2(V)=v_2(Y)=a-1\), então \(V\) precisa ter pelo menos dois fatores primos ímpares distintos em toda altura suficientemente grande. Nessa igualdade de valorações, \(T(p)=Y+V\) é múltiplo de \(2^a\), logo, tomando \(r=a\), \(k\) é par. Como \(J=m\) é ímpar e \(p/t\to\infty\), o multiplicador \(k-\varepsilon J\) é ímpar e maior que 1. Um de seus fatores divide \(V\), e o lema exige outro fator ímpar fora desse multiplicador.

A valoração inferior também tem uma fórmula curta. Se \(0<h+\mathbf1_{B\ {\rm ímpar}}-\mathbf1_{t\ {\rm ímpar}}<2^a\), escreva \(d=h+\mathbf1_{B\ {\rm ímpar}}-\mathbf1_{t\ {\rm ímpar}}\). O membro par de \(\{B,B+1\}\) é \(m_t+d\), cuja valoração é \(v_2(d)<a\). Portanto \(v_2(U)=v_2(d)-1\), pois \(U=T(B)-Y\) e as valorações dos dois termos são diferentes. Esse caso sempre vale em altura grande quando \(m=1\), já que \(h=o(t)\). Para \(a\ge2\), o posto superior \(\pi(p)\) é ímpar. O número de primos em \((B,p]\) é ímpar exatamente quando \(d\equiv2\bmod4\), pois cada nova parcela prima é ímpar e a soma no intervalo é \(Y-U\).

## Lema uniforme para os cofatores efetivos

Sejam \(a\) um inteiro crescente, \(r=a+O(\log a)\), \(M,A_0\) inteiros positivos de tamanho no máximo \(a^C\) para algum \(C\) fixo, e \(F>0\) inteiro com

\[
                    0<|F/(2^r M)-1|\le 2^{1-r}.
\]

Fixe \(0\le c<1\). Remova os fatores primos de \(2A_0\) e, se \(c>0\), todos os primos até \(y=c\log a\,\log\log a/\log\log\log a\). Denote esse conjunto por \(S\) e ponha \(K=F_{S'}\). Então, para todo \(\eta>0\), \(\log K\ge a^{1-c-\eta}\) em altura suficientemente grande efetivamente. Basta provar o caso \(0<\eta<1-c\).

Escreva a razão como produto de \(2^{v_2(F)-r}\), dos \(\ell^{v_\ell(F)}\) para os ímpares de \(S\), e de \(K/M\). Os expoentes têm módulo menor que \(2a\) em altura grande, desde que \(\log F\le r\log2+O(\log a)\). A altura logarítmica do último fator e o módulo de seu logaritmo estão limitados por \(\max(\log K,C\log a)\). O limiar efetivo aqui depende também da constante que limita a diferença entre os expoentes r e a por um múltiplo de log a. Nos dois casos tratados acima, essa constante é dada pela própria definição de r. A cota de Matveev para \(n\) bases racionais positivas é \(1.4\,30^{n+3}n^{4.5}(1+\log(n\,2a))\) vezes o produto das alturas majoradas. Escolha altura 1 para 2, \(\log\ell\) para os demais primos, e \(\max(1,\log K,C\log a)\) para a razão residual. Pode-se omitir qualquer base trivial ou expoente nulo. [Matveev, formulação real em Bugeaud–Mignotte–Siksek, Teorema 9.4](https://samirsiksek.github.io/siksek.github.io/papers/fibannalsfinal.pdf#page=16)

O número \(u\) de primos distintos de \(A_0\) é \(O_C(\log a/\log\log a)\), pois \((u+1)!\le A_0\). Além disso \(\sum_{\ell\mid A_0}\log\ell\le C\log a\). Por concavidade,
\(\sum_{\ell\mid A_0,\ \ell\ne2}\log\log\ell=o(\log a)\) uniformemente. Com efeito, para \(u'>0\) bases ímpares, a soma é no máximo \(u'\log(C\log a/u')\). Para os primos até \(y\), a soma análoga é no máximo \(\pi(y)\log\log y\le(c+o(1))\log a\), pela estimativa da contagem prima. Todas essas estimativas são efetivas, por exemplo usando a cota explícita para \(\pi(y)\) já registrada. Também \(|S|=o(\log a)\). [Cotas explícitas para a contagem prima](../../pivot244_tail_count_forms.md)

Assim a cota de Matveev, sem o fator \(\max(1,\log K,C\log a)\), é no máximo \(a^{c+o(1)}\). Por outro lado, \(-\log|F/(2^r M)-1|\ge (r-1)\log 2\sim a\log2\). Logo \(\max(1,\log K,C\log a)\ge a^{1-c-o(1)}\). A contribuição \(O(\log a)\) é menor, provando a estimativa para \(\log K\).

## Controles

O verificador separa os prefixos genuínos já auditados dos exemplos de aritmética dos cortes. Nos dez prefixos primos triangulares do catálogo, os únicos valores com uma única base prima ímpar são 10 e 28. No caso 10, \(p=q=5\), \(V=5\) e não há encontro inferior. No caso 28, \(q=7\) é coprimo a \(U=17\) e a \(V=38\). Entre os vinte cortes inferiores catalogados, a desigualdade para a fórmula de \(v_2(U)\) vale em \(B=9\), com \(d=2\) e \(v_2(U)=0\). [Catálogo superior](../../listed_prime_power_partners.json) · [Catálogo inferior](../niveis-do-deficit/catalogo/catalog.json)

Os controles de \(F,Q\) calculam \(T(p)-T(t)\) em primos e índices que satisfazem as relações aritméticas prescritas. São cinco exemplos no ramo de \(q\) compartilhado e 790 no ramo diádico, com os dois sinais representados. O cálculo verifica as identidades e as valorações sem supor que esses valores sejam somas de prefixos primos. [Verificador](check_valuations.py) · [Resultados](controls.json)

~~~text
python -B check_valuations.py --check controls.json
~~~

As exclusões dependem de condições sobre o membro par, o suporte da parte ímpar ou a valoração superior. A unicidade de 28 sem essas condições permanece aberta.
