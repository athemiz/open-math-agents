# Uma classe da área que passa a 2-descida e falha globalmente

Fixe um encontro das duas somas genuínas \(S=P(p)=T(B)-P(B)\). Ponha \(U=P(B)>0\), \(X=8S+1\), \(V=X+8U=(2B+1)^2\) e \(F=(X+V)/2=8S+4U+1\). O encontro com \(B=14\,793\,444\) e \(p=59\,735\,051\) produz uma classe explícita de Selmer da curva da área, solúvel em todos os completamentos. **Seu emparelhamento de Cassels vale \(-1\)** contra uma classe auxiliar, o que impede um ponto racional na cobertura marcada. Nesse controle, \(F\) é soma de dois quadrados e a matriz de Monsky tem nulidade 5. A mesma obstrução exclui uma cobertura que combina a área com os saltos em todos os prefixos genuínos vizinhos ou distantes. [Catálogo das igualdades genuínas](../../conjectura-nov29/intersecoes-distantes/certificate.json) · [Matriz da área](../familia-no-salto/MatrizDaArea.md)

## A classe da área

Escreva \(U=u a^2\), \(F=f b^2\) com \(u,f\) livres de quadrados. Num encontro triplo, a curva \(y^2=x^3-(UF)^2x\) tem o ponto com abscissa \(UFV/X\), obtido do triângulo retângulo de área \(UF\). Suas classes quadráticas em \((x-UF,x+UF,x)\) são \((2f,2u,uf)\), pois \(V-X=8U\), \(V+X=2F\) e \(X,V\) são quadrados. Supondo \(\gcd(u,f)=1\), a mesma classe na curva de área livre de quadrados \(n=uf\) tem cobertura
\[
\mathcal D:\quad z^2-h^2=2u r^2,\qquad z^2+h^2=2f s^2 .
\]
A terceira cônica da descida é \(h^2+u r^2=f s^2\). A classe depende da decomposição da área em \(U\) e \(F\), mesmo quando a curva de área admite outras classes. [Convenções de descida e emparelhamento, Wang, §§2.1–2.2](https://arxiv.org/pdf/1511.03810#page=3)

Há uma descrição local para toda diagonal genuína. A cobertura \(\mathcal D\) é solúvel em todos os completamentos se e somente se \(\gcd(u,f)=1\) e todo primo de \(f\) vale 1 módulo 4. Um primo ímpar comum a \(u,f\) força \(z,h\) a se anularem módulo ele, e depois força \(r,s\) a se anularem. Se \(q\mid u\) e \(q\nmid f\), então \(v_q(F)\) é par e estritamente menor que \(v_q(U)\), pois \(V=F+4U\) é quadrado. Portanto \(f\) é quadrado em \(\mathbb Q_q\), e a escolha \(z=h=1,r=0\) dá um ponto. Para \(q\mid f\) e \(q\nmid u\), a mesma comparação prova que \(u\) é quadrado em \(\mathbb Q_q\). Se \(-1\) fosse não resíduo, a redução de \(z^2+h^2=2f s^2\) daria \(z,h\) múltiplos de \(q\), o que forçaria \(r,s\) a também serem múltiplos de \(q\). Quando \(-1\) é quadrado, escolha \(h=1,z=\sqrt{-1},s=0\) e \(r^2=-1/u\). Em 2, \(f\equiv1\pmod8\) quando \(U\) é par e \(f\equiv5\pmod8\) quando \(U\) é ímpar. Escolha \(h=1\) e \(r=4\) ou 2, respectivamente. Então \(1+2u r^2\) e \((1+u r^2)/f\) são unidades iguais a 1 módulo 8. Nos primos fora de \(2uf\), a interseção das duas quádricas tem redução lisa de gênero um, logo tem ponto pelo limite de Hasse e levantamento de Hensel. Sobre \(\mathbb R\), use \(z>h>0\).

## As tangentes vindas da diagonal

Escolha \(H,Z\) ímpares com \(H^2+Z^2=2f\). Os pontos \((h,z,s)=(H,Z,1)\) e \((h,z,r)=(1,1,0)\) fornecem as tangentes
\[
L_1=2fs-Hh-Zz,\qquad L_2=z-h.
\]
A terceira tangente pode ser calculada sem resolver uma cônica adicional. Defina
\[
a_0=b(H+Z)/2,\quad b_0=b(H-Z)/2,\quad Y_0=2B+1 .
\]
Temos \(a_0^2+b_0^2=F\) e \(Y_0^2=F+4U\). Logo
\[
F(a_0+Y_0)^2-(a_0Y_0+F)^2=4Ub_0^2 .
\]
Dividir as coordenadas \((a_0Y_0+F,2ab_0,b(a_0+Y_0))\) pelo seu máximo divisor comum dá um ponto primitivo \((h_0,r_0,s_0)\) de \(h^2+ur^2=fs^2\). A tangente é \(L_3=h_0h+ur_0r-fs_0s\).

Para uma classe auxiliar de Selmer \(\eta=(d_1,d_2,d_3)\), o pareamento multiplicativo é
\[
\langle\mathcal D,\eta\rangle=\prod_v\prod_{i=1}^3 (L_i(P_v),d_i)_v,
\]
com \(P_v\) pontos locais e \((\cdot,\cdot)_v\) o símbolo de Hilbert. Uma cobertura com ponto racional dá uma classe de Mordell–Weil, cujo pareamento com qualquer classe de Selmer vale \(+1\). Fora de \(2n\), para auxiliares positivos com \(d_i\mid n\), cada fator é trivial. As coordenadas de cada cônica são primitivas nos pontos locais primitivos de \(\mathcal D\), pois a coordenada omitida não pode ser a única unidade. A tangente de uma cônica lisa encontra a cônica no dobro do ponto de contato, então sua valoração no ponto local é zero ou par. Como \(d_i\) é unidade, o símbolo vale \(+1\). Sobre \(\mathbb R\) a positividade de \(d_i\) basta. [Cassels, *Second descents for elliptic curves*](https://doi.org/10.1515/CRLL.1998.001) · [Fórmula em coordenadas de cônicas, Wang](https://arxiv.org/pdf/1511.03810#page=5)

### Um produto explícito válido em toda altura

Quando \(u,f\) são ímpares coprimos e seus primos valem 1 módulo 4, a classe auxiliar \((u,u,1)\) é sempre localmente admissível na diagonal. Ela pede dois quadrados \(u k^2\pm f h^2\). Em \(q\mid u\), use \(k=0,h=1\), pois \(f\) e \(-1\) são quadrados. Em \(q\mid f\), use \(k=1,h=0\), pois \(u\) é quadrado. Em 2, use \(k=1\) e \(h=0\) se \(u\equiv1\pmod8\), ou \(h=2\) se \(u\equiv5\pmod8\). Os outros lugares são os de boa redução e o lugar real.

Para essa classe, o produto de Cassels reduz-se a
\[
\epsilon_2\prod_{q\mid u}\left(\frac{2\beta_q-H-Z}{q}\right),
\qquad \beta_q^2\equiv f\pmod q,
\]
onde se escolhe o sinal de \(\beta_q\) para que o numerador seja não nulo. Aqui \(\epsilon_2=-1\) se \(u\equiv5\pmod8\) e \(H\not\equiv Z\pmod4\), e \(\epsilon_2=+1\) nos demais casos. Um produto \(-1\) exclui a classe marcada em qualquer altura.

Em \(q\mid u\), tome \(h=r=1,z\equiv1\) e escolha \(s\equiv1/\beta_q\pmod q\). A identidade \((z-1)(z+1)=2u\) dá \((L_2,u)_q=+1\), enquanto \(L_1\equiv2\beta_q-H-Z\). Se ambos os sinais dão numeradores não nulos, o produto dos numeradores é \(-(H-Z)^2\), um quadrado módulo \(q\). Em \(q\mid f\), \(u\) é quadrado localmente. Em 2, para \(u\equiv5\pmod8\), escolha o ponto local da primeira seção com \(z\equiv-1\pmod4\). Então \(v_2(L_2)=1\). Se \(H\equiv Z\pmod4\), temos \(v_2(L_1)=1\). Caso contrário, o sinal de \(s\) pode tornar \(v_2(L_1)=2\), pois a troca de sinal muda \(L_1\) por 4 módulo 8. Usa-se que \((a,u)_2=(-1)^{v_2(a)}\) quando \(u\equiv5\pmod8\). Para \(u\equiv1\pmod8\), o símbolo em 2 é trivial.

## Certificado no encontro de 102.581.905.748.236

O crivo ponderado reconstitui
\[
\begin{aligned}
B&=14\,793\,444,&p&=59\,735\,051,\\
S&=102\,581\,905\,748\,236,&U&=6\,841\,094\,339\,054,\\
F&=848\,019\,623\,342\,105,&n&=5\,801\,382\,244\,652\,379\,835\,504\,068\,670.
\end{aligned}
\]
Aqui \(U=u=2\cdot17\cdot26431\cdot7612601\) e \(F=f=5\cdot1935641\cdot87621581\) são livres de quadrados. Escolha \(H=36\,900\,659\), \(Z=-18\,286\,077\). O ponto primitivo do terceiro cone é \((280848352262451,13796684,9723545)\).

A classe auxiliar \((1,34,34)\) é localmente admissível. Uma forma de testar isso é procurar \(x,h\) tais que \((x-nh^2), (x+nh^2)/34,x/34\) sejam quadrados. Em 2, \(x=66,h=1\) dá ordens \(2,6,0\) e todos os termos unitários valem 1 módulo 8. Em 17, \(x=n,h=1\) dá as duas unidades \(2n/34\) e \(n/34\) iguais a 8 e 4 módulo 17, ambas quadradas. Nos outros primos ímpares de \(n\), 34 é resíduo quadrático, então \(x=h=1\) funciona por Hensel. Fora de \(2n\) e no lugar real vale o argumento de boa redução e positividade.

Em 2, na cobertura marcada, escolha \(h=1,r=4,z\equiv225\pmod{256},s\equiv253\pmod{256}\). As duas raízes existem porque as congruências das equações valem módulo 512. As partes ímpares de \(L_2,L_3\) são respectivamente 7 e 3 módulo 8. Como 17 é quadrado em \(\mathbb Q_2\), os símbolos em 34 são \((7,2)_2=+1\) e \((3,2)_2=-1\). Em 17, escolha \(h=r=1,z\equiv154\pmod{289},s\equiv89\pmod{289}\). Temos \(v_{17}(L_2)=1\), \(L_2/17\equiv9\) e \(L_3\equiv15\pmod{17}\), produzindo dois símbolos \(+1\). Nos outros primos ímpares de \(n\), 34 é quadrado localmente. O produto é \(-1\).

O programa também recupera \(-1\) em \(B=4,p=3,S=5\), para o qual o teste incondicional de Tunnell já exclui a área 305 pelas contagens 64 e 24. Em \(B=4\,031\,808\), a dimensão pura é 2 e a classe marcada emparelha \(+1\) com a classe independente \((27595057442239997,449139,552959144007)\). Assim a primeira forma de Cassels não exclui esse último controle. [Tunnell](https://doi.org/10.1007/BF01389327) · [Verificador dos três emparelhamentos](check_pairing.py)

## A mesma obstrução nos saltos genuínos

Para qualquer primo \(v\ne p\), ponha \(m=S-P(v)\). A cobertura usual do salto usa as equações em \(R,H_1,z,k\)
\[
R^2+2m(X-8m)H_1^2=2mz^2,
\qquad R^2+2m(V-8m)H_1^2=2mk^2 .
\]
Acrescente uma terceira equação com o ponto médio dos dois coeficientes,
\[
R^2+2m(F-8m)H_1^2=2m f s^2,
\qquad F-8m=8P(v)+4U+1 .
\]
A diferença e a média das duas primeiras equações dão \(k^2-z^2=8U H_1^2\) e \(k^2+z^2=2f s^2\). Portanto \((k,z,2aH_1,s)\) é um ponto de \(\mathcal D\). Se as quatro coordenadas se anulassem, a primeira equação também daria \(R=0\). Um encontro triplo forneceria as três equações com \(H_1=1\), \(R=4m\), \(z=\sqrt X\), \(k=\sqrt V\) e \(s=b\). No controle com \(B=14\,793\,444\), a obstrução de Cassels exclui a cobertura conjunta para todo \(v\), inclusive quando nenhum posto da fibra do salto é conhecido. A aplicação em altura arbitrária ainda depende de demonstrar uma obstrução para todas as candidatas genuínas.
