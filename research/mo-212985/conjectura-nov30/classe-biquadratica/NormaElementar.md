# Obstrução elementar à norma integral no maior corte catalogado

No corte \(B=19.124.668.901.030\), o primo canônico é \(p=106.016.100.865.679\). Ponha \(U=P(B)\) e \(\Delta=8(P(p-1)+U)+1\), o segundo discriminante do prefixo anterior. A fatoração observada é
\[
 \Delta=41b,\qquad b=\ell_1\ell_2,\qquad
 \ell_1=1.878.752.791.159,\quad \ell_2=18.993.034.013.663.
\]
**Nenhum inteiro algébrico de \(K=\mathbb Q(\sqrt\Delta)\) tem norma \(2p\)**, embora haja soluções locais primitivas em todos os lugares. A prova abaixo usa uma solução racional explícita e valorações. [Dados de prefixos](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Certificado alternativo por Frobenius](ClassesBiquadraticas.md)

## Critério geral do denominador

Sejam \(\Delta=\ell b>0\) livre de quadrados, \(p,\ell\) primos ímpares distintos e \(\ell\equiv1\pmod4\). Suponha que cada fator primo de \(2pb\) seja resíduo quadrático módulo \(\ell\). Dada uma solução racional \(\beta=(X+Y\sqrt\Delta)/Z\) de norma \(2p\), escreva-a com \(Z>0\) e \(\gcd(X,Y,Z)=1\). Defina
\[
 Z_{\mathrm{fora}}=\prod_{q\mid Z,\ q\nmid 2p\Delta}q^{v_q(Z)}.
\]
Se \((Z_{\mathrm{fora}}/\ell)=-1\), então \(2p\) não é norma de inteiro algébrico de \(\mathbb Q(\sqrt\Delta)\). Nas hipóteses do critério, \(-b\) é quadrado módulo \(\ell\). Cada primo de \(Z_{\mathrm{fora}}\) se decompõe, como se verifica na prova. O critério não impõe teto de altura nem exige calcular um grupo de classes.

## Solução racional testemunha

Os inteiros
\[
\begin{aligned}
 X_0&=191.659.844.265.976.190.155, & Y_0&=2.736.621,\\
 Z_0&=11.025.901.577.216=2^{10}\lambda, & \lambda&=10.767.482.009
\end{aligned}
\]
satisfazem \(X_0^2-\Delta Y_0^2=2pZ_0^2\). Logo \(\beta=(X_0+Y_0\sqrt\Delta)/Z_0\) tem norma \(2p\). As duas imagens reais são positivas, pois o numerador tem norma positiva e \(X_0>0\). O primo \(\lambda\) é distinto de \(2,p,41,\ell_1,\ell_2\) e coprimo a \(X_0Y_0\). A identidade de norma mostra que \(\Delta\) tem raiz não nula módulo \(\lambda\).

Os resíduos relevantes módulo 41 são os seguintes. A última entrada é o único não resíduo da lista.

| Inteiro | \(2\) | \(p\) | \(\ell_1\) | \(\ell_2\) | \(\lambda\) |
|---|---:|---:|---:|---:|---:|
| Resíduo módulo 41 | 2 | 20 | 31 | 23 | 17 |
| Símbolo de Legendre | \(+1\) | \(+1\) | \(+1\) | \(+1\) | \(-1\) |

## Prova do critério pela parte unitária da norma

Para qualquer \(\eta=a+c\sqrt\Delta\ne0\) com \(a,c\) racionais, a parte unitária de \(N(\eta)=a^2-\ell bc^2\) em \(\ell\) é um quadrado módulo \(\ell\). Quando ambos os termos estão presentes, suas valorações em \(\ell\) têm paridades distintas, de modo que não se cancelam na menor valuação. Se o primeiro termo determina a valuação, a parte unitária reduz a um quadrado. Se o segundo a determina, reduz a \(-b\) vezes um quadrado. A mesma conclusão vale com um só termo. A parte unitária de um racional não nulo \(z\) significa \(\ell^{-v_\ell(z)}z\), reduzida usando o inverso do denominador coprimo a \(\ell\).

Suponha que exista um inteiro algébrico \(\xi\) de norma \(2p\). Escolha os sinais de \(\xi,\beta\) para que as duas imagens reais de cada elemento sejam positivas, o que é possível pela norma positiva. Então
\[
 \gamma=\beta/\xi,\qquad \eta=1+\gamma,\qquad
 N(\gamma)=1,\qquad \frac{\eta}{\bar\eta}=\gamma.
\]
A última identidade vem de \(\bar\gamma=1/\gamma\). Em particular \(\eta\ne0\) e \(N(\eta)>0\).

- Seja \(q\mid Z_{\mathrm{fora}}\), com \(e=v_q(Z)\). A identidade \(X^2-\Delta Y^2=2p Z^2\) e \(\gcd(X,Y,Z)=1\) dão \(q\nmid XY\) e mostram que \(\Delta\) é quadrado não nulo módulo \(q\). Nas duas imersões em \(\mathbb Q_q\), exatamente um dos numeradores \(X+Y\sqrt\Delta\), \(X-Y\sqrt\Delta\) é múltiplo de \(q\), pois a soma é uma unidade. A valuação do produto é \(2e\), logo as valorações dos numeradores são \(2e,0\). As de \(\beta\) são \(e,-e\). As de \(\xi\) são ambas zero, pois \(\xi\) é integral e sua norma é unidade em \(q\). Assim, de \(\eta/\bar\eta=\gamma\), a diferença das duas valorações de \(\eta\) tem paridade \(e\). Sua soma \(v_q(N(\eta))\) tem a mesma paridade.
- Para um primo ímpar decomposto fora dos divisores de \(2p\Delta Z\), as duas imagens de \(\beta\) e de \(\xi\) são integrais e têm produto unidade. Portanto \(\gamma\) tem valuação zero nas duas imersões, e as valorações de \(\eta\) são iguais. A valuação da norma é par.
- Se \(\Delta\) é não resíduo módulo um primo ímpar \(q\nmid\Delta\), escreva \(\eta=q^j(a_0+c_0\sqrt\Delta)\), com \(a_0,c_0\) inteiros locais e ao menos um deles unidade. Então \(a_0^2-\Delta c_0^2\) é unidade, pois uma anulação módulo \(q\) exigiria que ambos fossem zero. A valuação da norma é \(2j\).
- Nos ramificados que dividem \(b\) e nos primos \(2,p\) não é preciso controlar a paridade das valorações, pois todos são quadrados módulo \(\ell\). O ramificado \(\ell\) é tratado pela parte unitária, como acima.

Na fatoração racional da parte unitária de \(N(\eta)\) em \(\ell\), a contribuição dos símbolos de Legendre é exatamente \((Z_{\mathrm{fora}}/\ell)\). Se esse símbolo for \(-1\), contradiz a forma \(a^2-\ell bc^2\) da mesma norma. No corte catalogado, \(Z_{\mathrm{fora}}=\lambda\) e seu símbolo é \(-1\). O argumento cobre simultaneamente todas as escolhas dos primos acima de \(2,p\).

O símbolo do denominador é o mesmo para quaisquer duas soluções racionais da mesma norma nas hipóteses do critério. Aplique o argumento à razão das duas soluções positivas. Em cada primo decomposto fora de \(2p\Delta\), a paridade relevante passa a ser a diferença entre os expoentes dos dois denominadores, pois as valorações de cada solução são opostas. A norma de \(\eta\) continua tendo parte unitária quadrada em \(\ell\), logo o produto dos dois símbolos vale \(+1\).

## Solubilidade local e primitividade

Como \(\Delta\) é livre de quadrados e \(\Delta\equiv1\pmod8\), os inteiros algébricos de \(K\) são \((x+y\sqrt\Delta)/2\), com \(x,y\) inteiros da mesma paridade. A condição de norma integral seria \(x^2-\Delta y^2=8p\). Se ambos fossem pares, a divisão por 4 exigiria uma diferença de quadrados congruente a \(2p\equiv6\pmod8\), impossível. Assim as coordenadas inteiras teriam de ser ímpares. Um primo ímpar comum a elas teria o quadrado dividindo \(8p\), também impossível.

Em 2, \(\Delta\equiv1\pmod8\) dá uma raiz ímpar \(s\in\mathbb Z_2\). Para ver o levantamento, a partir de uma raiz módulo \(2^k\), \(k\ge3\), acrescentar \(2^{k-1}\) troca exatamente o próximo bit do quadrado módulo \(2^{k+1}\). Uma sequência de escolhas converge para a raiz. Tome \(x=1+2p\), \(y=(1-2p)/s\). São ímpares e as imagens de \((x+y\sqrt\Delta)/2\) são \(1,2p\), com produto \(2p\).

Em \(p\), \(\Delta\) é quadrado não nulo módulo \(p\), de modo que as mesmas duas imagens fornecem uma solução integral local. Em cada primo ramificado \(\ell\in\{41,\ell_1,\ell_2\}\), o número \(2p\) é quadrado não nulo módulo \(\ell\). Levantar sua raiz dá uma solução com coeficiente de \(\sqrt\Delta\) igual a zero e coeficiente racional unidade. Em qualquer outro primo ímpar, as duas listas de resíduos \(a^2\) e \(2p+\Delta c^2\) têm ambas \((\ell+1)/2\) valores. Elas se intersectam e os dois coeficientes de uma solução não se anulam simultaneamente. A derivada em pelo menos uma coordenada é unidade, logo o ajuste linear a cada potência de \(\ell\) dá uma solução inteira local. Em todo primo ímpar, a valuação de \(2p\) é 0 ou 1, o que impede que ambos os coeficientes sejam múltiplos desse primo. No lugar real, podem-se escolher as duas imagens positivas, por exemplo \(1,2p\).

O verificador confere a fatoração de \(\Delta\), a identidade da testemunha, os símbolos de Legendre e as valorações do numerador até \(\lambda^3\). A testemunha foi localizada por `qfsolve`. A reprodução usa só aritmética inteira de Python. Com `--primesum` o verificador recompõe também os dois prefixos usados no discriminante. Os quatro fatores do primeiro discriminante que obstruem a norma nas outras linhas do catálogo têm valuação exatamente 1. [Verificador](check_elementary_norm.py)

~~~sh
python -B check_elementary_norm.py
~~~
