# Distribuição da soma prima módulo seu próprio primo terminal

Argumento de pesquisa com conferência interna, sem revisão externa.

Escreva \(P(x)=\sum_{p\le x}p\). Para \(p\) primo, o resto normalizado \((P(p)\bmod p)/p\) tem, em oitavas de primos, discrepância

\[
 \ll \exp(-\kappa(\log X)^{1/4})
\]

para alguma constante absoluta \(\kappa>0\). A cota é incondicional, uniforme no intervalo de resíduos em \([0,1]\), e vale para as somas primas genuínas. A prova requer o teorema de Guth–Maynard sobre primos em quase todos os intervalos curtos, o teorema dos números primos com erro clássico e a identidade de Vaughan. A cota controla a distribuição macroscópica dos restos e sua ligação a certas classes de centros primitivos. [Problema original](https://mathoverflow.net/questions/212985)

## Uma fase contínua para um módulo que varia

Defina \(A(x)=\pi(x)-P(x)/x\). Os dois termos têm a mesma variação unitária em cada primo, e por isso \(A\) é contínua. Fora dos primos,

\[
 A'(x)=\alpha(x)=\frac{P(x)}{x^2},\qquad
 d\alpha(x)=\frac{d\pi(x)}x-\frac{2P(x)}{x^3}\,dx .
\]

Em particular \(e(kP(p)/p)=e(-kA(p))\) para \(k\in\mathbb Z\), onde \(e(z)=e^{2\pi iz}\). Ponha \(I(x)=\int_2^x u\,du/\log u\), \(\alpha_0(x)=I(x)/x^2\), \(\beta(x)=\alpha_0(x)+x\alpha'_0(x)=1/\log x-\alpha_0(x)\). Na faixa \([X/4,8X]\) valem, uniformemente,

\[
 \alpha_0=\frac1{2\log x}+\frac1{4(\log x)^2}+O(L^{-3}),\qquad
 \alpha_0'(x),\ \beta'(x)\sim-\frac1{2x(\log x)^2},
 \qquad L=\log X .
\]

A expansão de \(I\) vem de duas integrações por partes. A cota clássica para \(\pi(x)-\operatorname{li}(x)\) dá \(P(x)=I(x)+O(X^2\exp(-c\sqrt L))\) nessa faixa após soma parcial. [Montgomery–Vaughan, teorema dos números primos](https://doi.org/10.1017/CBO9780511618314)

Escolha um núcleo \(C^\infty_c([-1,1])\) não negativo, par e de integral 1. Escreva \(\eta_H(y)=H^{-1}\eta(y/H)\), \(F=A*\eta_H\), \(f=F'\). Uniformemente para \(X^{.49}\le H\le X^{.5}\), temos

\[
\begin{aligned}
\|F-A\|_\infty&\ll H^2/X,\\
\|f-\alpha_0\|_\infty&\ll e^{-c\sqrt L},\\
\|f'\|_1&\ll L^{-1},\\
\|f'-\alpha_0'\|_1&\ll e^{-c_0L^{1/4}},\\
\|f''\|_1&\ll (XL)^{-1}+H^{-1}e^{-c_0L^{1/4}}. \tag{1}
\end{aligned}
\]

As normas podem ser tomadas sobre qualquer faixa multiplicativa fixa dentro de \([X/4,8X]\). Para a primeira, a variação local de \(\alpha\) num intervalo de comprimento \(O(H)\) é \(O(H/X)\), contando no máximo um primo por inteiro. A paridade do núcleo cancela o termo linear. A segunda segue da cota para \(P-I\) e da pequena variação de \(\alpha_0\) na escala \(H\). Para a terceira, os dois termos da medida \(d\alpha\) têm variação total \(O(L^{-1})\) pelo teorema dos números primos.

Para as duas últimas cotas, aplique a estimativa em quase todos os intervalos ao termo \(u^{-1}d\pi(u)\). Seja

\[
D(y,h)=\pi(y+h)-\pi(y)-\int_y^{y+h}\frac{du}{\log u}.
\]

O Corolário 1.4 de Guth–Maynard é enunciado em inícios inteiros para cada comprimento fixado \(X^{2/15+\varepsilon}\le h\le X^{.99}\) e dá erro \(O_\varepsilon(h\exp(-L^{1/4}))\), com \(O_\varepsilon(X\exp(-L^{1/4}))\) exceções. A extensão aos inícios reais pela parte inteira muda a contagem e o integral em \(O(1)\). Com \(X^{2/5}\le h\le2H\), isso dá \(\int |D(y,h)|\,dy\ll Xh e^{-c_1 L^{1/4}}\), uniformemente em \(h\) fixado. Integre o erro pontual nos inícios regulares, e use \(|D|\le O(h+1)\) nos excepcionais. Substituir \(h/\log y\) pela integral custa \(O(h^2/(X L^2))\). Para \(h<X^{2/5}\) basta a cota trivial. Integrando por partes contra \(\eta_H^{(r)}(x-u)/u\), para \(r=0,1\), o erro em norma \(L^1\) de substituir \(d\pi(u)\) por \(du/\log u\) é

\[
\ll \frac{1}{XH^{r+2}}\int_{0}^{2H}\!\int |D(x-H,h)|\,dx\,dh
 \ll H^{-r}e^{-c_0L^{1/4}} .
\]

O núcleo se anula nas extremidades e a derivada do peso tem o limite exibido. A constante \(c_0>0\) pode ser escolhida independentemente de \(H\). O erro para \(h\ge X^{2/5}\) usa uma cota uniforme de Guth–Maynard, e a contribuição dos \(h<X^{2/5}\), dividida por \(H^{-r}\), é \(O(X^{4/5}/H^2)=O(X^{-.18})\). Em \(r=0\), o termo \(-2P(u)/u^3\) pode ser trocado por \(-2I(u)/u^3\) pela cota clássica. A pequena convolução da função suave restante também custa erro menor. Para \(r=1\), trate diretamente a variação total de \(-2P(u)/u^3\), que é \(O(1/(XL))\), e a derivada de \(1/(u\log u)\), da mesma ordem em \(L^1\). Isso estabelece (1). [Guth–Maynard, Corolário 1.4](https://arxiv.org/html/2405.20552v2#S1)

## Preparação das somas por primos

Fixe uma constante pequena \(b>0\), \(Z=\exp(bL^{1/4})\), e use \(H=X^{1/2}Z^{-10}\) em (1). Escolha \(b\) tão pequeno que os erros exponenciais de (1) sejam \(O(Z^{-1000})\). A meta é estimar, uniformemente para \(1\le |k|\le Z\) e \(X<Y\le2X\),

\[
\sum_{X<n\le Y}\Lambda(n)e(kF(n)).
\]

A aproximação de \(A\) por \(F\) custa \(O(Z^{-19})\) em cada termo unitário. Defina \(Q=\lfloor Z^{20}\rfloor\), \(K=\lfloor Z^{22}\rfloor\), \(\rho=Z^{-50}\). Divida a oitava em \(\lceil Z^{100}\rceil\) células consecutivas de igual comprimento, usando a mesma partição para toda ponta \(Y\). Descarte cada célula que toca o conjunto

\[
 \{x:\ \|qk\beta(x)\|\le4\rho\ \text{para algum }1\le q\le Q\}.
\]

Para cada \(q\), a imagem de \(qk\beta\) tem comprimento \(O(q|k|/L^2)\), e cada faixa de largura \(8\rho\) ao redor de um inteiro tem imagem inversa de comprimento \(O(\rho XL^2/(q|k|))\). Assim a medida descartada antes de engrossar às células é \(O(X\rho(Q+L^2\log(2Q)))\), em \(O(Q^2|k|+Q)\) intervalos. Após engrossar, o custo em \(\sum|\Lambda(n)|\) é \(O(XZ^{-27})\). Em cada célula restante escolha \(x_0\). Entre quaisquer \(Q\) lags consecutivos \(h\) há no máximo um com \(\|hk\beta(x_0)\|\le2\rho\), pois a diferença de dois daria um \(q\le Q\) proibido. Há, portanto, \(O(K/Q+1)\) lags ressonantes até \(K\). Em toda a célula, \(|hk(\beta(x)-\beta(x_0))|=o(\rho)\) para \(h\le K\).

Usaremos o seguinte teste para uma fase discreta \(u_n=e(\phi(n))\) em um intervalo. Ponha \(\omega_n=\phi(n+1)-\phi(n)\). Se somente \(b_0\) índices fogem de \(\|\omega_n\|\ge\lambda\), então

\[
\left|\sum u_n\right|\ll \frac{b_0+1}{\lambda}+
 \frac{\operatorname{Var}(\omega_n)}{\lambda^2}. \tag{2}
\]

Nos trechos bons, telescopie \(u_n=(u_{n+1}-u_n)/(e(\omega_n)-1)\). A diferença entre os recíprocos de dois denominadores consecutivos é limitada por \(O(|\omega_{n+1}-\omega_n|/\lambda^2)\), e há no máximo \(b_0+1\) trechos. Quando \(\phi\) é suave, \(\operatorname{Var}(\omega_n)\ll\int|\phi''|\), pois cada diferença de \(\omega\) é a média de diferenças de \(\phi'\) em intervalos de comprimento um.

Use a identidade de Vaughan com \(U=V=X^{1/6}\). Para explicitar os pesos, ela escreve \(\Lambda=\Lambda_{\le V}+\mu_{\le U}*\log-\mu_{\le U}*1*\Lambda_{\le V}+\mu_{>U}*1*\Lambda_{>V}\). Nas células em \([X,2X]\), o primeiro termo não contribui. Os dois seguintes são somas de Tipo I com \(m\le X^{1/3}\), coeficiente externo de módulo no máximo \(\log(2X)\) e peso interno 1 ou \(\log n\). No Tipo II, agrupe \(n\) pela convolução \(1*\Lambda_{>V}\), que é no máximo \(\log n\), e troque as variáveis se necessário para \(M\le N\) nas faixas diádicas \(m\asymp M,\ n\asymp N,\ MN\asymp X\). Ambos os pesos têm módulo \(O(L)\). [Vaughan, *The Hardy–Littlewood Method*](https://doi.org/10.1017/CBO9780511525916)

## Tipo II

Para um lag \(1\le h\le K\), a fase correlacionada é \(\phi(y)=k(F((m+h)y)-F(my))\). Sua derivada é

\[
\phi'(y)=k h f((m+h)y)+km\int_{my}^{(m+h)y} f'(u)\,du .
\]

Ao substituir \(f,f'\) por \(\alpha_0,\alpha_0'\), a derivada passa a \(k h\beta(my)\) com erro \(O(|k|h^2/M)\), pela suavidade de \(\alpha_0\). A substituição de \(f\) tem erro uniforme \(O(|k|h e^{-c\sqrt L})\). Para \(f'-\alpha_0'\), Fubini dá erro integrado \(O(N|k|h Z^{-1000})\): para cada \(u\), os \(y\) tais que \(my\le u\le(m+h)y\) ocupam comprimento \(O(Xh/M^2)\). Isso implica por Markov que, fora de \(O(NZ^{-900})\) passos unitários em \(y\), o erro na diferença discreta é \(o(\rho)\). Quando \(my,(m+h)y\) estão em uma única célula boa e \(h\) não é ressonante, essas diferenças ficam a distância pelo menos \(\rho\) de um inteiro. Alargar a célula por \(O(M+K)\) para incluir um passo unitário não muda o limite para a variação de \(\beta\).

A variação contínua da derivada de \(\phi\) também pode ser limitada por Fubini:

\[
\int |\phi''(y)|\,dy
\ll |k|h\bigl(\|f'\|_1+X\|f''\|_1\bigr)
\ll |k|h\bigl(L^{-1}+(X/H)Z^{-1000}\bigr)\ll NZ^{-900}.
\]

Na primeira desigualdade, subtraia \(m^2 f'(my)\) de \((m+h)^2 f'((m+h)y)\). O termo de diferença dos coeficientes custa \(O(h\|f'\|_1)\). Para a diferença dos argumentos, integre \(f''\) entre \(my\) e \((m+h)y\) e use o mesmo limite para a largura em \(y\). Na última desigualdade, \(N\gg \sqrt X\). Aplicar (2) dá \(\ll NZ^{-780}\) para cada soma não ressonante em \(n\). A interseção de \(mn,(m+h)n\) com a célula e as faixas diádicas é um intervalo, de comprimento \(O(NZ^{-100})\).

Para a soma bilinear na célula, aplique Cauchy no peso em \(n\) e van der Corput com \(K\) lags na soma em \(m\). Para cada \(n\), complete o suporte em \(m\) com zeros num intervalo de comprimento comum \(L_m=\lceil cMZ^{-100}\rceil\), para uma constante absoluta \(c\) suficientemente grande. A origem do intervalo pode depender de \(n\). Como \(K=o(L_m)\), o fator de van der Corput é \((L_m+K-1)/K=O(MZ^{-100}/K)\). Use a forma não negativa da soma ponderada de correlações, que é a soma de quadrados das translações acumuladas dividida por \(K\). Assim o fator externo pode ser mantido comum, e a soma em \(n\) pode ser trocada com as somas em \(h,m\) antes de tomar valores absolutos. No lag zero e nos \(O(K/Q+1)\) ressonantes, o comprimento efetivo em \(n\) é \(O(NZ^{-100})\). Nos outros lags vale a cota de (2). Com os pesos \(O(L)\), o quadrado da soma na célula é, portanto,

\[
\ll X^2 L^4 Z^{-200}\bigl(K^{-1}+Q^{-1}\bigr)+O(X^2 Z^{-700}).
\]

Os dois fatores \(Z^{-100}\) vêm dos comprimentos em \(m\) e \(n\), respectivamente. Somando raízes sobre \(O(Z^{100})\) células e \(O(L^2)\) pares de faixas diádicas, o Tipo II é \(O(XZ^{-8})\).

## Tipo I

Fixe \(m\le X^{1/3}\) e ponha \(N=X/m\). Suponha que o intervalo em \(n\) que estamos testando tem comprimento \(J\) com \(NZ^{-130}\le J\ll NZ^{-100}\); os menores são tratados trivialmente. Tome um passo inteiro

\[
q=\left\lfloor\min\left(\frac{J}{100K},\frac{XL^2}{100|k|m^2K}\right)\right\rfloor
\]

e use van der Corput com lags \(h=rq,\ 1\le r<K\). O passo é grande nessas faixas. A fórmula dessa versão segue ao aplicar Cauchy à soma das translações de \(0\) a \((K-1)q\). Como \(Kq\le J/100\), o fator externo é \(O(J/K)\).

Na correlação \(\phi(y)=k(F(m(y+h))-F(my))\), a derivada suave correspondente tem módulo comparável a \(\lambda=|k|m^2h/(XL^2)\), sinal constante e módulo menor que \(1/4\). Isso usa \(\alpha'_0\sim-1/(2x(\log x)^2)\) e a escolha de \(q\). Temos \(\lambda\gg Z^{-160}\), mesmo para \(r=m=|k|=1\). Pela cota em \(L^1\) de \(f'-\alpha'_0\) e Fubini, o erro integrado na derivada é \(O(|k|mhZ^{-1000})\); um \(u\) fixo pertence ao intervalo \([my,m(y+h)]\) por no máximo \(h\) unidades de \(y\). Assim há \(O(NL^2 Z^{-1000})\) diferenças discretas em que esse erro excede uma pequena constante vezes \(\lambda\). A variação total da derivada da fase correlacionada é \(O(|k|m\|f'\|_1)=O(|k|m/L)\).

Em (2), o termo da variação é desprezível perante \(J\) já que \(m/N=m^2/X\le X^{-1/3}\), e o termo dos passos ruins tem economia pelo menos \(Z^{-700}\). A correlação é \(O(JZ^{-30})\). Van der Corput dá \(O(JZ^{-11})\) para a soma original sem peso. Incluindo intervalos menores, obtemos uniformemente \(O(NZ^{-111})\). O peso \(\log n\) custa \(O(L)\) por soma parcial. Somando \(m\) e depois as células, o Tipo I também é \(O(XZ^{-8})\).

Portanto \(\sum_{X<n\le Y}\Lambda(n)e(kA(n))\ll XZ^{-8}\) uniformemente nas pontas \(Y\). Retire potências primas e use soma parcial para remover \(\log p\). O critério de Erdős–Turán com frequências até \(\lfloor Z\rfloor\) dá a discrepância \(O(Z^{-1})\) anunciada.

## Consequências para alvos exatos e limite da informação

Como exemplo, os primos \(p\in[X,2X]\) que dividem \(P(p)\) são \(O(XZ^{-1}/L)\). Mais geralmente, uma união de \(J_0\) intervalos de restos normalizados, de comprimento total \(\ell_0\), contém no máximo \(O((X/L)(\ell_0+J_0/Z))\) dos primos. A estimativa é uniforme nos intervalos, portanto admite alvos que variam de uma oitava para outra.

Em uma coincidência exata escreva \(2p+1=g s,\ 2t+1=g d\) com o mesmo divisor \(g\) dos centros. A identidade

\[
4s^2\frac{P(p)}p=d^2(gs+1)+\frac{d^2-s^2}{gs-1}
\]

coloca o resto normalizado a distância no máximo \(1/(8p)\) de uma classe de denominador \(4s^2\). Para \(s\le Z^{1/4}\), há \(O(Z^{3/4})\) classes em toda a família de denominadores. Logo o número de encontros dessa família por oitava é \(O(XZ^{-1/4}/L)\). A restrição \(s\le Z^{1/4}\) exige divisor central grande e fica longe do caso geral \(g=1\).

A discrepância demonstrada não controla o caráter de \(8P(p)+1\) no próprio \(\mathbb F_p\). Isso tem uma barreira de escala mesmo ao restringir o tamanho da possível raiz. Considere \(t\) em um intervalo de comprimento \(\asymp p/\sqrt{\log p}\) abaixo de \(p/2\) e uma faixa de resíduos de comprimento \(p/Z^C\), para \(C>0\) fixo. A quantidade desses \(t\) com \(T(t)\bmod p\) naquela faixa é o produto dos comprimentos dividido por \(p\), mais \(O(\sqrt p\log^2 p)\). Por Fourier em \(\mathbb F_p\), o erro segue da estimativa \(O(\sqrt p\log p)\) para as somas quadráticas incompletas, por completar as somas de Gauss, e da norma \(L^1\) \(O(p\log p)\) da transformada do intervalo de resíduos. O termo principal é muito maior que o erro. Todas as células na escala da discrepância, portanto, são compatíveis com raízes triangulares no tamanho esperado, sem usar ainda o corte inferior exato. O controle adicional que excluiria um encontro isolado continua em aberto.

## Verificação computacional das identidades

Execute `node check_terminal_residues.js 8388608` nesta pasta. Um crivo de Eratóstenes fornece as somas inteiras para todos os primos até \(2^{23}\). O programa verifica em aritmética inteira que \(pq(A(q)-A(p))=P(p)(q-p)\) para cada par de primos consecutivos, e a identidade racional da seção anterior com \(g=1\) para cada soma triangular. As discrepâncias e as somas de Weyl do relatório usam ponto flutuante. Na maior oitava, entre \(2^{22}\) e \(2^{23}\), há 268.216 primos, a discrepância empírica sobre intervalos é cerca de \(0{,}001690\) e o máximo das 16 primeiras somas de Weyl normalizadas é cerca de \(0{,}002919\). [Programa](check_terminal_residues.js) · [Relatório](terminal-residues-2p23.json)
