# Expoentes de Pell nas duas somas primas genuínas

Escreva \(T(v)=v(v+1)/2\), \(P(x)=\sum_{q\le x,\ q\ {\rm primo}}q\) e \(C(B)=T(B)-P(B)\). Em um encontro inferior \(T(t)=C(B)>0\) com \(B\ge4\) não primo, ponha

\[
Y=T(t),\qquad U=P(B),\qquad V=Y+U=T(B),\qquad h=B-t,\qquad J=B+t+1.
\]

Em um encontro triplo, \(Y=P(p)\). Para cada índice \(v=t,B\), escreva \(T(v)=D_v z_v^2\) com \(D_v\) livre de quadrados. Denote por \(m,n\) os expoentes positivos nas equações de Pell de radicandos \(8D_t,8D_B\), respectivamente, e ponha \(g=\gcd(m,n)\). [Problema original](https://mathoverflow.net/questions/212985) · [Parametrização dos índices](../familias-globais-novas/DuasClassesQuadradas.md)

Para \(B>36\cdot10^{12}\), **se \(g\) tem divisor ímpar maior que 1, todos os fatores primos de \(P(B)\) são no máximo \(h\), todos os de \(J\) são menores que \(h/2\), e todos os de \(Y,V\) são menores que \(\sqrt{h/2}\)**. Se \(h\) é composto, a cota para \(P(B)\) também é \(h/2\). Essas condições valem para um único encontro e permitem que as duas partes livres de quadrados variem.

Consequentemente, em um encontro triplo nessa faixa, qualquer uma das condições seguintes força \(g\) a ser potência de dois.

- Uma parcela prima de \((t,p]\) divide a massa genuína \(P(B)\).
- A massa superior genuína \(P(p)\) ou a soma \(P(B)+P(p)\) tem um fator primo ao menos \(\sqrt{h/2}\).

Em qualquer desses casos, se \(4\nmid P(B)\), então \(g=1\). Sem limiar de altura, um encontro com \(P(B)\) semiprimo também exige \(g=1\).

## Fatoração inteira pela raiz comum

Use \(F_j\) e \(G_j\) para os polinômios de Chebyshev de primeira e segunda espécie, com \(F_0=1,F_1=X\) e \(G_{-1}=0,G_0=1\), ambos de recorrência \(Z_{j+1}=2XZ_j-Z_{j-1}\). Para \(z>0\),

\[
F_j(\cosh z)=\cosh(jz),\qquad
G_{j-1}(\cosh z)=\frac{\sinh(jz)}{\sinh z}.
\]

As fórmulas seguem da recorrência. Em particular \(F_j(F_k(X))=F_{jk}(X)\) e \(F_j(X)^2-1=(X^2-1)G_{j-1}(X)^2\). Se \(d\mid g\), tomar as potências \(n/d,m/d\) das unidades dá centros \(a>b\ge3\) ímpares tais que

\[
A=2B+1=F_d(a),\qquad K=2t+1=F_d(b).
\]

Para \(d\ge3\) ímpar, o polinômio \(F_d\) é ímpar. Portanto os dois quocientes seguintes são inteiros, e ambos são maiores que 1, pois \(F_d(x)>x\) e \(F_d'(x)>1\) para \(x>1\).

\[
R_-=\frac{A-K}{a-b},\qquad R_+=\frac{A+K}{a+b}.
\]

Pondo \(U_0=(a^2-b^2)/8\), temos as fatorações

\[
 U=U_0 R_-R_+,\qquad h=\frac{a-b}{2}R_-,\qquad J=\frac{a+b}{2}R_+ . \tag{1}
\]

Para \(d=2\), o cálculo com \(F_2(X)=2X^2-1\) dá \(U=4U_0(a^2+b^2-1)\). Logo, tomando as raízes com \(d=g\) e compondo os passos de grau primo, obtemos

\[
\Omega(U)\ \ge\ \Omega(U_0)+2\Omega(g)+v_2(g). \tag{2}
\]

Cada passo de grau primo ímpar contribui dois fatores maiores que 1. Cada passo de grau 2 contribui \(4\) e o fator ímpar \(a^2+b^2-1>1\) do par daquele passo. Como \(U_0\ge2\), (2) exclui \(g>1\) quando \(U\) é semiprimo. Há também a identidade exata

\[
v_2(U)=v_2(U_0)+2v_2(g). \tag{3}
\]

Com efeito, \(F_d\equiv X\pmod2\) como polinômio se \(d\) é ímpar, e por isso \(R_-,R_+\) são ímpares em cada passo ímpar. A fatoração diádica fornece as duas potências de 2 de cada passo par. A identidade análoga vale, separadamente, para as massas \(Y,V\) e as massas triangulares dos centros \(b,a\). Use \(G_{2r-1}=2F_r G_{r-1}\) e que \(G_{r-1}\) vale ímpar em centro ímpar se \(r\) é ímpar.

Ainda em (1), se \(h\) é primo e \(g>1\), então \(g\) é primo ímpar e as raízes de grau \(g\) satisfazem \(a-b=2\). Um passo diádico já dá \(h=a^2-b^2\) divisível por 8. Cada passo de grau primo ímpar multiplica \(h\) por um inteiro maior que 1, de modo que há um só passo e o fator inicial é 1.

## Cotas com a massa prima inferior

Ponha \(w=\log B\), \(x=\operatorname{arcosh}(2B+1)\) e \(\Delta=x-\operatorname{arcosh}(2t+1)\). Para \(B>36\cdot10^{12}\) as cotas explícitas para \(P(B)\) e a igualdade \(C(B)=T(t)\) dão

\[
w>31,\qquad x\ge32,\qquad
x\Delta<\tfrac12+\tfrac{5}{3x}<\tfrac35,\qquad
h>\frac{B}{2w}.
\]

A última desigualdade usa \(U>B^2/(2w)\) e \(hJ=2U\) com \(J\le2B\). A cota \(U/T(B)<1/(x-2)<1/2\) implica \(T(t)>T(B)/2\), de modo que \(t>B/2>h\). [Cota para \(x\Delta\)](../inventario-classes/RepeatSpacing.md) · [Cotas de \(P(B)\)](../inventario-classes/CrivoDeClasses.md) · [Axler, teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

Para qualquer \(d\ge3\) ímpar que divida \(g\), a diferença dos centros antes de elevar ao grau \(d\) satisfaz

\[
\frac{\Delta}{d}=\operatorname{arcosh}(a)-\operatorname{arcosh}(b)>\frac{a-b}{a}\ge\frac2a.
\]

A desigualdade vem da derivada de \(\operatorname{arcosh}\). Como \(x>w\), segue \(a>10w\). Pela fórmula da soma do cosseno hiperbólico, \(b\ge ae^{-\Delta/d}\), logo \(b>10w-2\) e \(b-1>9w\). Ademais \(a< (5B)^{1/3}\) pela definição de \(x\) e \(d\ge3\). Em particular,

\[
a<\sqrt{\frac{B}{4w}}<\sqrt{\frac h2}.
\]

Para a primeira comparação basta \(B^{1/3}>4\cdot 5^{2/3} w\), que segue de \(e^{w/3}>w^4/1944>12w\) para \(w>31\).

Agora \(R_-\le h\), e \(R_+\le 4B/(a+b)<4B/(19w)<h/2\). Cada primo de \(U_0\) divide \((a-b)/2\) ou \((a+b)/2\), pois \(2U_0=((a-b)/2)((a+b)/2)\). Esses dois fatores são menores que \(a\). Consequentemente todos os primos de \(U\) são no máximo \(h\), e todos os de \(J\) são menores que \(h/2\). Se algum primo de \(U\) excede \(h/2\), ele divide \(R_-\) e, portanto, \(h\), de modo que é igual a \(h\).

Para os outros dois prefixos, escreva \(d=2k+1\). Em qualquer centro \(u\), as duas identidades são

\[
F_d(u)-1=(u-1)(G_k(u)+G_{k-1}(u))^2,\qquad
F_d(u)+1=(u+1)(G_k(u)-G_{k-1}(u))^2. \tag{4}
\]

Por exemplo, com \(u=(s+s^{-1})/2\), o primeiro quociente é \(\bigl(s^{-k}\sum_{j=0}^{2k}s^j\bigr)^2\). O segundo usa a soma alternada. Os primos da massa triangular com centro \(F_d(u)\) dividem a massa triangular com centro \(u\) ou um dos dois multiplicadores de (4). Para \(u=a,b\), os primos da massa de raiz são no máximo \((u+1)/2<a\). Os dois multiplicadores são no máximo

\[
\sqrt{\frac{2(B+1)}{b-1}}<\sqrt{\frac B{4w}}.
\]

A segunda desigualdade usa \(b-1>9w\) e \(B>8\). Isso prova a cota para \(Y,V\).

Mesmo sem hipótese sobre \(g\), **um único expoente de Pell maior que 1 no índice \(v\) exige que todos os fatores primos de \(T(v)\) sejam no máximo \(\sqrt{v+1}\)**. Se o expoente é par, extraia a raiz de grau 2 com centro \(u\). Então \(v+1=u^2\), e o multiplicador quadrado da massa é \((2u)^2\). Para um divisor ímpar \(d\ge3\) do expoente, os multiplicadores de (4) obedecem à cota porque \(u-1\ge2\), e os fatores da massa de raiz são menores que \(u\le\sqrt{v+1}\). A última desigualdade vem de \(F_d(u)\ge F_2(u)\). Aplica-se a \(Y=P(p)\) no corte superior genuíno.

Há ainda uma cota para o número de fatores de cada massa, contados com multiplicidade. Se \(v_0\) é o índice fundamental da classe e \(j\) o expoente de \(v\), então

\[
\Omega(T(v))\ge \Omega(T(v_0))+4\Omega(j).
\]

Em cada passo de grau 2 o multiplicador antes de elevar ao quadrado é \(2u\), composto. Em um passo de grau primo ímpar os dois multiplicadores de (4) têm módulo maior que 1 porque \(F_d(u)>u\). A massa é multiplicada pelo quadrado do produto dos dois, o que acrescenta ao menos quatro fatores. Em particular, se qualquer um de \(P(p)\) e \(P(p)+P(B)\) tiver no máximo três fatores primos contados com multiplicidade, então o expoente correspondente é 1, e \(g=1\) em qualquer altura.

## Congruências dos prefixos sem fatoração das massas

Se \(\ell\) é primo ímpar, \(F_\ell(X)\equiv X^\ell\pmod\ell\) como polinômio. Com \(X=(s+s^{-1})/2\), isso é a identidade de Frobenius no anel de polinômios de Laurent. A substituição é injetiva porque o expoente máximo de \(s\) numa imagem é o grau do polinômio original. Em particular a derivada de \(F_\ell\) é múltipla de \(\ell\) coeficiente a coeficiente. Assim

\[
u\equiv v\pmod{\ell^j},\quad j\ge1
\quad\Longrightarrow\quad
F_\ell(u)\equiv F_\ell(v)\pmod{\ell^{j+1}}. \tag{5}
\]

Na expansão em \(u-v\), o termo linear ganha um fator \(\ell\) e os demais têm \(\ell^{2j}\). Itere (5). Se \(\ell^e\mid g\), as **duas massas genuínas** \(M=P(p)\) e \(M=P(p)+P(B)\) num encontro triplo devem obedecer a

\[
16M+1\equiv F_{\ell^e}(r)\pmod{\ell^{e+1}},
\qquad r\equiv16M+1\pmod\ell. \tag{6}
\]

Qualquer representante inteiro \(r\) funciona. De fato \(16M+1=F_2(2v+1)\) para a massa triangular correspondente, e \(F_2\) comuta com \(F_{\ell^e}\). A composição preserva o resíduo inicial módulo \(\ell\). Para uma só massa, basta que \(\ell^e\) divida o expoente individual correspondente. Por exemplo para \(\ell=3\) os únicos resíduos possíveis de \(16M+1\) módulo 3 são \(1,-1\), e ambos são fixados por \(F_{3^e}\). Logo cada massa \(M\) está em \(0,-1/8\pmod{3^{e+1}}\).

As valorações sobem mais quando \(\ell\) divide uma das massas. Se \(\ell\mid U\), os dois centros do passo de grau \(\ell\) são congruentes ou opostos módulo \(\ell\), e isso já vale antes do passo por Frobenius. Aplique (5) ao par ou ao par com um centro trocado de sinal. Iterando, \(v_\ell(U)\ge 1+e\) para \(e=v_\ell(g)>0\). Para \(M=Y,V\) e \(\ell\mid M\) vale

\[
v_\ell(M)\ge1+2e.
\]

Nesse caso cada centro está em \(1,-1\pmod\ell\) antes e depois de cada passo de grau \(\ell\). Pela identidade de segunda espécie,

\[
G_{\ell-1}(X)\equiv (4(X^2-1))^{(\ell-1)/2}\pmod\ell.
\]

Ela segue de \(s^\ell-s^{-\ell}\equiv(s-s^{-1})^\ell\pmod\ell\) no anel de Laurent. Portanto o fator \(G_{\ell-1}\) de cada passo é divisível por \(\ell\), e o multiplicador da massa é o seu quadrado. Em particular, se \(\ell\) divide ambos os prefixos \(P(B),P(p)\), então também divide \(V\) e os três inteiros são múltiplos de \(\ell^{1+2e}\).

## Limite para o expoente comum e alcance

A desigualdade entre as raízes também vale com \(d=g\), inclusive se \(g\) é par. Para \(k=x/g\) dá \(a>(10/3)gx\), logo

\[
 k e^k>(20/3)x^2-1,\qquad
 g<\frac{x}{W((20/3)x^2-1)}
   =\left(\tfrac12+o(1)\right)\frac{\log B}{\log\log B}
\]

onde \(W\) é a inversa positiva de \(k\mapsto ke^k\). Aqui \(2a=e^k+e^{-k}\) e \(ke^{-k}<1\). O limite usa \(x=\log(4B)+O(1/B)\).

O produto combinado dos módulos ímpares de (6) é no máximo \(g^2\). O limite de precisão pode ser visto diretamente no teste de congruências. Ponha

\[
M_* = 2^{2v_2(g)}\prod_{\substack{\ell\mid g\\\ell\ {\rm ímpar}}}\ell^{1+2v_\ell(g)}
\le g^3.
\]

Somar \(M_*\) a \(Y,V\), mantendo \(U\) fixo, preserva (6) e os limites inferiores das valorações nas massas, para os primos de \(g\). Para altura suficiente, \(M_*<t+1<B+1\), e cada uma das duas massas deslocadas deixa de ser triangular. Esse é um par de controle para os testes, com as somas deslocadas. As condições deixam abertos os expoentes coprimos, inclusive os de classes livres de quadrados arbitrariamente altas.

## Auditoria

O verificador usa aritmética inteira para 924 pares de centros, 1.119 levantamentos de congruências e os 21 encontros inferiores positivos registrados até \(36\cdot10^{12}\). Em cada encontro catalogado os dois expoentes individuais são 1. O programa recupera os expoentes procurando todas as raízes de Chebyshev de centro ímpar. A lista esgota as possibilidades porque \(F_j(3)\) é o menor centro de uma potência de grau \(j\) de um centro ímpar positivo maior que 1. Uma raiz de tal potência conserva a parte livre de quadrados da massa pela identidade com \(G_{j-1}\). Logo o maior grau encontrado é o expoente de Pell. A auditoria usa as somas genuínas registradas no catálogo. [Catálogo](../../cobertura_36t.json) · [Verificador](check_common_pell_powers.js) · [Resultado](audit.json)

    node work/conjectura-nov29/ataque-dos-prefixos/check_common_pell_powers.js

Lean 4.33.1 verifica a existência dos dois fatores no grau ímpar, a fatoração de grau 2 e as identidades para \(16P(p)+1\) e \(16(P(p)+P(B))+1\), usando as somas filtradas da declaração original. Os três teoremas usam somente propext, Classical.choice e Quot.sound. As estimativas analíticas e os passos em corpos finitos estão demonstrados acima. [Fonte Lean](CommonPellPowers.lean)
