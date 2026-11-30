# Uma faixa incondicional para testemunhas entre os próprios primos somados

Existem constantes absolutas \(\eta>0\) e \(B_0\) com a propriedade seguinte. Se \(B\ge B_0\), \(X=s^2d<4B^2\), \(X\equiv1\pmod 8\), \(d>1\) é livre de quadrados e \(d\le B^\eta\), então existe um mesmo primo \(q\equiv3\pmod4\) para o qual
\[
     \#\{R\in(B,2B]\text{ primo}:v_q(R^2+X)=1\}\gg B^{9/10}/\log B .
\]
Em particular, quando \(P(p)=C(B)\) na faixa em aberto, esses \(R\) são parcelas da soma original \(P(p)-P(B)\). Cada um fornece um certificado individual de que \(R^2+X\) não é soma de dois quadrados. A faixa para a parte livre de quadrados cresce como uma potência fixa de \(B\).

## Uma consequência sobre primos em progressões

Pelo Teorema 1.1 de Thorner e Zaman, há um \(\kappa\in(0,1/30)\) absoluto, suficientemente pequeno, tal que para \(x\) suficientemente grande, \(2\le m\le x^\kappa\) e qualquer classe reduzida \(b\bmod m\),
\[
           \sum_{\substack{x/2<q\le x\\q\equiv b\bmod m\\q\ {\rm primo}}}\log q
                      \gg x/m^{3/2} .
\]
Com \(h=x/2\), o fator \(\lambda\) do teorema satisfaz \(\lambda\gg m^{-1/2}\) pelas fórmulas (1.2) e (1.7), mesmo com um zero excepcional. A quantidade \(\lambda h/\varphi(m)\gg x^{1-3\kappa/2}\) supera \(x^{32/37+1/100}\). Na estimativa relativa, o denominador do expoente de erro é \(\log m+o(\log x)\), uniformemente neste intervalo. Escolher primeiro \(\kappa\) suficientemente pequeno torna o erro relativo menor que \(1/2\) para todo \(x\) suficientemente grande. Isso prova a desigualdade com constantes absolutas. [Thorner e Zaman, Teorema 1.1 e fórmulas (1.2), (1.7)](https://arxiv.org/pdf/2108.10878).

## Aplicação em duas escalas

Fixe \(\eta=\kappa^2/4\) e \(y=B^{\kappa/3}\). Como \(d\equiv1\pmod 8\) é livre de quadrados, escolha uma classe reduzida módulo \(4d\) para a qual \(q\equiv3\pmod4\) e \((q/d)=-1\). Pelo teorema chinês dos restos, basta escolher um não resíduo num fator primo de \(d\) e resíduos não nulos quadráticos nos demais. A reciprocidade quadrática então dá \((-d/q)=1\). Para \(B\) grande, \(4d\le y^\kappa\). A desigualdade anterior em \(x=y\) dá, só nessa classe e em \((y/2,y]\), massa logarítmica \(\gg y^{1-3\kappa/2}>\log(2B)\). Os fatores primos de \(s<2B\) têm massa total menor que \(\log(2B)\). Há, portanto, um primo \(q\) da classe com \(q\nmid s\).

O polinômio \(R^2+X\) tem duas raízes simples não nulas módulo \(q\). Tome uma delas e escolha, entre suas \(q\) classes módulo \(q^2\), uma que não levante a raiz módulo \(q^2\). A classe escolhida é reduzida e todos os seus membros dão valoração exatamente 1. O módulo satisfaz \(q^2\le B^{2\kappa/3}<(2B)^\kappa\). Aplicando a mesma desigualdade desta vez em \(x=2B\), a massa dos primos \(R\) na classe é \(\gg B/q^3\ge B^{1-\kappa}\). Cada um pesa no máximo \(\log(2B)\), e \(1-\kappa>9/10\). Isso termina a prova, uniformemente no fator quadrado \(s^2\).

## Quantos inteiros podem passar pelo teste dos deslocamentos primos

Fixe uma escala \(H\) grande. Mesmo **sem nenhuma restrição prévia sobre \(d>1\)**, para todo \(\varepsilon>0\) há \(O_\varepsilon(H^\varepsilon)\) partes livres de quadrados excepcionais até \(16H^2\). Fora delas, para todo \(s\) com \(ds^2<16H^2\) e todo \(H\le B\le2H\), há um primo \(q\equiv3\bmod4\) e \(\gg H^{9/10}/\log H\) primos \(R\in(B,2B]\) com \(v_q(R^2+ds^2)=1\).

De fato, fixe um inteiro \(k>8/\kappa\), ponha \(D=16H^2\), \(z=D^{1/k}\) e tome a família \(\mathcal Q\) dos primos \(3\bmod4\) entre \(z/2\) e \(z\). Pelo teorema dos números primos na progressão fixa, \(J=|\mathcal Q|\asymp z/\log z\). Os produtos de \(k\) primos distintos dessa família formam um conjunto \(\mathcal A\) de inteiros ímpares livres de quadrados até \(D\), com \(S=|\mathcal A|=\binom Jk\gg_k D/(\log H)^k\).

Chame excepcional o \(d>1\) livre de quadrados, \(d\equiv1\bmod8\), \(d\le D\), com no máximo \(2\log_2(4H)\) primos \(q\in\mathcal Q\) de símbolo \((d/q)=-1\). Há também no máximo \(\log_2 D\) fatores primos de \(d\). Portanto só \(O(\log H)\) primos da família têm \((d/q)\ne+1\). A proporção dos produtos de \(\mathcal A\) que contêm pelo menos um desses primos é \(O(k\log H/J)=o(1)\). Como \(d\equiv1\bmod4\), a reciprocidade quadrática dá \((n/d)=(d/n)\), inclusive quando ambos são zero. Assim
\[
                  \sum_{n\in\mathcal A}(n/d)\ \ge\ S/2
\]
em todo \(d\) excepcional, para \(H\) suficientemente grande. Pelo crivo grande quadrático de Heath-Brown aplicado aos coeficientes indicadores de \(\mathcal A\),
\[
 \sum_{\substack{d\le D\\ d\ {\rm ímpar,\ livre\ de\ quadrados}}}
       \left|\sum_{n\in\mathcal A}(n/d)\right|^2
          \ll_\delta (D^2)^\delta (2D) S .
\]
Dividir por \(S^2/4\) e escolher \(\delta\) suficientemente pequeno prova a cota \(O_\varepsilon(H^\varepsilon)\). [Heath-Brown, Teorema 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf).

Para um \(d\) fora das exceções e \(s<4H\), existe um \(q\in\mathcal Q\) com \((d/q)=-1\) e \(q\nmid s\). Pois mais de \(2\log_2(4H)\) primos estão disponíveis e \(s\) tem menos de \(\log_2(4H)\) fatores primos. A construção de uma classe módulo \(q^2\) com valoração 1 vale como acima. Como \(q^2\le z^2\le H^{2\kappa/3}\) para \(H\) suficientemente grande, a estimativa diádica para primos garante a multiplicidade afirmada uniformemente em \(B\in[H,2H]\).

O resultado para \(d\le H^\eta\) da primeira parte também vale sob \(s<4H\) sem a hipótese \(ds^2<4B^2\), pois a única entrada que a utilizava era o limite \(\log s\) na escolha de \(q\); basta usar \(\log(4H)\). Só precisam ser contados os \(d>H^\eta\) excepcionais. Cada um dá no máximo \(4H^{1-\eta/2}\) valores de \(s\). Assim entre os inteiros \(X\equiv1\bmod8,\ 0<X<16H^2\), **apenas \(O(H^{1-\eta/4})\) valores não quadrados podem ficar sem testemunha em algum \(B\in[H,2H]\)**, escolhendo \(\varepsilon=\eta/4\). A comparação natural é com os cerca de \(2H\) quadrados ímpares no intervalo. Todos esses quadrados passam em todos os deslocamentos primos.

Em particular, na família original \(X=8C(B)+1\), com \(B\in[H,2H]\) restrito a não primos, os valores de \(X\) são distintos e \(X<4B^2\) para \(H\) grande. A mesma cota \(O(H^{1-\eta/4})\) vale para o número de cortes **não triangulares** nessa família que poderiam passar por todos os deslocamentos primos em \((B,2B]\). Vale também na subfamília das diagonais genuínas \(C(B)=P(p)\). Essa contagem não controla os cortes em que \(X\) é quadrado; para provar a conjectura, ainda é preciso excluir os quadrados da subfamília das diagonais acima de 28.
