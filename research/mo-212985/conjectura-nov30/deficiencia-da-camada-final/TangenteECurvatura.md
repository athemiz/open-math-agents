# Quanto da soma de semiprimos é preciso conhecer?

Seja \(Y=T(t)=C(B)\) uma coincidência genuína, com \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\ {\rm primo}}q\) e \(C(B)=T(B)-P(B)\). Seja \(p\) o primeiro primo com \(P(p)\ge Y\), seja \(E=P(p)-Y\) e ponha \(D=2Y-T(B)\). Vamos obter uma condição necessária para \(E=0\) usando uma soma truncada e pares de primos próximos de \(\sqrt p\). A soma completa \(P(p)\) não é um dado do teste central.

Ponha \(s=\sqrt p\), \(z=s-H\) inteiro, \(2\le z\le B,\ z^2\ge B,\ z^3\ge p\). Denote por \(W_z(p)\) a soma de \(p-n\) sobre \(B<n<p\) sem fator primo até \(z\). A contribuição dos compostos sobreviventes é
\[
 V_z(p)=\sum_{z<a\le b,\ ab<p}(p-ab),
\]
com \(a,b\) primos. A identidade exata é \(W_z(p)+D\equiv V_z(p)-E\pmod p\). [Dedução da identidade](CamadaFinal.md)

## Correções de grau fixo

Fixe um inteiro \(j\ge1\). Para \(z<a\le s\) ponha
\[
 b_j(a)=s\sum_{i=0}^j ((s-a)/s)^i .
\]
A série geométrica dá \(p/a-b_j(a)=(s-a)^{j+1}/(a s^{j-1})\ge0\). Portanto cada par primo \(a\le b\le b_j(a)\) já satisfaz \(ab<p\), pois \(p\) é primo. A massa desses pares, \(L_j(p)\), é calculável separadamente, usando as contagens e as primeiras somas de primos locais. Para cada primo \(a\in(z,s]\) a contribuição é
\[
 p[\pi(b_j(a))-\pi(a-1)]-a[P(b_j(a))-P(a-1)] .
\]
Esses prefixos só requerem decidir primalidade de fatores de tamanho \((1+o(1))s\) quando \(H=o(s)\). Por crivo segmentado bastam divisores até \((1+o(1))p^{1/4}\). No grau um, a região incluída é simplesmente \(a+b\le\lfloor2\sqrt p\rfloor\). A correção usa informação sobre os fatores primos nessa região; calcular toda a faixa pelo limite exato \(\lfloor p/a\rfloor\) também é possível.

O resto \(J_j=V_z-L_j\) é par e não negativo. Cada parcela omitida pesa menos que \(U=H^{j+1}/s^{j-1}\), e para cada \(a\) o fator \(b\) pertence a um intervalo de comprimento no máximo \(U/(s-H)\). Ponha \(w=U/s\). Para \(H,w\to\infty,\ H=o(s)\), Brun–Titchmarsh, aplicado primeiro a \(b\) e depois a \(a\), dá a cota uniforme
\[
 J_j\le (4+o(1))\frac{H^{2j+3}}{s^{2j-1}\log H\log w}.
\]
Pode-se melhorar o fator \(4\) para \(2/(2j+3)\). Nas coordenadas \(\tau=(s-a)/H\) e \(v=(b-b_j(a))/w\), o peso positivo dividido por \(U\) é \((\tau^{j+1}-(a/s)v)_+\). Temos \(0\le\tau\le1\) e basta \(0\le v\le2\) em altura suficiente. Particione cada eixo em intervalos de comprimento fixo \(\delta\). Para cada \(a\), os intervalos de \(b\) de comprimento \(\delta w\) admitem a mesma cota de Brun–Titchmarsh, independentemente de sua origem \(b_j(a)+k\delta w\). Em seguida conte os primos \(a\) nos intervalos de comprimento \(\delta H\). Levando primeiro \(p\) ao infinito e depois a malha a zero, a soma superior de Darboux introduz o fator
\[
 \int_0^1\int_0^2(\tau^{j+1}-v)_+\,dv\,d\tau=\frac1{2(2j+3)}.
\]
[Montgomery e Vaughan, *The large sieve*](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Defina \(\alpha_j=(2j+1)/(4j+6),\ \beta_j=1/(4j+6)\). Para
\[
 H\sim c\,p^{\alpha_j}(\log p)^{2/(2j+3)}
\]
temos \(\log H\sim\alpha_j\log p,\ \log w\sim\beta_j\log p\), e portanto
\[
 J_j/p\le\left(\frac{2}{(2j+3)\alpha_j\beta_j}+o(1)\right)c^{2j+3}.
\]
Em particular, com \(j=1,\ c=1/5\), esse limite superior é \(40/(3\cdot5^5)<1/20\). Se o candidato for um encontro triplo, o resíduo canônico de \(W_z(p)+D-L_1(p)\) módulo \(p\) deve então ser **par e no máximo \(p/20\)**. Para cada \(\varepsilon>0\) pode-se fixar um grau \(j\) com \(\alpha_j>1/2-\varepsilon\), e escolher \(c>0\) para qualquer fração positiva prescrita do módulo. Isso aumenta a largura \(H=\sqrt p-z\) da camada corrigida. O ponto de parada \(z\) do crivo ainda é assintótico a \(\sqrt p\). Como \(B\sim p/\sqrt{\log p}\), todas as condições sobre \(z\) valem em altura suficiente.

## Uma tangente para os dois primos vizinhos

Se \(u<p<v\) são primos consecutivos, tome \(s_0=\sqrt u,\ z=s_0-H\) com o mesmo \(c=1/5\) e \(H\sim c p^{3/10}(\log p)^{2/5}\). Para \(x=u,v\), use como correção \(L(x)\) a soma de \(x-ab\) sobre o mesmo conjunto de pares primos \(z<a\le b,\ a+b\le2s_0\). Cada par selecionado tem \(ab\le u\). Se \(E=0\), os resíduos canônicos
\[
 R_u=(W_z(u)+D-p-L(u))\bmod u,\qquad
 R_v=(W_z(v)+D-L(v))\bmod v
\]
coincidem com os restos omitidos \(J(u),J(v)\) para \(p\) suficientemente grande.

De fato \(g=v-u=O(p^{21/40})=o(H^2)\), de modo que \(\sqrt v-s_0=o(H)\). Num par omitido até \(x\), o primeiro fator pertence a \((z,\sqrt v]\) e \(b>2s_0-a\). A largura em \(b\) é no máximo \(((s_0-a)^2+g)/a\) e o peso é no máximo \(H^2+g\) em altura suficiente. A estimativa retangular anterior mantém sua constante \(4+o(1)\), pois o primeiro intervalo mede \((1+o(1))H\) e o segundo tem comprimento máximo \((1+o(1))H^2/s_0\). Com \(c=1/5\), essa cota retangular dá \(J(x)/x\le16/375+o(1)<1/20\). Cada \(J(x)\) é par. O número de pares omitidos até \(v\) é \(O(H^3/(s_0\log^2 p))\), pela mesma contagem sem o peso. Como cada parcela \((x-ab)_+\) cresce entre os dois extremos por no máximo \(g\), uma coincidência exige
\[
 0\le R_v-R_u\ll (v-u)\frac{p^{2/5}}{(\log p)^{4/5}}
             \ll\frac{p^{37/40}}{(\log p)^{4/5}}.
\]
Em altura finita, basta usar os candidatos da roda de [Camada final](CamadaFinal.md), reter apenas os pares fora da tangente e somar \((v-ab)_+-(u-ab)_+\) para obter uma cota inteira superior para a diferença. [Baker, Harman e Pintz, Teorema 1](https://doi.org/10.1112/plms/83.3.532)

## Controles finitos do teste central

O verificador usa \(j=1,\ c=1/5\), com arredondamento inteiro e os ajustes necessários para \(z^2\ge B,\ z^3\ge p\). Nos vinte cortes inferiores arquivados, 28 passa e os 19 encontros falsos são excluídos. Em onze cortes, \(W_z\) foi recalculada por crivo desde \(B+1\). Nos nove restantes, o resíduo foi reconstruído a partir do excesso arquivado e da camada de semiprimos. A cota inteira da roda para a parte fora da tangente fica em até \(p/20\) nos vinte cortes. Em treze deles, a cota da roda para a camada inteira já excedia ou igualava \(p\).

No maior corte, \(p=106016100865679,\ z=10283462\), a largura inteira é \(12950\). A parte incluída pesa \(57546531771793158\), enquanto a parte omitida pesa \(10554411718\), com cota de roda \(142987610704\). O resíduo \(67259674414921\) ultrapassa essa cota. O controle verifica o teste central. A afirmação sobre vizinhos e a estimativa de grau geral são as demonstrações analíticas acima. Obter uma violação da condição necessária para todo candidato desconhecido continua em aberto. [Verificador do teste central](conferir_tangente.py)
