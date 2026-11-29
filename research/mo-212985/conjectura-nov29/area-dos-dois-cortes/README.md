# Área das lacunas primas em um encontro dos três prefixos

Sejam \(P(x)\) a soma dos primos até \(x\), \(T(t)=t(t+1)/2\) e \(C(B)=T(B)-P(B)\). Num encontro triplo \(Y=P(p)=C(B)=T(t)\), escreva \(i=\pi(p)\), \(U=P(B)\), \(h=B-t\) e \(L=\log B\). Ponha
\[
 I_p=\sum_{n=1}^{p-1}\pi(n), \qquad S=p i-2P(p).
\]
Em todo possível **segundo encontro**, a área \(I_p\) e o defeito \(S\) satisfazem
\[
\boxed{\quad h^2<T(B)-I_p=U-S
                    <U\min\!\left\{\frac1{40},\frac{\log L}{2L}\right\}.\quad}
\]
Em particular \(39U/40<S<U\). Nenhum dos inteiros \(U,S\) divide o outro, e o denominador reduzido de \(S/U\) é pelo menos 41. Se compartilham a mesma parte livre de quadrados, \(U\) tem um divisor quadrado de pelo menos \(6400\). Assim, um \(U\) livre de quadrados exclui a igualdade das duas classes. As cotas valem para um encontro isolado. [Problema original](https://mathoverflow.net/questions/212985) · [Fronteira verificada](../cruzamentos-triangulares-primos/README.md)

Se a área genuína \(I_p\) tem a mesma parte livre de quadrados que \(T(B)\), então \(T(B)\) tem um divisor quadrado de pelo menos \(6\,100\,900\) e \(v_2(T(B))\) é par.

## Identidade das lacunas e controle do excesso

Se \(p_j\) é o \(j\)-ésimo primo, a contagem é constante e igual a \(j\) em \([p_j,p_{j+1})\). Somando primeiro nas lacunas, e depois somando por primo em ordem inversa, obtemos
\[
 I_p=\sum_{j=1}^{i-1} j(p_{j+1}-p_j)
     =\sum_{q\le p,\ q\ {\rm primo}}(p-q)=p i-P(p).
\]
Em particular, com \(K=B t-p i\), a igualdade tripla dá
\[
 T(B)-I_p=U-S=T(h)+t+K.
\]
Para qualquer encontro inferior genuíno \(Y=C(B)=T(t)\), escolha o primo canônico \(p\) e faça \(E=P(p)-Y\). Sem supor \(E=0\), as mesmas expressões obedecem às identidades assinadas
\[
 T(B)-I_p-\bigl(T(h)+t+K\bigr)=E
   =U-S-\bigl(T(B)-I_p\bigr).
\]
A igualdade de duas expressões para a área distingue o excesso zero. O sinal ou tamanho de uma área isolada continua compatível com um erro positivo. Em \(B=34,t=29,p=59\), por exemplo, \(I_p=563\), \(T(B)-I_p=32\), \(U-S=37\) e \(T(h)+t+K=27\). As duas diferenças recuperam o excesso 5. Em \(B=9,t=7,p=11\), ambos os excessos calculados são zero.

## A área fica mais de \(h^2\) abaixo de \(T(B)\)

Escreva \(\ell=\log p\), \(\delta=\ell-L\) e \(z=1/L\). A fronteira usada na nota anterior dá \(L>31.4\) e \(p/B>0.97\sqrt\ell\). Assim \(\delta>5/3\), pois \(e^{10/3}<0.97^2\cdot31.4\). Para \(w=\log x\), use \(J_2(w)=2P(x)/x^2\) e \(\mu(w)=x\pi(x)/(2P(x))-1\). A margem larga anterior é
\[
\tfrac1{2w}+\tfrac5{4w^2}+\tfrac{3.5}{w^3}
  <\mu(w)<\tfrac1{2w}+\tfrac5{4w^2}+\tfrac6{w^3}.
\]
A identidade \(P(p)=T(t)\) dá \(pi/(Bt)=((t+1)/B)(1+\mu(\ell))\). [Separação dos cortes](../ranks/ThreeRankDirections.md) · [Margem para \(\mu\)](../crivo-do-posto-superior/README.md)

Ponha \(\beta=1-\tfrac12 z-\tfrac38 z^2-\tfrac25 z^3\). Temos \(B>100L^3\), pois \(e^L>L^8/8!\). Usando \((t+1/2)^2/B^2=1+1/B+1/(4B^2)-J_2(L)\), o quadrado de \(\beta-1/(2B)\) excede o lado direito por mais que \(3z^3/40-2/B>0\). Esse é o termo cúbico da diferença, e os termos polinomiais de grau maior são positivos pelas cotas inferiores de Axler. Assim \((t+1)/B<\beta\). Por outro lado, o quadrado de \(1-\tfrac12 z-\tfrac12 z^2\) é inferior à mesma expressão para \((t+1/2)^2/B^2\), com margem superior a \(z^2(1/4-z-1.575z^2)>0\). Logo
\[
 t/B>0.98,\qquad  h/B<0.52/L .
\]
Em ambos os cálculos os termos comparados antes de quadrar são positivos. [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf#page=3)

Com \(M=1+(5/3)z\), a margem superior de \(\mu(\ell)\) é menor que \(\tfrac12 z/M+\tfrac54 z^2/M^2+6z^3/M^3\). Para provar \(pi/(Bt)<1-z^2/7\) basta então mostrar
\[
 (1-z^2/7)M^3-\beta\left(M^3+\tfrac12 zM^2+\tfrac54 z^2 M+6z^3\right)>0.
\]
A expressão dividida por \(z^2\) é
\[
 \frac{11}{168}-\frac{10579 z}{5040}+\frac{371323 z^2}{30240}
      +\frac{55199 z^3}{6048}+\frac{1523 z^4}{270}.
\]
A derivada é negativa em \(0\le z\le5/157\) e a margem no extremo maior é \(5228713103/459325339956>0\). Segue que
\[
K>\frac{0.98 B^2}{7L^2}>\frac{0.52^2 B^2}{2L^2}>\frac{h^2}{2}.
\]
Somar \(T(h)+t>h^2/2\) prova a cota inferior anunciada. Em particular, esta estimativa também melhora \(1-pi/(Bt)>1/(10L^2)\) para \(1-pi/(Bt)>1/(7L^2)\).

## A área fica menos de \(U/40\) abaixo de \(T(B)\)

As cotas recíprocas de Axler dão \(Y/U>L-1.52\) nesta faixa. A comparação anterior das massas dá
\[
 \delta < \tfrac12\log L+
             \frac{\tfrac14\log L-\tfrac34+\tfrac1{8L}}{L-\tfrac12}
          < \tfrac12\log L+0.01 .
\]
Para a última desigualdade, \(\tfrac14\log L-0.01L-0.745+1/(8L)\) é negativa em \(L=31.4\) e decresce depois desse ponto. Use também \(\ell>L+1.6\). [Cota recíproca da massa inferior](../distancia-produtos/README.md) · [Comparação dos logaritmos](../crivo-do-posto-superior/README.md)

Com \(d_0=\tfrac12\log L+0.01\), a cota inferior de \(\mu(\ell)\) dá
\[
\begin{aligned}
 1-\frac S U
   &<1-(L-1.52)\left(\frac1\ell+\frac{2.5}{\ell^2}+\frac7{\ell^3}\right)\\
   &=\frac{\delta-0.98}{\ell}
       +\frac{2.5(\delta+1.52)-7}{\ell^2}
       +\frac{7(\delta+1.52)}{\ell^3}\\
   &< F(L):=\frac{d_0-0.98}{L+1.6}
       +\frac{2.5(d_0+1.52)-7}{(L+1.6)^2}
       +\frac{7(d_0+1.52)}{(L+1.6)^3}.
\end{aligned}
\]
Todos os numeradores são positivos. Cada uma das três parcelas de \(F\) decresce para \(L\ge31.4\). Na primeira e na segunda, os sinais das derivadas seguem de \(1.47+0.8/L<\tfrac12\log L\) e \(7.6+2/L<2.5\log L\), respectivamente. A terceira decresce por \(0.5(1+1.6/L)<3(0.5\log L+1.53)\). O limite \(\log(31.4)<3.45\) dá \(F(31.4)<39223/1597200<1/40\).

Para a outra margem superior, troque os denominadores \(L+1.6\) por \(L\). Depois do primeiro termo \((\tfrac12\log L-0.97)/L\), as duas parcelas somam menos que \(0.97/L\), pois
\[
 \frac{1.25\log L}{L}+\frac{3.5\log L+10.71}{L^2}<0.97.
\]
Cada termo do lado esquerdo decresce em \(L\ge31.4\) e a substituição \(L=31.4,\ \log L<3.45\) verifica o sinal. Portanto \(F(L)<\log L/(2L)\).

As expansões das massas e do produto \(pi/(Bt)\) dão ainda
\[
\frac{T(B)-I_p}{h^2}=\log L-2+O\!\left(\frac{(\log L)^2}{L}\right)
\]
quando \(B\) cresce por encontros genuínos. De fato, \(T(B)-I_p=T(h)+t+K\), \(h/B=1/(2L)+O(1/L^2)\) e \(K/B^2=(\tfrac14\log L-\tfrac58)/L^2+O((\log L)^2/L^3)\), usando \(t/B=1+O(1/L)\). [Expansão do produto cruzado](../crivo-do-posto-superior/README.md)

## Consequências para as classes quadráticas

Caso \(U\) e \(S\) tenham a mesma parte livre de quadrados, escreva \(U=D_0 m^2,\ S=D_0 n^2\), com \(m>n\ge1\). Se \(m\le79\), teríamos \(S/U\le(78/79)^2<39/40\). Assim \(m\ge80\).

Mais geralmente, ponha \(G=\gcd(U,S)\), \(U/G=d_a u^2\), \(S/G=d_b v^2\) e \(D=\operatorname{sf}(US)=d_a d_b\). Sem limite em \(G\), a integridade da diferença e a margem do produto implicam
\[
 \frac UG>\frac{2L}{\log L},\qquad
 \frac SG>\frac{39 L}{20\log L},\qquad
 \min(u,v)^2>\frac{39 L}{20D\log L}.
\]
De fato \(1\le(U-S)/G\) e \(1-S/U<\log L/(2L)\), enquanto \(d_a,d_b\le D\). Para \(D\) fixo, limitar uma só das duas raízes quadradas reduzidas já confina toda a família a uma altura finita, mesmo quando as classes individuais das massas variam.

Há também uma condição módulo \(p\) para essa classe do produto. Como \(p>5B>t+1\), temos \(p\nmid Y\). Também \(p\nmid U\), pois \(2U=h(B+t+1)\) e ambos os fatores são menores que \(p\). Assim \(S\equiv-2Y\pmod p\) é não nulo, e
\[
\left(\frac{D}{p}\right)=\left(\frac{-2UY}{p}\right).
\]
Uma classe fixa pode falhar nesse teste, inclusive quando \(U\) tem divisores quadrados grandes. As margens e as condições de fatoração acima deixam em aberto um encontro isolado compatível com elas.

Para comparar diretamente a área \(I_p\) e o segundo total triangular \(T(B)\), use \(T(B)/U>L-0.52\). Assim
\[
0<1-\frac{I_p}{T(B)}
   < \frac{1}{40(L-0.52)},\qquad
1-\frac{I_p}{T(B)}<\frac{\log L}{2L(L-0.52)}.
\]
Se \(T(B)=D_0 m^2\) e \(I_p=D_0 n^2\), com \(m\le2469\), o lado esquerdo seria pelo menos \(1-(2468/2469)^2>1/[40(31.4-0.52)]\). Logo \(m\ge2470\). Além disso \(I_p\) é sempre ímpar para \(p\ge3\), pois a lacuna inicial de 2 a 3 tem contribuição 1 e cada lacuna posterior é par. Portanto \(D_0\) é ímpar e \(v_2(T(B))\) é par.

Com \(G'=\gcd(T(B),I_p)\), escreva \(T(B)/G'=d'_a u'^2,\ I_p/G'=d'_b v'^2\) e \(D'=d'_a d'_b\). A diferença dos quocientes é um inteiro positivo. Como \(I_p/T(B)>39/40\), a segunda margem dá
\[
\min(u',v')^2>\frac{39 L(L-0.52)}{20D'\log L}.
\]
Esse crescimento exige raízes quadradas reduzidas de ordem \(L/\sqrt{D'\log L}\) nos produtos que usam diretamente a soma ponderada das lacunas.

Como \(I_p\equiv-Y\pmod p\) e \(p\nmid T(B)Y\), a classe \(D'\) também satisfaz \(\bigl(\frac{D'}p\bigr)=\bigl(\frac{-T(B)Y}p\bigr)\). Em particular, a igualdade das classes de \(T(B)\) e \(I_p\) exige que \(-\operatorname{sf}(T(B)Y)\) seja um quadrado não nulo módulo o primo terminal.

O verificador reproduz as comparações racionais e calcula diretamente as áreas dos dois controles usando os primos até 59. Lean 4.33.1 verificou as duas identidades assinadas, a cota do denominador e as duas consequências para raízes quadradas, com os axiomas usuais. As margens analíticas são hipóteses nas consequências formalizadas. [Verificador](check_area.py) · [Núcleo Lean](GapArea.lean)

```text
python -B check_area.py
lean GapArea.lean
```
