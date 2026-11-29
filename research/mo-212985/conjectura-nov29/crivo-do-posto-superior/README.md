# Os defeitos da média nos dois cortes reais

Escreva \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\ {\rm primo}}q\), \(C(B)=T(B)-P(B)\) e
\[
S(x)=x\pi(x)-2P(x).
\]
Em um encontro triplo \(Y=T(t)=C(B)=P(p)\), com \(p\) primo e \(B\) o último não primo, ponha \(U=P(B)\), \(k=\pi(B)\) e \(i=\pi(p)\). Defina
\[
R=\frac{U S(p)}{Y S(B)}=\frac ad
\]
em termos mínimos, com \(d>0\). Em **qualquer possível segundo encontro**, valem
\[
 \frac{16}{17}<R<1-\frac{5}{4\log B}, \qquad d\ge18.
\]
Além disso, com \(G=\gcd(U,S(B))=\gcd(U,Bk)\), valem
\[
\begin{split}
 &p\ \bigg|\ \frac{a Bk+(d-a)(B-t)(B+t+1)}{G},\\
 &d\,\frac UG>\frac{25p}{51},\qquad
 \frac{Y}{\gcd(Y,iU/G)}\ \bigg|\ d.
\end{split}
\]
Essas restrições usam um único encontro e permitem quaisquer fatorações nas duas massas. Por exemplo, para um limite \(d\le M\), excluem todo corte com \(U/G\le25p/(51M)\), ou com \(Y/\gcd(Y,iU/G)>M\). No encontro conhecido \(28\), \(S(p)=-1\) e \(R=-17/56\). [Problema original](https://mathoverflow.net/questions/212985) · [Fronteira verificada](../cruzamentos-triangulares-primos/README.md)

O produto cruzado dos próprios índices satisfaz ainda
\[
0<\frac{p i}{B t}<1-\frac{1}{10(\log B)^2},
\]
e \(1-pi/(Bt)=(\tfrac14\log\log B-\tfrac58)/(\log B)^2+O((\log\log B)^2/(\log B)^3)\) quando \(B\) cresce por encontros genuínos.

## Comparação analítica da razão

Use \(L=\log B\), \(\ell=\log p\), \(\delta=\ell-L\), \(r=\ell/L\) e \(z=1/L\). A fronteira dá \(L>31.4\) em um eventual segundo encontro. As estimativas explícitas nos cortes de um encontro dão \(p>5B\), logo \(\delta>8/5\). Para \(w=\log x\), defina
\[
J_1(w)=\pi(x)/x,\quad J_2(w)=2P(x)/x^2,\quad
\mu(w)=S(x)/(2P(x))=J_1(w)/J_2(w)-1.
\]
Então \(R=\mu(\ell)/\mu(L)\). A igualdade das massas dá
\[
e^{2\delta}=\frac{1+1/B-J_2(L)}{J_2(\ell)}.
\]
Os limites inferiores de Axler dão \(1+1/B-J_2(L)<1-1/L\), pois \(1/B<1/(2L^2)\). Também \(1/J_2(\ell)<\ell-1/2+1/(4\ell)\). Multiplicando e usando \(\delta>8/5\), obtemos
\[
\frac{e^{2\delta}}L<1+\frac{\delta-3/2+1/(4\ell)}L.
\]
Tomar logaritmos, usar \(\log(1+x)<x\) e resolver para \(\delta/L\) dá
\[
r<1+\frac{\tfrac12\log L-\tfrac{3}{4L}+\tfrac1{8L^2}}{L-\tfrac12}.
\]
O quociente à direita decresce para \(L\ge31.4\). Com efeito, o numerador excede \(1.6\), enquanto a sua derivada vezes \(L-\tfrac12\) é menor que \(\tfrac12+\tfrac{3}{4L}<0.53\). Os valores racionais \(1.0551\) e \(1.0534\) majoram \(r\) para \(L\ge31.4\) e \(L\ge33\), respectivamente. Em particular, para \(31.4\le L<33\), ambos os argumentos \(L,\ell\) pertencem a \([31.4,35]\). [Separação dos cortes](../ranks/ThreeRankDirections.md) · [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf#page=3)

Para \(s=1/w\), as seguintes duas margens são suficientes:
\[
 \tfrac12s+\tfrac54s^2+c_-s^3 < \mu(w) <
 \tfrac12s+\tfrac54s^2+c_+s^3,\qquad
\begin{array}{c|cc}
w &c_-&c_+\\ \hline
w\ge31.4&3.5&6\\
31.4\le w\le35&4.4&5.5.
\end{array}
\]
Para a primeira linha, escreva \(J_2(w)=s+\tfrac12s^2+\tfrac12s^3+Ks^4\) com \(0.30<K<1.325\) pelos Teoremas 1.1 e 1.2. As Proposições 3.6 e 3.11 dão
\[
J_1(w)=s+s^2+2s^3+A_3s^4+A_4s^5+A_5s^6+A_6s^7+A_7s^8
\]
entre os polinômios cujos vetores \((A_3,\ldots,A_7)\) são \((5.85,23.85,119.25,715.5,5008.5)\) e \((6.15,24.15,120.75,724.5,6601)\). Cruze as desigualdades propostas com \(J_2(w)/s>0\). Na margem inferior, a primeira diferença não nula é \((4.525-4.375)s^3\), e todos os coeficientes restantes são positivos. Na margem superior, depois de dividir por \(s^3\), o limite inferior é
\[
 1.025-20.375s-117.375s^2-722.7s^3-6601s^4>0
\]
em \(s\le5/157\). [Axler, Proposições 3.6 e 3.11](https://arxiv.org/pdf/1703.08032)

Para a segunda linha, basta substituir o intervalo de \(K\) por \((0.66,0.94)\). Para provar a substituição, use \(v=30\), \(\varepsilon=6\cdot10^{-7}\) e \(f(w)=s+\tfrac12s^2+\tfrac12s^3+\tfrac34s^4+\tfrac32s^5\). A tabela de Fiori, Kadiri e Swidinsky dá \(|\vartheta(x)-x|/x<\varepsilon\) para \(x\ge e^v\). Some \(2x/\log x\) contra \(d\vartheta(x)\) entre \(e^v\) e \(e^w\), depois divida por \(e^{2w}\). Com \(E=e^{-2(w-v)}\), a integração por partes de \(d(\vartheta(x)-x)\) dá os erros de fronteira \(2\varepsilon/w+2E\varepsilon/v\). O integral custa no máximo \((1-E)\varepsilon/v\), pois a derivada de \(2x/\log x\) é menor que \(2/v\). A soma é menor que \(3.01\varepsilon/v\) usando \(E<1/16<2(w-v)/w\). Como \(f'(w)+2f(w)=2/w-7.5/w^6\), o erro de truncamento na parcela suave fica em \([0,3.75/v^6]\). O desvio inicial na faixa explícita de Axler é, em módulo, no máximo \(0.525/v^4\), propagado pelo fator \(E\). Multiplique as três margens por \(w^4\). Para a primeira use que \(w^4E\) decresce e \(E<1/16\) a partir de \(31.4\). Para as outras use \(w\le35\). Obtém-se \(0.66<K<0.94\). No novo cruzamento polinomial, a margem inferior, dividida por \(s^3\), excede \(-0.365+20.555s>0\). A superior excede \(0.885-20.445s-117.175s^2-720.87s^3-6601s^4>0\). [Fiori, Kadiri e Swidinsky, Tabelas 1 e 2](https://arxiv.org/pdf/2206.12557#page=15) · [Comparações racionais](check_rank_slack.py)

Das duas margens, o limite superior para \(1-R\) é
\[
 Q(r,z)=1-\frac{1+(5/2)z/r+2c_-z^2/r^2}{r(1+(5/2)z+2c_+z^2)} .
\]
Ele cresce com \(r\ge1\). Também cresce com \(z\ge0\), porque o quociente antes da subtração é uma média ponderada das três razões de coeficientes \(1,\ 1/r,\ c_-/(c_+r^2)\), dividida ainda por \(r\). Aumentar \(z\) troca peso para os coeficientes de grau maior, cujas razões são menores. Para \(31.4\le L<33\), avalie \(Q\) em \(r=1.0551,\ z=5/157\) com a margem estreita. Para \(L\ge33\), use \(r=1.0534,\ z=1/33\) com a margem larga. As duas cotas racionais são menores que \(1/17\).

Para a positividade, use \(r>1+(8/5)z\) e a margem larga para ambas as pontas. Em particular
\[
  1-R >
  1-\frac{1+(5/2)z+12z^2}{(1+(8/5)z)(1+(5/2)z+7z^2)}
  >\frac{(8/5)z-5z^2}{(1+(8/5)z)(1+(5/2)z+7z^2)}
  >\frac54 z.
\]
O último coeficiente se confirma em \(z=5/157\) usando o menor numerador e o maior denominador. Como \(d-a\) é inteiro positivo, \(1-R<1/17\) dá \(d\ge18\). Assintoticamente \(\delta=\tfrac12\log L+O(\log L/L)\) pela igualdade das massas e os dois primeiros termos para \(J_2\). As margens demonstradas então dão \(1-R=(\log L)/(2L)+O((\log L)^2/L^2)\).

## A congruência no primo terminal

Ponha \(U_0=U/G,\ S_0=S(B)/G\). Da definição de \(R\) e da igualdade triangular,
\[
dU_0\,p i=(2dU_0+aS_0)Y.
\]
Como \(p>5B>t+1\) e \(2Y=t(t+1)\), \(p\nmid Y\). Portanto \(p\mid 2dU_0+aS_0\). Usando \(S(B)=Bk-2U\) e \(2U=(B-t)(B+t+1)\), resulta a congruência declarada. Como \(Y\mid dU_0 i\), resulta também o divisor necessário de \(d\). Finalmente, \(S(B)/U=2\mu(L)<1/25\) pela margem larga, e \(0<a<d\). Assim
\[
 p\le 2dU_0+aS_0<\frac{51}{25}\,dU_0 .
\]

O mesmo teste fornece \(p\nmid a(d-a)\). De fato \(p\nmid U_0\), pois os dois fatores de \(2U\) são menores que \(p\). Se \(p\mid a\), a primeira congruência dá \(p\mid d\). Se \(p\mid d-a\), a segunda dá \(p\mid aBk\), impossível porque \(B,k<p\) e \(p\nmid a\).

Há ainda uma obstrução quando se fixa a classe quadrática do produto. Defina \(D=\operatorname{sf}(S(p)S(B)YU)\). Temos
\[
 v_p(d)=v_p(S(B))\le1.
\]
De fato, \(p\nmid S(p)\), pois \(S(p)\equiv-2Y\pmod p\), e também \(p\nmid YU\). A cota decorre de \(0<S(B)<Bk<B^2<p^2\). Se \(p\nmid D\), a valoração \(v_p(d)\) é par, portanto nula, e
\[
       \left(\frac Dp\right)=\left(\frac{-2US(B)}p\right).
\]
Isso segue de \(R\equiv-2U/S(B)\pmod p\), porque \(R\) tem a mesma classe quadrática racional de \(D\). Em particular, para uma classe \(D\) fixa e \(p>D\), um fator \(p\) de \(S(B)\) ou uma desigualdade entre os dois símbolos exclui um encontro naquela classe.

## O produto cruzado do primo pelo seu posto

A igualdade superior dá exatamente
\[
\frac{pi}{Bt}=\frac{t+1}{B}\,(1+\mu(\ell)).
\]
Com \(b_0=1-\tfrac12z-\tfrac38z^2\), temos \((t+1)/B<b_0\). Para ver isso, use \((t+\tfrac12)^2/B^2=1+1/B+1/(4B^2)-J_2(L)\). O quadrado de \(b_0-1/(2B)\) excede o lado direito por mais de \(7z^3/8-2/B>0\), pois \(B>3 L^3\), consequência de \(e^L>L^6/720\). Os termos comparados antes de quadrar são positivos.

Ponha \(M=1+\tfrac85 z\). Como \(\delta>8/5\), a margem superior larga dá \(\mu(\ell)<\tfrac12z/M+\tfrac54 z^2/M^2+6z^3/M^3\). Portanto é suficiente mostrar
\[
 \left(1-\tfrac1{10}z^2\right)M^3-
 b_0\left(M^3+\tfrac12 z M^2+\tfrac54 z^2 M+6z^3\right)>0.
\]
Dividindo por \(z^2\), a diferença é \(0.075-2.5075 z+9.86875 z^2+4.6064 z^3\). Em \(0<z\le 5/157\) ela decresce e é positiva no extremo maior. A expansão mais precisa segue de \((t+1)/B=1-\tfrac12 z-\tfrac38 z^2+O(z^3)\) e \(\mu(\ell)=\tfrac12 z+(\tfrac54-\tfrac14\log L)z^2+O((\log L)^2 z^3)\), usando a expressão anterior para \(\delta\). [Verificação racional](check_rank_slack.py)

## Separação entre o posto real e o alvo triangular

Suponha apenas \(Y=C(B)=T(t)\) e escolha \(p\) como o primeiro primo com \(W=P(p)\ge Y\). Assim \(E=W-Y\) pertence a \([0,p)\). Para \(Z=Y,W\), defina
\[
R_Z=\frac{U(pi-2Z)}{S(B)Z},\qquad d_Z=\operatorname{den}(R_Z).
\]
Em particular, o numerador de \(R_W\) usa o defeito da média no corte primo real. A diferença exata é
\[
R_Y-R_W=\frac{U pi\,E}{S(B)Y W}.
\]
Se \(E>0\), a separação de racionais exige
\[
E \ge \frac{S(B)Y W}{U pi\,d_Yd_W}.
\]
Logo, para qualquer \(c<1/4\) fixo, em altura suficiente a condição \(d_Y d_W\le c\,B/(\log B)^{3/2}\) **implica** \(E=0\). Com efeito, as estimativas dos prefixos dão \(p\sim B\sqrt L\), \(pi\sim B^2\), \(Y W\sim B^4/4\), e \(S(B)/U\sim1/L\). Se \(E>0\), obtemos \(d_Yd_W>(1/4-o(1)) B/L^{3/2}\). Em \(B=34\), \(Y=435\) e \(W=440\), os denominadores \(2349\) e \(99\) dão um controle exato com erro positivo.

O programa verifica as constantes por frações exatas e usa dois cruzamentos genuínos para controlar as identidades. O Lean 4.33.1 verifica o produto cruzado, a congruência terminal, a expressão nos fatores inferiores e as consequências inteiras das duas margens. Os relatórios de axiomas listam apenas os axiomas usuais. As estimativas analíticas acima são usadas como hipóteses nas consequências formais. A razão \(R\) ainda pode ter denominador arbitrariamente grande, e os símbolos podem concordar para uma classe fixa. [Verificador](check_rank_slack.py) · [Núcleo Lean](RankSlack.lean)

```text
python -B check_rank_slack.py
lean RankSlack.lean
```
