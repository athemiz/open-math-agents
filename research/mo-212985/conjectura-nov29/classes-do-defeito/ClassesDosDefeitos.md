# Classes quadráticas na progressão do defeito de postos

Num encontro \(T(t)=P(p)=C(B)>28\), escreva \(i=\pi(p)\) e \(j=B-\pi(B)\). Ponha \(D=t-j\), \(H=2jD-i^2\) e \(H_r=H+rj\). Os valores \(H_0,H_1,H_2\) são os defeitos com numeradores \(2D,2D+1,2D+2\), respectivamente. A classe quadrática de um inteiro positivo é sua parte livre de quadrados.

**Entre \(H_0,\ldots,H_{48}\), há no máximo um par que partilha uma classe quadrática.** Mais geralmente, com \(L=\log B\) e \(W=L-9/4\), a afirmação vale até \(H_M\) sempre que \(M\) for um inteiro positivo e
\[
                 M^5 W^4\le 4(101/100)^2 j.                    \tag{1}
\]
Isso dá pelo menos \(M\) classes distintas num bloco de \(M+1\) translações do numerador, com \(M\) da ordem de \(B^{1/5}/(\log B)^{4/5}\). Os índices \(i,j,t\) são fixos em toda a progressão.

## Uma cota efetiva no primeiro termo

No encontro ponha \(d=2D+1\), \(N=j/d\), \(I=i/d\), \(S=N-I^2\). As estimativas dos postos, obtidas nos dois cortes genuínos, dão
\[
 N>233/8,\quad N+9/4<L,\quad
 \left|S+\tfrac14+(S+\tfrac12)^2/I^2-\tfrac12\log N\right|
 <(9+0.3\log N)/N .
\]
A desigualdade do produto dos postos dá \(S>0\). Usamos essas estimativas, que já valem acima do corte inferior anterior a \(47{,}700{,}000{,}000{,}000\). [Estimativa (1) para o numerador ímpar](../ranks/PrimitiveDeterminant.md) · [Fronteira atual](../cruzamentos-triangulares-primos/Range2684.md)

Se \(S\le1.0104\), então \(I^2>233/8-1.0104\). Como \(3.3714<\log(233/8)<3.372\), o membro dentro do módulo é menor que
\[
 1.2604+\frac{1.5104^2}{233/8-1.0104}-\frac{3.3714}{2}<-0.3441 .
\]
O raio à direita é decrescente em \(N>233/8\) e fica abaixo de \(0.34375\). Logo \(S>1.0104\). Temos \(H+j=d^2S=j^2 S/N^2\), \(j>0.96B\) pela estimativa explícita \(\pi(B)/B<1.04/L\) e \(j>2500 L^2\), pois \(e^L/L^2\) é crescente para \(L>31\). A subtração de \(j\) custa menos que \(0.0004j^2/W^2\). Portanto
\[
                     H>\frac{101}{100}\frac{j^2}{W^2}.        \tag{2}
\]
[Estimativas de contagem usadas nas células de postos](../ranks/ThreeRankDirections.md) · [Axler, Corolário 3.7](https://arxiv.org/abs/1703.08032)

Com \(B_*=47{,}700{,}000{,}000{,}000\), temos \(B>B_*\) pela fronteira, \(31<\log B_*<31.5\), e \(B/(\log B-9/4)^4\) é crescente na faixa. Assim \(48^5(117/4)^4<4(101/100)^2(24/25)B_*\) prova (1) para \(M=48\). O verificador usa apenas frações nos limites numéricos.

## Unicidade de um par no bloco

Se \(0\le r<s\le M\), escreva \(\delta=s-r\). Quando \(H_r,H_s\) partilham a classe \(u\), os dois números são \(u x^2,u y^2\) com \(x,y\) inteiros positivos. Logo
\[
 q=(\sqrt{H_s}-\sqrt{H_r})^2=u(y-x)^2\in\mathbb Z_{>0},\qquad
 c=\frac{q}{\delta^2}=\frac{j^2}{(\sqrt{H_s}+\sqrt{H_r})^2}.
\]
Reciprocamente, a integralidade de \(q\) implica que \(\sqrt{H_r H_s}\) é racional e, portanto, inteiro. Assim identifica exatamente um par na mesma classe.

Todos os \(c\) do bloco estão entre \(j^2/[4(H+Mj)]\) e \(j^2/(4H)\), numa faixa de comprimento
\[
 \frac{Mj^3}{4H(H+Mj)} < \frac{M W^4}{4(101/100)^2 j}\le \frac1{M^4}.
\]
Para os pares partilhados, \(c\) tem denominador reduzido no máximo \(M^2\). Dois valores racionais distintos teriam distância ao menos \(1/M^4\). Logo todos os pares partilhados têm o mesmo \(c\).

A soma e a diferença das raízes dão a identidade
\[
     \frac{j^2}{c}=4H+2j(r+s)-c\delta^2 .
\]
Para dois pares com o mesmo \(c\), segue \(2j(r+s-r'-s')=c(\delta^2-\delta'^2)\). Pela cota \(c<W^2/[4(101/100)]\) e por (1), \(cM^2<(101/100)j/(M^3 W^2)<2j\). Isso força \(r+s=r'+s'\), depois \(\delta=\delta'\) e finalmente o mesmo par.

Em particular, os três defeitos originais têm pelo menos duas classes. Para esses três, a prova direta por concavidade também é efetiva. Se compartilhassem \(u\), então \(2\sqrt{H_1/u}-\sqrt{H_0/u}-\sqrt{H_2/u}\) seria inteiro positivo. Pela cota da segunda derivada, está entre zero e \(j^2/(4\sqrt{u}H^{3/2})<W^3/(4j)<1\).

## Condições necessárias para um par

Para um par à distância \(\delta\), a classe comum \(u\) divide \(\delta j\) e satisfaz
\[
 u\le q<\frac{\delta^2 W^2}{4(101/100)},\qquad
                 q(q+4i^2)\equiv0\pmod j .                    \tag{3}
\]
A congruência segue de \(\delta^2j^2=q(4H_r+2\delta j-q)\) e \(H_r\equiv-i^2\bmod j\). Se \(v=\gcd(j,4i^2)\), todo rótulo \(q\) partilhado é múltiplo de \(\prod_{\ell\mid v}\ell^{\lceil v_\ell(v)/2\rceil}\). Se o menor múltiplo positivo dessa base exceder a cota de (3), o par fica excluído. Por exemplo, se \(\gcd(i,j)\) tiver um primo maior que \(M^2 W^2/[4(101/100)]\), todas as classes do bloco são distintas. [Identidades algébricas em Lean](../direcoes-do-encontro/AnchorDivisibility.lean)

Para termos adjacentes, \(u\mid\gcd(i,j)\), pois \(u\mid j\) e \(u\mid i^2\). Nos dois extremos dos três defeitos originais, a parte ímpar de \(u\) divide \(\gcd(i,j)\), e \(2\mid u\) implica \(i\) par. Em particular, se \(\gcd(i,j)=1\), qualquer par adjacente da tripla teria de consistir de quadrados, e o par extremo teria classe 1 ou 2. Se além disso \(j\) contém um primo \(\ell\equiv7\bmod 8\), as três classes são distintas. De fato, \(u x^2\equiv-i^2\bmod\ell\) exigiria que \(-1\) ou \(-2\) fosse resíduo quadrático em \(\ell\).

Mais geralmente, se \(\gcd(i,j)=1\), então \(\gcd(u,j)=1\), logo \(u\mid\delta\). Para cada primo ímpar \(\ell\mid j\), a mesma congruência exige \((u/\ell)=(-1/\ell)\), com os símbolos de Legendre. Assim, se algum \(\ell\mid j\) for congruente a \(-1\) módulo \(8\prod_{3\le q\le M, q\text{ primo}}q\), todas as \(M+1\) classes são distintas. Por reciprocidade quadrática, cada fator primo de \(u\) é então resíduo em \(\ell\), enquanto \((-1/\ell)=-1\).

Para obter uma contradição por esta via, seria preciso uma condição que obrigasse dois pares a partilhar classes no mesmo bloco. No encontro conhecido, \(i=j=5,t=7\) dá os defeitos \((-5,0,5)\), fora da faixa do argumento.

## Controles

O verificador compara o corte gravado, certifica as constantes racionais e calcula as classes partilhadas por multiplicação e raiz inteira em dois modelos com os mesmos polinômios de postos. Um tem um par adjacente de quadrados. O outro tem um par extremo de classe 2 e \(\gcd(i,j)=1\).

~~~text
python -B check_classes.py
~~~
