# Uma segunda condição quadrada nas duas extremidades de um encontro

Suponha que um prefixo primo e um não primo tenham o mesmo valor \(Y=P(p)=C(B)>0\). Ponha \(X=8Y+1\). No corte \(B\), ponha \(U=P(B)\) e \(G=\gcd(X,U)\). Para qualquer inteiro \(k\ge2\), use
\[
        n=k+2,\qquad e=(X-2kU)/G.
\]
Se \(Y\) também for triangular, então \(G\) é um quadrado. Além disso, **sempre que**
\[
                13-6n<e<13+6n,                                      \tag{1}
\]
**o inteiro \(n^2+4(e-1)\) é um quadrado**. O resto bruto \(4Y-kU=(Ge-1)/2\) pode ter valor absoluto grande nessa faixa. Para \(n\ge38\), a faixa admite apenas as possibilidades
\[
 \begin{split}
 e&=1,\\
 e&=1+j^2-nj \quad(1\le j\le6),\\
 e&=1+j^2+nj \quad(1\le j\le5).
 \end{split}
\]
Para \(n\) par os \(j\) precisam ser pares. Para qualquer \(n\ge4\), um valor que passa no teste quadrado em (1) ainda precisa passar por um teste exato de recorrência descrito abaixo.

## Descida primitiva

Mais geralmente, sejam \(H\) e \(d\) ímpares positivos tais que \(H^2>d^2X\). Use \(V=(H^2-d^2X)/8\), \(G=\gcd(d^2X,V)\) e \(e=(d^2X-2kV)/G\). A escolha \(H=2B+1,d=1\) dá \(V=U\). A escolha \(H=2p+1\) dá um teste na outra extremidade, para **cada** \(d\) ímpar que verifica a desigualdade. Para \(d=1\), temos \(V=C(p)\). Todas as quantidades são conhecidas antes de supor que \(X\) seja quadrado.

Se for quadrado, defina \(h=(H-d\sqrt X)/2,\ J=(H+d\sqrt X)/2,\ g=\gcd(h,J)\). São positivos, \(h,J\) têm paridades opostas e \(V=hJ/2\). Pondo \(u=h/g,v=J/g\), obtemos \(G=g^2\), pois \(\gcd((v-u)^2,uv/2)=1\). Temos
\[
               u^2+v^2-nuv=e,\qquad \gcd(u,v)=1,\qquad u+v=H/g .
\]
Uma troca de coordenadas ou a troca da raiz \(v\mapsto nu-v\) preserva a forma e o máximo divisor comum. Se \(e<0\), a descida chega a \(1\le a\le b\le na/2\). Com efeito, a outra raiz \((a^2-e)/b\) é positiva. Enquanto for menor que \(a\), diminua a menor coordenada com a troca. No fim escolha a menor das duas raízes que acompanham \(a\). Se \(a\ge2\), a coprimalidade dá \(b\ge a+1\). A função \(nab-a^2-b^2\) cresce em \(b\) até \(na/2\), logo
\[
             -e\ge (n-2)a(a+1)-1\ge6n-13 .
\]
Portanto (1) exige \(a=1\) e \(e=1+j^2-nj\), com \(1\le j\le n/2\).

Se \(e>0\), a outra raiz \((a^2-e)/b<a\) diminui o mínimo até aparecer um zero ou uma coordenada negativa. No eixo, a coprimalidade exige \(e=1\). No outro caso escreva a semente, até troca de coordenadas e sinal simultâneo, como \((-a,b)\) com \(1\le a\le b\). Se \(a\ge2\), então \(b\ge3\), e \(e=a^2+b^2+nab\ge13+6n\). Na faixa (1), resta \(a=1\) e \(e=1+j^2+nj\). O valor \(e=0\) é impossível: \(X\) ímpar implica que \(e\) é ímpar.

Daí \(n^2+4(e-1)\) é \(n^2\) ou \((n\pm2j)^2\). Quando \(n\) é par a troca de raiz conserva a paridade da coordenada trocada, e \(j\) é par. Para \(n\ge38\), no ramo negativo \(j=7\) já produz \(50-7n\le13-6n\) e o valor decresce até \(n/2\). No positivo, \(j=6\) produz \(37+6n>13+6n\). A semente coprima \((2,3)\) e a semente de sinais opostos \((-2,3)\) realizam os dois extremos de (1) na forma inteira. A conclusão sobre quadrados não se estende sistematicamente às extremidades: em \(n=80\), ambas dão números estritamente entre quadrados consecutivos.

Para obter uma condição fora da faixa (1), fixe \(m\ge1\) e escreva \(W=(m+1)(m+2)\). Se
\[
                   1-(n-2)W<e<1+(n+2)W ,
\]
algum dos \(m\) inteiros \(a^2(n^2-4)+4e\), \(1\le a\le m\), precisa ser quadrado. De fato, uma semente com \(a\ge m+1\) tem \(b\ge a+1\) por coprimalidade, dando \(-e\ge(n-2)a(a+1)-1\) no ramo negativo e \(e\ge(n+2)a(a+1)+1\) no positivo. Para a semente menor que resta, o quadrado é \((na\pm2b)^2\). No eixo, \(e=1\) e a escolha \(a=1\) também funciona. A faixa (1) corresponde a \(m=1\).

## Teste completo quando (1) vale

O valor \(\sqrt{n^2+4(e-1)}\) determina \(j\) sem percorrer as sementes. Para \(e<0\) tome \(j=(n-\sqrt{n^2+4(e-1)})/2\); para \(e>1\), \(j=(\sqrt{n^2+4(e-1)}-n)/2\). Percorra os seguintes pares iniciais pela transformação \((a,b)\mapsto(b,nb-a)\).

| Valor | Pares iniciais |
|---|---|
| \(e<0\) | \((1,j)\) e \((1,n-j)\) |
| \(e=1\) | \((0,1)\) |
| \(e>1\) | \((1,n+j)\) e \((j,nj+1)\) |

No caso de sinais opostos os dois primeiros passos para o quadrante positivo vêm de refletir uma das duas coordenadas, com troca global de sinal se necessário. No caso negativo, ambos os ramos partem da semente positiva reduzida. Trocar as coordenadas não altera sua soma, e em cada ramo só há o passo que volta e o que segue. Teste se algum par positivo tem soma \(H/g\), parando quando a soma a ultrapassar. Cada passo aumenta a soma para \(n\ge4\). Por outro lado, para um par encontrado,
\[
             (n+2)ab=(a+b)^2-e=8V/G+2kV/G=2(n+2)V/G .
\]
Então \(d^2X=G(b-a)^2\). Logo \(X\) é um quadrado inteiro, pois já é inteiro e seu valor é um quadrado racional. Isso prova a recíproca do teste completo. Se \(G\) é um quadrado, sua raiz divide \(H\), pois \(G\mid H^2\).

## Controles com somas genuínas

- Em \(P(3)=C(4)=5\), o corte inferior com \(k=4\) tem \(G=1,\ e=1,\ n=6\). A soma de coordenadas requerida é 9; as duas somas positivas que a cercam são 7 e 41. No corte primo \(p=3,d=1,k=21\), temos \(e=-1,n=23\). O segundo discriminante é 521, entre \(22^2\) e \(23^2\). Ambas as extremidades excluem 5.
- Em \(P(11)=C(9)=28\), o corte inferior com \(k=7\) dá \(e=-13,n=9\), e o corte primo com \(d=1,k=3\) dá \(e=-3,n=5\). Os dois discriminantes são 25 e 9. Os pares recuperados são \((2,17)\) e \((4,19)\).
- No corte genuíno \(B=178,\ P(B)=3087,\ C(B)=12844\), a escolha \(k=17\) dá resto bruto \(-1103\). Temos \(G=441,e=-5,n=19\), e \(337\) está entre \(18^2\) e \(19^2\). Isso exclui \(C(178)\) da sequência triangular mesmo com resto bruto superior a mil em módulo. Aqui se testou somente o prefixo não primo.

O verificador refaz esses prefixos por crivo direto e compara a recorrência com o teste triangular exato em cortes e dilatações de controle. Em candidatos com \(G\) pequeno e resto bruto grande, (1) pode falhar nas duas extremidades. A demonstração não fornece uma escolha de \(d\) que resolva todos os encontros. [Verificador](check_primitive_band.py) · [Descida sem dividir pelo máximo divisor comum](ContagemPorDeterminantes.md).
