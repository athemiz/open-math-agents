# Um multiplicador limitado para cada raiz de um resto de qualquer tamanho

Em um encontro \(Y=P(p)=C(B)\), use \(X=8Y+1,\ U=P(B),\ G=\gcd(X,U)\). Fixe \(k\ge1\), \(n=k+2\), e ponha \(m=(X-2kU)/G\). Quando \(Y\) é triangular, \(G=g^2\) e \(m\) é uma norma primitiva em \(\mathcal O_n=\mathbb Z[\alpha]\), com \(\alpha=(n+\sqrt{n^2-4})/2\). Para \(k=41\), temos \(m>0\) em toda altura ainda aberta. [Identidades e obstrução de classe](ClasseDoRestoGrande.md).

**Para qualquer inteiro \(m>0\), mesmo composto ou não coprimo a \(n^2-4\), pode-se testar a norma primitiva com um único convergente por raiz de**
\[
                           r^2-nr+1\equiv0\pmod m .
\]
Cada raiz produz um inteiro verificável \(1\le c\le n\), qualquer que seja o tamanho de \(m\). Há uma representação primitiva de norma positiva \(m\) se e somente se ao menos uma raiz produz \(c=1\). Para uma diagonal genuína, as raízes com \(c=1\) ainda precisam satisfazer a soma de coordenadas imposta por \(B\).

## O certificado de cada raiz

Escolha \(0\le r<m\), escreva \(D=n^2-4\), e tome o primeiro convergente superior \(x/y\) de
\[
                     \theta=\frac{2r-n+\sqrt D}{2m}
\]
cujo denominador verifica \(y^2>m\). Por convergente superior entendemos \(x/y>\theta\) na fração contínua simples. Eles alternam com os inferiores e os denominadores crescem pelo menos como os números de Fibonacci a cada dois passos. Assim são necessários \(O(\log(2m))\) quocientes após a obtenção da raiz modular. A fatoração de \(m\) ou a obtenção de todas as raízes tem custo separado.

Considere o elemento \(\gamma=mx+(\alpha-r)y\). A forma
\[
 c=\frac{\mathrm N(\gamma)}m
   =mx^2+(n-2r)xy+\frac{r^2-nr+1}{m}y^2
\]
é inteira. Como \(0<x-\theta y<1/y\),
\[
             0<c=m(x-\theta y)^2+\sqrt D\,y(x-\theta y)
                    < m/y^2+\sqrt D < n+1 .
\]
Portanto \(1\le c\le n\).

O ideal \(I_r=(m,\alpha-r)\) é o núcleo da avaliação \(\mathcal O_n\to\mathbb Z/m,\ \alpha\mapsto r\), tem índice \(m\) e possui \(m,\alpha-r\) como base integral. Na base de \(I_r\), \(\gamma\) tem as coordenadas coprimas \(x,y\). Se \(I_r=(\beta)\) com \(\mathrm N(\beta)=m\), então \(\gamma/\beta\) é primitivo em \(\mathcal O_n\) e sua norma positiva \(c\) é menor que \(n+2\). A redução pela unidade \(\alpha\) na prova da [lacuna das normas pequenas](ClasseDoRestoGrande.md) mostra que um elemento com tal norma é um inteiro racional vezes uma unidade. A primitividade força o inteiro a ser \(\pm1\), portanto \(c=1\). Reciprocamente, \(c=1\) dá \((\gamma)\subset I_r\) com índices iguais, logo \(I_r=(\gamma)\). O gerador é primitivo em \(\mathcal O_n\), porque \(I_r\) contém \(\alpha-r\), cujo coeficiente de \(\alpha\) é 1.

Toda representação primitiva \(m=\mathrm N(a+b\alpha)\) produz uma das raízes. Temos \(\gcd(b,m)=1\), por \(m\equiv a^2\bmod b\) e \(\gcd(a,b)=1\), e basta tomar \(r=-a/b\bmod m\). O elemento \(a+b\alpha\) pertence a \(I_r\), e o índice mostra que o gera. Essa prova pelo índice dispensa hipóteses de fatoração de ideais nos primos do condutor. Quando \(m=1\) usa-se a única classe módulo 1.

## A condição adicional do corte real

Para uma raiz de multiplicador 1, escolha o sinal de \(\gamma\) de modo que seja totalmente positivo. Todos os seus associados de norma \(m\) são \(\pm\gamma\alpha^j\), \(j\in\mathbb Z\). De fato, a menor unidade totalmente positiva que excede um em \(\mathcal O_n\) é \(\alpha\): se \(1<z<\alpha\) tivesse norma um, seu coeficiente de \(\alpha\) seria \((z-z^{-1})/\sqrt D\) estritamente entre zero e um.

Escreva \(\gamma\alpha^j=a_j+b_j\alpha\). Um encontro triplo exige \(G=g^2\) e
\[
                  |a_j-b_j|=(2B+1)/g
\]
em algum desses ideais. Essa condição também é suficiente para a triangularidade na diagonal. Com \(H=2B+1\), temos \(m=H^2/G-2(n+2)U/G\). Logo a igualdade força \(a_j b_j=-2U/G\) e \((a_j+b_j)^2=X/G\). Assim \(X\) é um quadrado inteiro ímpar e \(Y\) é triangular. O sentido direto usa o gerador \((B-t)/g-((B+t+1)/g)\alpha\).

A sequência \(a_j-b_j\) decresce estritamente de \(+\infty\) a \(-\infty\), pois vale
\[
       \frac{(\alpha+1)\bar\gamma\alpha^{-j}-(\alpha^{-1}+1)\gamma\alpha^j}{\sqrt D}.
\]
Portanto basta cercar cada alvo com sinal entre termos consecutivos. Isso testa a condição adicional inclusive quando a norma primitiva tem várias representações globais.

## Duas diagonais genuínas

- Para \(P(482593)=C(142511)=9260197734\), \(n=43\), \(m=727163149\). As duas raízes são \(14939968\) e \(712223224\); o convergente prescrito devolve **31 em ambas**. Isso recupera a obstrução global sem escolher previamente um auxiliar. A impossibilidade da norma foi verificada também em [Lean](NormGap.lean).
- Para \(P(59735051)=C(14793444)=102581905748236\), tome \(n=61\), portanto \(k=59\). Temos \(U=6841094339054,\ G=1\) e \(m=13406113977517=349\cdot38412934033\). Há quatro raízes. Duas dão multiplicador 7 e as outras duas dão 1. Neste caso existem de fato representações primitivas inteiras, mas ambas as órbitas erram o corte \(H=29586889\).

| Raiz módulo \(m\) | Multiplicador | Termos consecutivos que cercam \(-H\) | Termos consecutivos que cercam \(H\) |
|---:|---:|---:|---:|
| 5560786861983 | 7 | — | — |
| 8114217653826 | 1 | −165971809, −2638115 | 5046794, 310492549 |
| 5291896323752 | 1 | −310492549, −5046794 | 2638115, 165971809 |
| 7845327115595 | 7 | — | — |

O verificador também compara a caracterização das normas com uma enumeração independente para \(3\le n\le23\), \(1\le m\le450\), incluindo os primos do condutor. O critério é exato para um par candidato informado. Para obter a unicidade de 28, seria necessário mostrar que toda nova diagonal falha em pelo menos uma das duas condições. [Verificador](check_norm_convergents.py) · [Diagonais arquivadas](../../conjectura-nov29/intersecoes-distantes/certificate.json).
