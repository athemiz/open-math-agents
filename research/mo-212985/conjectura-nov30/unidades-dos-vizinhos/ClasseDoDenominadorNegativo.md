# Um fator obrigatório de p + q no padrão trocado

Num encontro triplo na faixa aberta, suponha o [padrão trocado das quatro partes livres de quadrados](CamposTrocados.md). Com a notação dessa prova, \(N=p+q=2^s m\), \(m\) ímpar, \(g=\gcd(a,b)\) e \(d=ab/g^2>1\) é livre de quadrados e igual a 1 módulo 8. **Se a equação de Pell \(X^2-dY^2=-1\) é insolúvel, \(p+q\) tem um fator primo ímpar decomposto em \(\mathbb Q(\sqrt d)\) cujo ideal tem ordem par no grupo de classes ordinário.** Essa exigência vale para um único encontro de qualquer altura aberta, independentemente da existência de outro encontro próximo.

## A classe com sinal e o expoente de cada fator

Uma entre \(\Delta,\Sigma\) naquelas identidades tem valoração \(s+3\) em 2. Dividindo a identidade de norma correspondente por \((8\cdot 2^s)^2\), obtemos sempre uma representação inteira \(X^2-dY^2=-m^2\). Isso vale também quando o ramo do determinante pequeno é possível.

Sejam \(K=\mathbb Q(\sqrt d)\), \(\mathrm{Cl}^+(K)\) o grupo de classes estreitas e \(\kappa=[(\sqrt d)]\). Essa classe tem ordem no máximo dois e é trivial exatamente quando existe uma unidade de norma \(-1\). Para cada primo racional decomposto \(\ell\mid m\), escolha um dos ideais \(\mathfrak l\) sobre ele e escreva \(e_\ell=v_\ell(m)\). **A existência da representação inteira de \(-m^2\) é equivalente à igualdade**
\[
          \kappa=\sum_{\ell\ {\rm decomposto},\ \ell\mid m}2u_\ell[\mathfrak l]
          \quad\text{em }\mathrm{Cl}^+(K),
          \qquad u_\ell\in\mathbb Z,\quad |u_\ell|\le e_\ell .
\]
De fato, \(\beta=(X+Y\sqrt d)/m\) tem norma \(-1\). Nos primos inertes ou ramificados a valoração de \(\beta\) é zero. Num par decomposto as valorações são \(u_\ell,-u_\ell\), ambas maiores ou iguais a \(-e_\ell\). A classe de seu ideal é \(\kappa\), escolhendo o sinal de \(\beta\) para que tenha os mesmos sinais de \(\sqrt d\). Como \(\ell\) é totalmente positivo, as classes dos dois ideais sobre \(\ell\) são opostas. Isso prova a igualdade. Inversamente o ideal fracionário \(\prod(\mathfrak l/\bar{\mathfrak l})^{u_\ell}\) tem norma ideal 1. A igualdade de classes fornece um gerador com os sinais de \(\sqrt d\), cujo valor de norma é então \(-1\). Multiplicar por \(m\) dá um inteiro algébrico de norma \(-m^2\). Na forma \((A+B\sqrt d)/2\), as coordenadas não podem ser ambas ímpares, pois \(A^2-dB^2\equiv0\bmod8\), enquanto \(-4m^2\equiv4\bmod8\). Assim as coordenadas são inteiras na base \(1,\sqrt d\).

O núcleo de \(\mathrm{Cl}^+(K)\longrightarrow\mathrm{Cl}(K)\) tem ordem no máximo dois e é gerado por \(\kappa\), pois os ideais principais se distinguem apenas pelo sinal da norma de um gerador. Se \([\mathfrak l]\) tem ordem ordinária ímpar \(r\), o elemento \(2[\mathfrak l]\) em \(\mathrm{Cl}^+(K)\) é anulado por \(r\). Uma soma desses elementos de ordem ímpar não pode ser \(\kappa\ne0\). Isso prova a condição no primeiro parágrafo.

Se há um único fator decomposto \(\ell\), seja \(r\) a ordem ordinária de seu ideal e \(r^+\) a ordem estreita. Para \(\kappa\ne0\), a igualdade é possível exatamente quando \(r\) é par, \(r^+=2r\) e \(e_\ell\ge r/2\). Com efeito, a classe \(\kappa\) pertence ao grupo cíclico gerado por \([\mathfrak l]\) exatamente quando \(r^+=2r\). Nesse caso a condição é \(2u_\ell\equiv r\bmod 2r\), cujo menor \(|u_\ell|\) é \(r/2\) para \(r\) par.

## Um limite inferior para o denominador restante

Na família \(d=a(aj^2+1)\) livre de quadrados, \(a>1\), \(a\equiv1\bmod8\), tome \(j\) múltiplo **positivo** de 4. Ponha \(H=aj\). Denote por \(M\) o produto dos fatores primos decompostos **não principais no grupo ordinário** de \(m\), com suas multiplicidades. Os inertes e os ramificados já são ausentes do denominador de \(\beta\). Se \(\mathfrak l=(\pi)\) é principal, multiplicar \(\beta\) pela potência apropriada de \(\pi/\bar\pi\) cancela as duas valorações nesse primo sem alterar as demais nem a norma. Obtemos \(\beta'\) com norma \(-1\) e \(M\beta'\) integral. A mesma observação módulo 8 dá coordenadas inteiras.

Use a unidade \(\epsilon=(2aj^2+1)+2j\sqrt d>1\) de norma positiva. Trocando o sinal de \(\beta'\) e multiplicando por uma potência de \(\epsilon\), coloque sua primeira imagem em \([\epsilon^{-1/2},\epsilon^{1/2}]\). Escreva \(\beta'=(X+Y\sqrt d)/M\). A segunda imagem é \(-1/\beta'\), logo
\[
       0<Y=\frac{M(\beta'+1/\beta')}{2\sqrt d}
          \le\frac{M(\sqrt\epsilon+1/\sqrt\epsilon)}{2\sqrt d}
          =\frac{M}{\sqrt a}.
\]
Temos \(M^2>aY^2\), pois \(a\) é não quadrado. Da equação \(X^2=dY^2-M^2\) segue \(|X|<HY\). Como \(Y,M\) são ímpares, a equação módulo 8 dá \(4\mid X\). Portanto \(h=HY-|X|\) é múltiplo positivo de 4. A função \(2HYh-h^2\) cresce para \(0\le h\le HY\), e assim
\[
        M^2=aY^2+2HYh-h^2\ \ge\ aY^2+8HY-16
          \ \ge\ a+8aj-16 .
\]
Isso limita o tamanho combinado dos fatores decompostos não principais de \(p+q\), mesmo quando há arbitrariamente muitos fatores principais, inertes ou ramificados.

## As classes 97 e 1553

Com \(a=97\), \(j=4\), \(b=1553\), temos \(d=150641\), \(H=388\). O menor denominador ímpar que admite a norma negativa acima é exatamente **79**. Para \(M\le79\), um \(Y\) ímpar com \(Y\ge3\) daria \(M^2\ge10169>79^2\). Para \(Y=1\), os primeiros valores com \(h=4,8\) dão \(3185\) e \(6241=79^2\), respectivamente. O primeiro está entre \(56^2\) e \(57^2\), e a partir de \(h=8\) a expressão é crescente na faixa permitida. A igualdade é realizada por \(380^2-150641=-79^2\). Logo qualquer encontro com essas classes exige que a parte de \(p+q\) sustentada nos primos ímpares decompostos não principais seja pelo menos 79.

O primo 3 é inerte. O primo 1459 é decomposto com ideal principal por \(390^2-d=1459\). O primo 53 é decomposto com ideal ordinário de ordem **três**, por \(42^2-d=-53^3\). O ideal de \(42+\sqrt d\) é a terceira potência de um único ideal sobre 53, pois o elemento não é divisível por 53 no anel. Para excluir a principalidade, um gerador teria norma \(\pm53\). Como a norma é ímpar as coordenadas seriam inteiras. A mesma redução por \(\epsilon\), agora após normalizar pela raiz quadrada de 53 na imagem real, dá \(|Y|\le\sqrt{53/97}<1\) para ambos os sinais. Para a norma positiva usa-se \(|v-1/v|\le v+1/v\). Tampouco \(X^2=53\) tem solução. O mesmo argumento exclui norma \(\pm79\). Por \(380^2-d=-79^2\), um ideal sobre 79 tem ordem ordinária dois, ordem estreita quatro e \(2[\mathfrak l]=\kappa\).

Conclui-se, em particular, que o padrão com as classes 97 e 1553 é impossível sempre que
\[
                         p+q=2^s3^k53^e1459^f
\]
com \(s\ge1\) e \(k,e,f\ge0\). Isso inclui expoentes arbitrários de dois primos decompostos. Essas restrições ao passo de primos podem ocorrer acima da fronteira finita. Por exemplo, \(p=354658075803637\) e \(q=p+22\) são consecutivos e sua soma é \(2^{22}3^7\cdot53\cdot1459\). Nesse passo específico, a soma real \(P(p)=1906119108112356577691344664\) já falha na condição triangular, pois \(8P(p)+1\equiv2\bmod3\). O passo serve como controle dos fatores de \(p+q\); o argumento de classes vale em todas as alturas abertas sob suas hipóteses. [Verificador inteiro e reprodução opcional da soma de primos](check_negative_denominator.py).

A igualdade de classes decide a norma de \(-m^2\). Uma representação dessa norma ainda precisa realizar os quatro prefixos e coeficientes da conjectura. Permanece em aberto como excluir um encontro quando essas classes mudam sem o padrão trocado.
