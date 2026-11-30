# A decomposição de 2 e do primo vizinho em corpos cúbicos

Sejam \(d>1\) livre de quadrados, \(d\equiv1\bmod8\), e \(K=\mathbb Q(\sqrt d)\). Seja \(s\) um primo ímpar que se decompõe em \(K\). Se um inteiro algébrico de \(K\) tem norma \(2s\) ou \(-2s\), então **2 e \(s\) têm o mesmo tipo de decomposição em todo corpo cúbico de discriminante \(d\)**. Ambos se decompõem completamente ou ambos permanecem inertes.

Para aplicar o critério ao problema, tome os radicandos \(8S+1\) e \(8(S+U)+1\), com \(U=P(B)\). No prefixo imediatamente anterior a um suposto encontro, \(S=Y-p\), escreva \(s=p\). No sucessor, \(S=Y+q\), escreva \(s=q\). Em cada coordenada, escreva o radicando como \(dv^2\). Com \(z=2t+1\) ou \(2B+1\), a coincidência exigiria que \((z+v\sqrt d)/2\) fosse integral e tivesse norma \(2p\) no primeiro caso ou \(-2q\) no segundo. Quando \(s\nmid z\), a redução do radicando módulo \(s\) é o quadrado não nulo \(z^2\); logo \(s\) se decompõe em \(K\). As hipóteses se aplicam a cada parte livre de quadrados \(d>1\) na faixa em aberto. Basta um corpo cúbico que distinga 2 e \(s\) em uma das coordenadas para excluir o encontro.

## O que toda a família de corpos cúbicos detecta

Escolha ideais primos \(\mathfrak t,\mathfrak s\) sobre 2 e \(s\) em \(K\). No espaço vetorial \(V=\mathrm{Cl}(K)/3\mathrm{Cl}(K)\), escreva \(u,v\) para suas classes. Trocar uma escolha por sua conjugada troca o sinal dessa classe. A existência da norma integral exige, já no grupo de classes ordinário, que uma das escolhas dê um produto principal. Em particular \(v=u\) ou \(v=-u\) em \(V\).

Pela correspondência entre corpos cúbicos de discriminante fundamental \(d\) e subgrupos de índice 3 de \(\mathrm{Cl}(K)\), cada hiperplano de \(V\) é o núcleo de um quociente cíclico cúbico não ramificado de \(K\). A conjugação sobre \(\mathbb Q\) age por inversão nas classes e o fecho normal sobre \(\mathbb Q\) tem grupo \(S_3\). Nos primos racionais que se decompõem em \(K\), estar no hiperplano significa decomposição completa no corpo cúbico, e estar fora significa inércia. Um Frobenius fora do núcleo é um ciclo de comprimento três. [Belabas, Bhargava e Pomerance, §3](https://www.math.u-bordeaux.fr/~kbelabas/research/BBPnew23.pdf).

Se 2 e \(s\) têm o mesmo tipo em todos esses corpos, \(u,v\) estão nos mesmos hiperplanos. Quando \(u=0\), isso força \(v=0\). Se \(u\ne0\), a interseção dos hiperplanos que contêm \(u\) é a reta gerada por \(u\); a coincidência dos hiperplanos também exclui \(v=0\). Os únicos múltiplos não nulos numa reta sobre \(\mathbb F_3\) são \(u,-u\). Isso vale também para dimensão um, cujo único hiperplano é zero. Assim os testes cúbicos caracterizam exatamente \(v=\pm u\) no quociente módulo 3. O grupo de classes completo pode conter outras obstruções.

No grupo estreito completo há um critério exato para a norma integral com sinal e coeficientes livres. Escreva \(u_+,v_+\) para as classes dos dois ideais nesse grupo, e \(\kappa\) para a classe do ideal principal \((\sqrt d)\). Ela tem ordem divisora de 2. Para a norma \(+2s\) a condição é \(v_+=\pm u_+\); para \(-2s\) é \(v_+=\kappa\pm u_+\). Com efeito, os únicos ideais integrais de norma \(2s\) são os quatro produtos das escolhas acima de 2 e de \(s\). Um produto que tenha um gerador de norma positiva pode ter as duas imagens positivas após mudança de sinal. Quando o gerador tem norma negativa, dividir por \(\sqrt d\) e ajustar seu sinal dá um elemento totalmente positivo. Reciprocamente essas identidades de classes dão um gerador de sinal requerido, cujo valor absoluto da norma é necessariamente \(2s\). A passagem ao quociente ordinário módulo 3 elimina \(\kappa\) e retém exatamente o teste descrito pelos corpos cúbicos.

## Um certificado com primos até 8543

Considere a coincidência superior \(P(8539)=T(2904)=4\,218\,060\). O primeiro corte não primo que alcança essa soma é \(B=3115\), com \(U=P(B)=633\,492\) e \(C(B)=4\,219\,678\). No sucessor \(q=8543\), a primeira coordenada admite a norma \(-2q\) por construção. O segundo radicando é o primo \(d=8(P(q)+U)+1=38\,880\,761\). A equação da segunda norma também tem solução integral primitiva local em todos os lugares. Em 2 e \(q\) o campo é decomposto; no primo ramificado \(d\), o número \(-2q\) é um quadrado não nulo. Nos outros primos finitos a norma de unidades é sobrejetiva, e no lugar real podemos escolher fatores de sinais opostos. Como \(|-2q|\) é livre de quadrados, um elemento integral com essa norma é primitivo em cada anel local. Esses cálculos são simultâneos nas duas coordenadas. [Dados, prova local e certificado por frações contínuas](NormaNoSucessor.md).

Para ver a impossibilidade integral, tome uma raiz \(\theta\) de
\[
                          f(X)=X^3-1157X-9244 .
\]
O polinômio não tem raiz módulo \(8543\); sendo cúbico, é irredutível nesse corpo finito e sobre os racionais. O discriminante de \(f\) é \(100d\). A identidade
\[
 w=(\theta^2-13\theta-768)/10,\qquad w^3-w^2-2812w+38740=0
\]
mostra que \(w\) é inteiro algébrico. A base racional \((1,\theta,w)\) é formada por inteiros, com determinante \(1/10\) relativo à base de potências. O discriminante da sua rede é \(d\), livre de quadrados; portanto é uma base integral e o discriminante do corpo é \(d\).

O primo 8543 permanece inerte. Em 2, a classe par de \(f\) dá uma raiz por Hensel, porque a derivada é ímpar. Para \(z=1,3\), temos \(f(z)\equiv0\bmod8\) e \(v_2(f'(z))=1\). A forma forte do lema de Hensel dá uma raiz em cada classe \(z\bmod4\). As três raízes em \(\mathbb Q_2\) são distintas. Assim 2 se decompõe completamente e o critério exclui todo inteiro algébrico de norma \(\pm 2\cdot8543\) no segundo campo. [Verificação por aritmética inteira](check_cubic_successor.py).

Há outra testemunha na direção complementar. No encontro verdadeiro das somas de primos e não primos \(P(357198967)=C(83961758)=3\,325\,997\,869\,054\,417\), o prefixo anterior dá uma solução integral de norma \(2p\) na segunda coordenada. Na primeira, a norma existe localmente em toda parte, mas 2 se decompõe completamente e \(p\) permanece inerte em um corpo cúbico explícito de discriminante \(26\,607\,980\,094\,843\,601\). O critério exclui uma solução integral na primeira coordenada. [Certificado para o prefixo anterior e verificação das somas](CubicoNoPrimeiroCampo.md).

## Um candidato falso que passa até nas duas normas integrais do sucessor

Em \(P(1327)=T(516)=133\,386\), o corte inferior canônico é \(B=564\), com \(C(B)=133\,530\), e o sucessor é \(q=1361\). A primeira norma novamente se realiza. Para o segundo radicando \(d=1\,284\,377\), os inteiros ímpares
\[
  u=20\,173\,486\,306\,595\,082\,390\,694\,345,\qquad
  v=17\,800\,602\,325\,345\,736\,609\,887
\]
satisfazem \(u^2-dv^2=-8\cdot1361\). Assim o inteiro algébrico \((u+v\sqrt d)/2\) tem a norma exigida. O mesmo verificador recompõe ambas as somas desse corte e confere a identidade inteira. Isso delimita o alcance do critério. As duas normas do sucessor com coeficientes livres podem existir mesmo que a terceira soma falhe. Nesse exemplo, o segundo campo fornece um elemento com coeficientes diferentes dos que o problema exige. Controlar o tamanho e o valor desses coeficientes, ou combinar a condição com o prefixo anterior, continua necessário para tratar tais casos.
