# Raízes triangulares quando a soma inferior é uma potência prima ímpar

Escreva \(Y=T(t)=C(B)\), \(U=P(B)=\ell^a\), \(h=B-t\) e \(J=B+t+1\). Fora da cobertura contínua, a fatoração e as cotas para o corte genuíno dão

\[
h=c\ell^i,\qquad J=(2/c)\ell^j,\qquad c\in\{1,2\},\qquad j>i\ge1,\quad i+j=a.
\]

Ponha \(g=\ell^i\), \(Q=\ell^{j-i}\), \(A=\ell^j=gQ\). Então \(U=g^2Q\) e \(2t+1=gX\), onde \(X=(2/c)Q-c\) é uma unidade módulo \(\ell\). O período mínimo do conjunto de índices congruentes é \(A\), e as suas duas classes são

\[
 T(r)\equiv Y\pmod U\quad\Longleftrightarrow\quad r\equiv t\ \text{ou}\ -1-t\pmod A .
\]

A classificação anterior das raízes abaixo de \(t\) já implicava a dicotomia do resto triangular. Aqui se obtêm todas as raízes, o período mínimo, o valor explícito do resto nos dois ramos, e o próximo nível depois de \(T(B)\). [Fatoração no corte genuíno](../../excesso-zero-nov29/sinal-exato/PotenciaPrimaInferior.md) · [Representantes anteriores](../resto-minimo/LeastTriangle.md)

## Classes completas e resto canônico

A congruência inicial é equivalente a \((2r+1)^2\equiv g^2X^2\pmod{g^2Q}\). A valuação de \(g^2X^2\) é \(2i<i+j\), portanto \(v_\ell(2r+1)=i\). Após dividir por \(g^2\), as duas diferenças \((2r+1)/g-X\) e \((2r+1)/g+X\) não podem compartilhar o primo ímpar \(\ell\). Assim toda a potência \(Q\) divide um único fator. Isso dá \(2r+1\equiv\pm(2t+1)\pmod A\) e a recíproca segue elevando ao quadrado. As classes são distintas, pois \(v_\ell(2t+1)=i<j\). Uma translação menor que \(A\) não pode permutá-las, já que uma troca exigiria um elemento de ordem dois no grupo de ordem ímpar \(A\).

- Se \(c=1\), os índices em \([0,A)\) são \((g-1)/2\) e \(t=A-(g+1)/2\). O resto canônico é \(R=(g^2-1)/8=T((g-1)/2)\), pois \(Y=R+((Q-1)/2)U\). O primeiro índice fora do período é \(B=A+(g-1)/2\).
- Se \(c=2\), os índices em \([0,A)\) são \(t=(A-2g-1)/2\) e \(B=(A+2g-1)/2\). No corte genuíno grande \(Y>U\), de modo que \(Y\) é o primeiro valor triangular da classe e o resto \(R<Y\) não é triangular. Mais explicitamente, para \(Q>3\), seja \(\nu\) o representante de \(5Q\) em \(\{1,3,5,7\}\) módulo oito. Então \(8R+1=g^2(4+\nu Q)\). Com efeito, \((Y-(g^2-1)/8)/g^2=(Q-1)(Q-3)/8\), cujo resto módulo \(Q\) é \((3+\nu Q)/8\). Esse inteiro está em \([0,Q)\).

Nos dois ramos, o primeiro índice depois de \(B\) na mesma classe é \(t+A\). A diferença \(T(t+A)-Y\) é \(U(3Q-1)/2\) para \(c=1\), e \(U(Q-1)\) para \(c=2\). No ramo \(c=1\), o único nível anterior a \(Y\) está abaixo de \(U\). Portanto nenhum prefixo de primos em \((U,Y)\) pode ser simultaneamente triangular e congruente a \(Y\) módulo \(U\). Para a coincidência conhecida, o corte \(B=9\) tem \(U=17\), \(i=0\) e resto \(11\). A fatoração não ramificada não entra na classificação acima. [Cobertura e controle em 28](../novo-fronte/README.md)

## Um teste exato no primeiro prefixo primo que alcança o alvo

Seja agora \(p\) o primo verdadeiro para o qual \(P(p-1)<Y\le P(p)\), e ponha \(M=AQ=\ell^{2j-i}\). No corte genuíno grande, esse único módulo decide se houve encontro no salto

\[
 P(p)=Y\quad\Longleftrightarrow\quad M\mid 8P(p)+1 .
\]

De fato, com \(L=\log B\), as cotas anteriores dão \(Q<8L\), \(g>B/(4L)\), \(J/h=2Q/c^2>100\) e \(p<0.6BL\). Para \(L>31\), \(e^L>L^8/8!>256L^3\); logo \(g>Q^2\) e \(M=gQ^2\mid g^2\). Temos ainda \(Q>50\) e \(B/A<1.01\), pela fórmula para \(B\) ou diretamente nos dois ramos. A razão \(Z=(2B+1)^2/(8U)=(J/h+2+h/J)/4\) dá \(L< Z+0.52<Q/2+1.03<0.53Q\). Portanto \(p<0.6\cdot1.01\cdot0.53AQ<M\). Subtrair \(8Y+1=(2t+1)^2\), divisível por \(M\), mostra que o teste é equivalente a \(M\mid P(p)-Y\). O excesso real está em \([0,p)\). O mesmo teste falha sempre no prefixo imediatamente anterior, pois \(Y-P(p-1)\in(0,p]\). [Cotas para a potência inferior](../../excesso-zero-nov29/sinal-exato/PotenciaPrimaInferior.md) · [Cota para o primo canônico](../../SpacingAtLowerCoincidences.md)

O teste usa a soma prima genuína e é exato para um único corte. As classificações de raízes e o teste não excluem um dos dois ramos a todas as alturas. Em particular, o ramo \(c=2\) só é excluído quando se exige um resto canônico triangular. Não há essa hipótese no problema original.

Execute `python3 -B check_power_period.py` para conferir por enumeração integral as classes e os restos em modelos aritméticos com \(\ell^j\le20\,000\). O verificador compara também a classificação de todos os níveis até o índice \(t+A\) e as constantes racionais usadas no teste. [Verificador](check_power_period.py)
