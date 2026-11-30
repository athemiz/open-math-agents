# Duas somas de quadrados no mesmo primo terminal

Escreva \(P(a)\) para a soma dos primos até \(a\), \(C(a)=a(a+1)/2-P(a)\), e tome uma diagonal genuína \(Y=P(p)=C(B)\). Ponha \(X=8Y+1\). Para cada inteiro \(0\le R\le p\), considere
\[
                 A=R^2+X,\qquad D=(p-R)^2+X .
\]
Em toda altura ainda aberta, **\(Y\) é triangular se e somente se existem representações inteiras de \(A,D\) como somas de dois quadrados, com as duas coordenadas correspondentes congruentes módulo \(p\)**. Vale para qualquer \(R\) escolhido, inclusive um primo que realmente contribui para a soma entre \(B\) e \(p\). No exemplo \(Y=3325997869054417\), ambos os inteiros têm representações globais e o próprio \(X\) é quadrado em \(\mathbb Z_p\). Apesar disso, os dois conjuntos de representações dão sinais opostos em um caráter de ordem quatro. Não há par compatível.

## Por que uma única congruência recupera a triangularidade

O resultado é um lema inteiro. Basta que \(p>0\) seja ímpar e
\[
                    5X<4\big(p^2+R(p-R)\big).
\]
Se \(X=x^2\), use \(z=R+ix,\ w=R-p+ix\). Para a volta, escreva \(z=a+ib,\ w=z+p(k+il)\), com normas \(A,D\), e ponha \(n=k^2+l^2\). A diferença das normas dá \(2(ak+bl)+pn=p-2R\), logo \(n\) é ímpar. A identidade de Lagrange dá exatamente
\[
 4nX=4(al-bk)^2+(n-1)\big[p^2(n-1)+4R(p-R)\big].
\]
Para \(n\ge5\), os quocientes \((n-1)^2/n\) e \((n-1)/n\) crescem. Avaliar no 5 contradiz a desigualdade estrita sobre \(X\). A única soma ímpar de dois quadrados menor que 5 é 1. Assim \(X=(al-bk)^2\). Na igualdade do limiar, \(p=7,\ R=1,\ X=44,\ z=-3-6i,\ w=4+8i\) mostra por que a desigualdade precisa ser estrita no enunciado geral. A implicação e o controle na igualdade foram compilados em [Lean](GaussianBridge.lean).

Para uma possível nova tripla, \(p>5B\) e \(X<4B^2\). A segunda cota segue de \(X=4B^2+4B+1-8P(B)\) e de um primo em \((B/2,B]\) na faixa em aberto. As cotas implicam a janela estrita para todos os \(R\). Quando \(X\) é quadrado, a raiz positiva é ímpar, e \(Y\) é triangular. [Cotas dos cortes genuínos](../divisores-nos-centros/DoisDivisoresNaTravessia.md).

## Uma obstrução de fatoração nos dois lados

Suponha que \(p\equiv7,9\bmod16\), que \(p\nmid A\), e ponha \(T=p-(\frac{-1}{p})\). Em \(\mathbb Z[i]/(p)\), o grupo de norma um tem ordem \(T\), quer \(p\) se decomponha ou seja inerte. Defina
\[
                \chi(z)=(z/\bar z)^{T/4}.
\]
O denominador é invertível para os elementos utilizados, pois \(D\equiv A\bmod p\). As unidades gaussianas e os inteiros racionais invertíveis têm caráter 1. A conjugação inverte o caráter. Como \(T/4\equiv2\bmod4\), vale \(\chi(1+i)=-1\).

Suponha que todos os primos ímpares decompostos \(q\mid AD\) tenham \(\chi(\pi_q)=1\), com \(\pi_q\) de norma \(q\). Essa condição é independente da escolha do conjugado e da unidade. Qualquer representação inteira de \(A\) então tem caráter \((-1)^{v_2(A)}\), e a mesma fórmula vale para \(D\). Os fatores primos inertes de uma norma entram a partir de inteiros racionais, logo não afetam o valor. Como \(X\equiv1\bmod8\) e \(R,p-R\) têm paridades distintas, uma das normas é ímpar e a outra vale 2 módulo 8. Os caracteres têm sinais opostos. Isso exclui a tripla para qualquer tamanho ou multiplicidade dos fatores. Em um encontro, necessariamente algum primo \(q\equiv1\bmod4\) em \(AD\) tem \(\chi(\pi_q)\ne1\). Quando todos os caracteres dos fatores ímpares são reais, o total dos expoentes dos que têm caráter \(-1\) em \(AD\) precisa ser ímpar. [Fatoração nos inteiros gaussianos](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf).

Para \(B\) alto, pode-se exigir muitas vezes esse fator entre os somandos verdadeiros. Para \(\gg p/(\log p)^3\) primos \(R\in[p/3,p/2]\), uma tripla com \(p\equiv7,9\bmod16\) exige um fator desses maior que \(p^{7/60}\). Há \(\gg p^{7/60}/(\log p)^2\) fatores distintos. A prova usa o crivo inferior de dimensão dois e o teorema de Bombieri–Vinogradov. [Demonstração e dependência das constantes](../transportes-com-28/CrivoDosDivisoresAngulares.md).

## Controles genuínos

No controle \(B=83961758,\ p=357198967\), tome \(R=83979887\), um primo em \((B,p)\). Os prefixos têm valor \(Y=3325997869054417\), e \(294655957^2\equiv X\not\equiv0\bmod p\). As fatorações são
\[
    A=2\cdot16830302186484053,\qquad D=401\cdot252510345706937.
\]
Os três fatores ímpares são primos e admitem geradores gaussianos \(119732858+49943417i,\ 20+i,\ 15532696+3353461i\), respectivamente. Os três caracteres são 1. Uma representação de \(A\) é \(69789441^2+169676275^2\); uma de \(D\) é \(51536524^2+314007381^2\). Nenhuma escolha das representações globais consegue satisfazer a congruência.

Mais precisamente, o sistema das duas normas e da congruência dos pares é solúvel em todos os completamentos. Nos primos diferentes de \(p\), o módulo \(p\) é uma unidade e as representações inteiras isoladas bastam. Em \(p\), a raiz não nula de \(X\) levanta pelo lema de Hensel e fornece o mesmo par que uma raiz inteira forneceria. Sobre os reais a raiz também existe. A incompatibilidade está na escolha conjunta das representações inteiras. No controle \(P(983)=C(423)=74139\) com \(R=B\), os únicos primos ímpares são \(37,10433,906713\) e todos dão caráter 1. Em \(P(11)=C(9)=28\), \(x=15\) dá diretamente duas representações com as coordenadas desejadas.

O verificador recompõe os prefixos, certifica a primalidade dos fatores grandes pela ordem multiplicativa e verifica os caracteres com pares de inteiros. A mesma diagonal grande também pode ser excluída por uma fatoração racional no [teste quártico](DivisorDoPolinomioTerminal.md). Ainda falta provar que toda nova diagonal real admite alguma obstrução. [Verificador](check_terminal_gaussian.py).
