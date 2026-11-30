# Um divisor de tamanho e resíduo prescritos no primo terminal

Sejam \(p\) um primo ímpar e \(0<X<p^2\), com \(p\nmid X\). Defina \(N=p^4+4X^2\). Vale a equivalência
\[
 X\ \text{é quadrado}
 \quad\Longleftrightarrow\quad
 \exists d\mid N,\qquad p^2/2\le d\le p^2,\qquad d\equiv2X\pmod p .
\]
Numa diagonal genuína \(Y=P(p)=C(B)\), use \(X=8Y+1\). A raiz de \(X\), se inteira, é ímpar e recupera o índice triangular. Nas alturas em aberto, \(X<4B^2\) e \(p>5B\), portanto \(4X<p^2\). Se \(p\mid X\), uma raiz positiva teria de ser múltipla de \(p\), impossível para \(X<p^2\). Assim o teste cobre todas as alturas em aberto. [Cotas dos cortes](../divisores-nos-centros/DoisDivisoresNaTravessia.md) · [Equivalência em Lean](DivisorQuartico.lean).

## Demonstração

Quando \(X=x^2\), \(x>0\), a identidade de Sophie Germain dá
\[
 F_- = p^2+2x^2-2px,\quad F_+=p^2+2x^2+2px,\qquad F_-F_+=N .
\]
Temos \(2F_--p^2=(p-2x)^2\ge0\) e \(p^2-F_-=2x(p-x)>0\). O fator menor tem o resíduo desejado. Os fatores são coprimos, pois ambos são ímpares e qualquer primo comum dividiria \(4px\). Um primo que divide \(x\) e \(F_-\) teria de dividir \(p\), e \(p\nmid x\). Na faixa \(2x<p\) temos \(F_+<5p^2/2\). Em particular, um fator primo de \(N\) acima desse limite exclui um segundo encontro.

Reciprocamente, escreva \(de=N\) e \(d=2X+pa\). Reduzir o produto módulo \(p\) e cancelar \(2X\) dá \(e=2X+pb\). Expandir módulo \(p^2\) dá \(p\mid a+b\). Logo \(d+e\equiv4X\pmod{p^2}\). Na faixa \(4X<p^2\), há uma prova curta. Como \(d+e\ge2\sqrt N>2p^2>p^2+4X\), temos uma cota inferior estrita. A cota \(d\ge p^2/2\) dá \(e\le 2p^2+8X^2/p^2<2p^2+4X\). Assim \(d+e<3p^2+4X\), e o único valor possível é \(2p^2+4X\). Substituindo \(e\) no produto, obtemos
\[
                 (d-p^2-2X)^2=4p^2X,\qquad (a-p)^2=4X .
\]
O inteiro \(a-p\) é par. Sua metade dá uma raiz de \(X\).

Para a faixa inteira \(0<X<p^2\), escreva \(a+b=pj\). Então \(2Xj+ab=p^2\), \(d+e=4X+p^2j\) e \(jd=p^2+a^2>0\). Pela cota anterior \(d+e\le3p^2+8X^2/p^2<7p^2+4X\); a última desigualdade equivale a \((p^2-X)(p^2+2X)>0\). Portanto \(0<j<7\). Os dois inteiros \(a,b\) são ímpares e \(j\) é par. Pelo resíduo de \(p^2+a^2\) módulo 4, temos \(j\ne4\). Se \(j=6\), a identidade \(6d=p^2+a^2\) módulo 3 impõe \(3\mid p,a\), logo \(p=3\); módulo 9 ela impõe \(3\mid d\), contradizendo \(d\equiv2X\not\equiv0\bmod p\). Resta \(j=2\) e o mesmo quadrado conclui. As duas faixas foram verificadas em Lean.

## Diagonais verificadas com as somas originais

| Último não primo \(B\) | Último primo \(p\) | Valor comum \(P(p)=C(B)\) | Fatoração completa de \(N\) |
|---:|---:|---:|---|
| 423 | 983 | 74139 | \(2340846554597\), primo |
| 14793444 | 59735051 | 102581905748236 | \(5\cdot3414374521\cdot903620614410081737657\) |
| 83961758 | 357198967 | 3325997869054417 | \(41\cdot89\cdot5237442681108134512404773625253\) |

No primeiro exemplo, \(X<p^2\) mas \(4X>p^2\). Já a implicação direta por \(F_-F_+\) exclui um quadrado, pois \(1<F_-\le p^2<N\). Nos outros dois exemplos, o maior fator primo passa de \(3p^2\). O verificador enumera também os divisores e confere que em nenhum caso um deles está na faixa e no resíduo prescritos. Para a altura 28 temos \(p=11\) e \(X=225>p^2\), fora das hipóteses. As três fatorações e as somas originais têm [verificação reproduzível](check_terminal_gaussian.py).

Para concluir a conjectura por essa via, seria suficiente mostrar que em toda nova diagonal a fatoração de \(N\) deixa a faixa ou o resíduo sem divisor admissível. Os exemplos decidem apenas as três diagonais indicadas.
