# O cofator reduzido de um vizinho quadrado tem dois divisores primos distintos

Suponha que \(Y>28\) seja triangular, seja a soma dos primos até \(p\) e seja a soma dos inteiros positivos não primos até \(B\). Escreva \(Y=T(t)\) e \(U=P(B)\), a soma dos primos até \(B\). Escolha qualquer uma das duas somas primas imediatamente vizinhas, \(S=Y-p\) ou \(S=Y+q\), onde \(q\) é o sucessor primo de \(p\).

**Se \((8S+1)(8(S+U)+1)\) é quadrado, o inteiro**

\[
 \frac{U}{\gcd(8S+1,U)\,\gcd(2t+1,2B+1)^2}
\]

**tem pelo menos dois divisores primos distintos.** A afirmação vale em toda altura para ambos os vizinhos. A fatoração inicial já reduzia todas as potências primas a uma única possibilidade, o cofator 31. A classificação finita abaixo exclui também esse valor. [Fatoração inicial e classificação em Lean](../norma-do-candidato/CofatorDaNorma.md) · [Extensão ao vizinho seguinte](../norma-do-candidato/DoisVizinhos.md)

## Por que há uma classificação finita

Na suposta exceção escreva \(g=\gcd(2t+1,2B+1)\), \(D=\gcd(8S+1,U)\) e \(8S+1=Du^2,\ 8(S+U)+1=Dv^2\) com \(u,v\) positivos ímpares coprimos. Os quatro inteiros

\[
 P=(B-t)/g,\quad Q=(B+t+1)/g,\quad r=(v-u)/2,\quad s=(v+u)/2
\]

satisfazem

\[
 PQ=62D,\qquad rs=62g^2,\qquad rQ-sP=\pm16,\qquad g(P+Q)=2B+1.
\]

Se \(m\) denota o primo do salto, a outra combinação exige \(sQ-rP=31m\). Cada par \((P,Q)\), \((r,s)\) é coprimo e tem paridades opostas. A decomposição em primos de \(rs=62g^2\) fornece

\[
 r=c a^2,\quad s=(62/c)b^2,\quad g=ab,\quad c\in\{1,2,31,62\},
\]

com \(a,b\) ímpares positivos coprimos. A razão \(\rho=(s-r)^2/(4rs)\) e a altura ficam presas a intervalos pelas duas somas primas genuínas. Usamos

\[
 63.94541367<\rho<63.94541379,\qquad
 65.449323814751<\log B<65.449324280044.
\]

A razão \(s/r>1\) é determinada por \(\rho\), pois \(4\rho=(s/r)+(r/s)-2\). Para o outro par usamos \((Q/P-1)^2/(4Q/P)=\rho\pm m/U\), com \(m/U<10^{-20}\). As cotas para o modelo \(Z_0\) de \(Z(n)=T(n)/P(n)\) têm erros menores que \(645\cdot10^{-12}\) em \(B\) e \(543\cdot10^{-12}\) em \(m\). As pequenas correções \(|\rho+1-Z(B)|\) e \(|Z(m)-(32/31)Z(B)|\) são individualmente menores que \(10^{-22}\) aqui, pela cota \(4L^{3/2}e^{-L}\) com \(L=\log B>65\). [Intervalo inicial](../norma-excepcional/NormaExcepcional31.md) · [Refinamento incondicional das somas](../intervalo-da-excecao/IntervaloLocal.md)

## Cobertura dos parâmetros inteiros

Para \(P\le50\,000\,000\), a janela de \(Q/P\), as paridades, as potências de 31 e \(D\equiv1\bmod8\) reduzem os centros a 2.419.554 pares contando as quatro alocações de \(c\), dos quais 1.900.975 são coprimos. Para cada um, o determinante limita

\[
 \left|\frac ba-\sqrt{\frac{cQ}{(62/c)P}}\right|
 =\frac{16}{(62/c)P a^2(b/a+\sqrt{cQ/((62/c)P)})}
 < \frac1{2a^2}.
\]

Assim \(b/a\) deve ser um convergente ordinário. O caso em que a raiz é racional já é impossível, pois exigiria que \(D\) fosse quadrado, o que a norma do determinante exclui. Duas enumerações cobrem os centros. Uma usa frações contínuas e a outra percorre diretamente os denominadores ímpares permitidos. Elas concordam em todos os pares de centros e não deixam candidato. [Código das frações contínuas](../centros-primitivos/centros.go) · [Verificação independente por denominadores](../centros-primitivos/direto.go)

Para \(P\ge50\,000\,001\), usa-se a parametrização complementar por \(a,b\). A janela da razão \(b/(ca)\) limita \(b\) para cada \(a\). A desigualdade \(gP=B-t\), junto com o limite superior desse intervalo e \(g=ab\), limita também \(a\). Em cada subintervalo da razão, as duas estimativas para as somas dão um intervalo necessário para \(B-t\). O sinal no determinante fixa a classe \(P\equiv\mp16s^{-1}\pmod r\). Testam-se ambas as classes e todos os seus representantes no intervalo inteiro de \(P\). A contagem de pares ímpares foi também obtida por somas de pisos inteiros.

| Faixa de \(P\) | Candidatos examinados | Resultado |
|---|---:|---|
| \(1\le P\le50\,000\,000\) | 1.900.975 centros coprimos | Nenhum satisfaz determinante e altura |
| \(P\ge50\,000\,001\) | 1.911.417.797 pares ímpares \((a,b)\), contando \(c\) | Três pontos nas progressões; nenhum satisfaz todas as condições inteiras |

As duas faixas cobrem todos os valores positivos de \(P\). Isso exclui o cofator 31 e completa a demonstração da afirmação inicial. Os três pontos da malha de 64 células falham por paridade ou pela exigência de divisibilidade por 31. Uma segunda malha, com 32 células mais largas, deixa quatro pontos e os quatro também falham. O lema Lean `two_prime_divisors` verifica a dedução final sob a premissa explícita \(V_0\ne31\). Essa premissa é provada pela análise e pelos certificados externos. [Lema em Lean](../norma-do-candidato/CofatorDaNorma.lean) · [Demonstração da faixa inferior](../centros-primitivos/CentrosPrimitivos.md) · [Demonstração da faixa superior](../altura-e-determinante/AlturaEDeterminante.md) · [Resultado da segunda malha](../altura-e-determinante/full-32.json)

Para reproduzir a classificação, execute `python -B replay.py` neste diretório com Go 1.25 ou posterior. O programa recompila os dois verificadores e recalcula os intervalos. [Verificador integrado](replay.py)

Uma segunda solução ainda poderia ter um produto não quadrado em cada vizinho, como ocorre no encontro conhecido \(28\), ou ter um vizinho quadrado com dois ou mais primos distintos no cofator. A exclusão demonstrada aqui deixa essas possibilidades em aberto. [Pergunta original](https://mathoverflow.net/questions/212985)
