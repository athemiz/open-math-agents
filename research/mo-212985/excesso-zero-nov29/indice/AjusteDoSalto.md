# Um ajuste do excesso que preserva o encontro inferior

Escreva $T(t)=t(t+1)/2$, $P(x)=\sum_{q\le x,\ q\text{ primo}}q$ e $C(x)=T(x)-P(x)$. Fixe um encontro inferior genuíno $Y=T(t)=C(B)$, com $B$ não primo. Tome o primeiro primo $p$ com $P(p)\ge Y$ e escreva $E=P(p)-Y\in[0,p)$. O teorema dos números primos dá $B\sim t\sim p/\sqrt{\log p}$, de modo que $B<p/6$ para todo encontro suficientemente grande. [Estimativas genuínas dos cortes](../../centro-comum-nov29/FullExpansion.md)

Fixe um parâmetro $A>0$ e um inteiro par $M\le(\log p)^A$. Para cada inteiro $e\in[0,p)$ existe um conjunto $S$ obtido dos primos por mudanças de pertinência somente em

\[
(p/6,5p/6)\ \cup\ (7p/6,3p)
\]

tal que, com $P_S$ denotando a soma sobre $S$ e $C_S=T-P_S$,

\[
 T(t)=C_S(B),\qquad P_S(p)=Y+e,
 \qquad p\text{ é o primeiro elemento de }S
               \text{ cujo prefixo alcança }Y.
\]

Todo número inserido é composto, ímpar e coprimo a $M$. Se $e-E$ é par, são necessárias no máximo quatro alterações de pertinência em cada janela e a contagem em $p$ permanece exata. Se $e-E$ é ímpar, são necessárias no máximo três em cada janela. A contagem em $p$ muda então por exatamente uma unidade, com o sinal de $e-E$. A soma e a contagem voltam a coincidir com as genuínas a partir de $3p$.

Como $B<p/6$, o encontro inferior preserva toda a lista genuína de primos até o corte. Também preservamos o próprio $p$, todos os rótulos no intervalo $[5p/6,7p/6]$ e os dois valores racionais $(2p+1)/(2t+1)$ e $(2t+1)/(4(B-t))$. As diferenças entre prefixos com os dois extremos nesse intervalo são iguais às genuínas. Para preservar em $p$ também as contagens em cada classe módulo $M$, basta impor $e\equiv E\pmod M$. Neste caso, as contagens e as somas por classe módulo $M$ também retornam exatamente a partir de $3p$.

## Escolha das alterações

Fixe dois primos ímpares distintos $\ell,\ell'$ que não dividam $M$, ambos de ordem no máximo uma potência fixa de $\log p$. Isso é uniforme para $M\le(\log p)^A$. Pelo limite de Chebyshev para a soma de $\log q$ sobre primos $q$, o produto dos primos até $c_A\log\log p$ excede $M(c_A\log\log p)^2$ para uma constante $c_A$ suficientemente grande. Logo ao menos dois primos nesse intervalo não dividem $M$, e como $M$ é par ambos são ímpares. Para qualquer classe reduzida de módulo divisor de $M\ell\ell'$, Siegel–Walfisz garante um número crescente de primos em cada banda proporcional fixa usada abaixo. Podemos assim evitar uma lista de tamanho limitado de rótulos já usados. Para $M$ fixo, o teorema dos números primos em progressões de módulo fixo basta. [Walfisz, *Zur additiven Zahlentheorie. II*](https://doi.org/10.1007/BF01218882)

Para implementar um deslocamento par assinado $s$ com $\ell\nmid s$, retire um primo $q$ e insira $q+s$. Escolha $q\equiv-s\pmod\ell$. Para cada primo ímpar $\lambda\mid M$, evite os resíduos $0,-s$ módulo $\lambda$, e, em $2$, use um resíduo ímpar. O teorema chinês dos restos fornece uma classe reduzida para $q$. Assim $q+s$ é composto, pois tem o divisor $\ell$ e é maior que $\ell$. Se $M\mid s$, podemos escolher $q$ na classe fixa $1\bmod M$, o que preserva todas as contagens módulo $M$ nessa troca. A banda de escolha de $q$ depende do sinal de $s$ e garante a posição de $q+s$.

Todo deslocamento par não nulo $s$ se decompõe em até dois deslocamentos pares de mesmo sinal, nenhum múltiplo de $\ell$, cada um com módulo no máximo $|s|/2+4$. Para $s=2n>0$ e $n\ge4$, escolha $a$ entre $\lfloor n/2\rfloor,\lfloor n/2\rfloor+1,\lfloor n/2\rfloor+2$ com $a\not\equiv0,n\pmod\ell$. Os outros casos são imediatos com partes de tamanhos $1,2$ em unidades de dois. Para $s<0$ aplique o mesmo argumento a $-s$. Se $M\mid s$, opere em unidades de $M$ em vez de dois. O limite passa para $|s|/2+2M$, ainda suficiente nas bandas escolhidas.

Ponha $s=e-E$. Se $s$ for par, use a decomposição precedente. Para um deslocamento positivo, escolha o primo de cada troca em $(0{,}21p,0{,}24p)$. Para um negativo escolha em $(0{,}76p,0{,}79p)$. Como cada deslocamento tem módulo no máximo $p/2+o(p)$, todas essas alterações ficam em $(p/6,5p/6)$.

Se $s$ for ímpar, implemente primeiro uma única alteração com massa $m\in(0{,}44p,0{,}46p)$ e com sinal igual ao de $s$. Escolha $m$ em uma classe reduzida módulo $\ell$ diferente de $|s|\bmod\ell$. Para uma retirada, tome $m$ primo. Para uma inserção, tome $m$ divisível por $\ell'$ e coprimo a $M$, por congruências compatíveis. O deslocamento restante $s-\operatorname{sgn}(s)m$ é par, não múltiplo de $\ell$ e tem módulo menor que $0{,}56p$. Uma única troca como acima, nas mesmas bandas, realiza esse restante dentro do suporte desejado. As escolhas podem evitar todas as colisões entre alterações.

Para compensar acima de $p$, repita a operação com deslocamento $-s$, usando as bandas $(1{,}24p,1{,}28p)$ e $(2{,}65p,2{,}70p)$ para os primos das trocas. Se a compensação for ímpar, tome a alteração isolada na banda $(1{,}20p,1{,}23p)$. O restante tem módulo menor que $1{,}23p$ e cabe em uma troca. Isso restaura os dois totais a partir de $3p$. Se $M\mid s$, todas as trocas podem usar a mesma classe $1\bmod M$ nas duas janelas e a compensação é exata em cada classe.

Em $p$ a soma modificada é $Y+e$ e a soma imediatamente antes de acrescentar $p$ é $Y+e-p<Y$. A monotonicidade dos prefixos dá a afirmação de primeiro cruzamento. A paridade do deslocamento e a variação da contagem são iguais, porque cada rótulo alterado é ímpar. A variação de uma unidade para um deslocamento ímpar tem, por isso, módulo mínimo. Para deslocamento par com contagem fixa, uma única troca modifica a massa por menos de $2p/3$ no suporte estipulado. Logo quatro alterações são de fato necessárias no pior caso $|s|>2p/3$.

## Dados preservados e precisão do teste

Tomar $M=\operatorname{lcm}(1,\ldots,\lfloor A_1\log\log p\rfloor)$ para qualquer $A_1>0$ preserva a ausência de fatores primos até esse limiar em todos os rótulos inseridos, pois $\log M=\psi(\lfloor A_1\log\log p\rfloor)=O_{A_1}(\log\log p)$. Se $E\equiv e\pmod M$, as contagens em classes para todos esses módulos permanecem exatas no corte. A construção também permite qualquer valor de $e$ sem essa exigência de contagens por classe. Em particular se $M\mid E$, os valores $e=0$ e $e=M<p$ podem ter os mesmos rótulos e os mesmos resíduos das somas por classe na vizinhança do salto, com contagens iguais. Diferenças locais, razões dos centros e congruências nesse pequeno módulo são compatíveis com as duas escolhas.

Em qualquer altura, as alterações produzem discrepância de contagem $O(1)$ e discrepância de massa $O(x)$, pois todos os rótulos alterados são comparáveis a $p$ e não há discrepância fora do suporte total. Por isso todas as ordens fixas da expansão logarítmica dos prefixos continuam válidas. A informação que distingue os excessos no salto é a massa absoluta do prefixo genuíno até $p$, ou uma condição que a determine com a precisão correspondente. Em particular, a congruência da massa absoluta módulo $p$ continua a distinguir cada excesso $e$ no intervalo permitido.

O resultado compara entradas para um único alvo genuíno. A construção usa a identidade inferior real desde o começo. Ao alterar apenas os termos acima de $B$, ela permite escolher o valor exato do excesso. Para resolver a conjectura permanece necessário determinar esse excesso na sequência dos primos verdadeiros. [Problema original](https://mathoverflow.net/questions/212985)

## Controles exatos

O verificador calcula as somas genuínas em $B,p$ com o algoritmo de Deléglise–Rivat do primesum e verifica por divisão de teste a primalidade dos elementos retirados. Também verifica o suporte, a coprimalidade, a variação dos prefixos e a compensação total. Os dois encontros inferiores abaixo são genuínos e vêm da cobertura computada anteriormente. Embora nesses exemplos finitos $B>p/6$, as alterações escolhidas estão acima de $B$.

| $B$ | $p$ | $E$ | $M$ | Excessos obtidos | Alterações em cada janela |
|---:|---:|---:|---:|---:|---:|
| $663430730$ | $2983842709$ | $989163265$ | $30$ | $0$ e $p-1$ | $3$ |
| $19124668901030$ | $106016100865679$ | $38766980862476$ | $150988$ | $0$ e $150988$ | $2$ |

No segundo controle, todas as alterações dos dois conjuntos se dão na classe $1\bmod 150988$. As duas somas obtidas têm resíduos iguais módulo $150988$ e a mesma contagem em cada classe.

O verificador pode ser executado deste diretório com `python -B check.py /caminho/para/primesum`. [Verificador](check.py) · [Dados dos encontros](../../cobertura_36t.json)
