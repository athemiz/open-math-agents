# Quocientes exatos em duas escalas e o limite de uma descida

Escreva $T(t)=t(t+1)/2$, $P(x)=\sum_{q\le x,\ q\ \mathrm{primo}}q$ e $C(x)=T(x)-P(x)$ para $x$ inteiro. Uma coincidência exige $T(t)=C(B)=P(p)$. O resultado a seguir compara os primos genuínos a um conjunto que difere deles em duas janelas. Cada comparação usa os mesmos três índices $t,B,p$.

**Proposição.** Fixe $0<\eta<13/30$ e $17/30<\beta<1-\eta$. Existem primos genuínos $p$ arbitrariamente grandes, índices $t<B<p$, e conjuntos $S\subset\mathbb N_{>0}$ com as propriedades abaixo. Escreva $P_S(x)=\sum_{n\le x,\ n\in S}n$, $\pi_S(x)=\#\{n\le x:n\in S\}$ e $C_S(x)=T(x)-P_S(x)$ para $x$ inteiro.

- Temos $P(p)<T(t)<C(B)$, enquanto $P_S(p)=T(t)=C_S(B)$. O próprio $p$ continua selecionado, e $B$ é genuinamente composto e continua fora de $S$.
- O conjunto coincide com os primos até $t$. Em uma vizinhança do tamanho de uma potência positiva de cada um dos três cortes, também se recupera toda a palavra de primalidade genuína.
- Para cada $x=t,B,p$, e simultaneamente para **todos** os racionais próprios $a/b$ com $1\le a\le\lfloor p^\eta\rfloor$ e $b>a$, os valores de $P_S$ e $\pi_S$ no corte $\lfloor ax/b\rfloor$ são exatamente os genuínos. O mesmo vale se o corte for arredondado para cima, se for centrado na forma $a(x+1/2)/b-1/2$ antes de arredondar, ou se o índice inteiro obtido for deslocado por até $p^\beta$ unidades.
- As alterações estão em duas janelas, centradas em $B$ e $p$, de comprimentos $B^\beta$ e $p^\beta$. Cada janela tem balanço exato de contagem e de soma, e as contagens nos cortes centrais continuam iguais às genuínas. Há $O(B^{1-\beta}+p^{1-\beta}/\sqrt{\log p}+1)$ alterações. Cada inserção pode ser um produto de três primos distintos cujo menor fator excede a quarta raiz da inserção.

Logo, o conhecimento simultâneo de todos esses prefixos racionais, da soma e contagem genuínas até $t$ e das três palavras locais não distingue, nessa classe de conjuntos, o alvo triangular atingido do alvo perdido. A classe contém os primos genuínos e preserva os dados declarados exatamente. A proposição estabelece uma barreira de informação para essa forma de descida. A unicidade para os primos genuínos continua aberta. [Pergunta original](https://mathoverflow.net/questions/212985) · [Descida proporcional genuína](../../DescidaProporcionalDosPrefixos.md)

## Uma restrição quantitativa para duas sobreposições genuínas

Há uma obstrução separada que vale para os próprios primos. Tome dois pares genuínos $P(p)=C(B)>0$ e $P(p')=C(B')>0$. Suponha $B/3\le B'<B$, $p/3\le p'<p$ e, para $\varepsilon>0$ fixa, que os dois retrocessos satisfaçam $H_B=B-B'\ge B^{17/30+\varepsilon}$ e $H_p=p-p'\ge p^{17/30+\varepsilon}$. Escreva

$$
 \lambda_B=\frac{2B'+1}{2B+1},\qquad
 \lambda_p=\frac{2p'+1}{2p+1}.
$$

Em altura suficiente,

$$
 1-\frac{\lambda_p}{\lambda_B}
 \asymp_\varepsilon
 \frac{H_B}{B(\log B)^2}+\frac{H_p}{p\log p}.
 \tag{3}
$$

Assim o corte primo deve contrair-se mais que o corte não primo, com a diferença de escala afastada de zero pela expressão em (3). A conclusão usa as duas somas genuínas e vale antes de exigir triangularidade.

Para demonstrá-la, ponha $Q(x)=8P(x)/(2x+1)^2$. Pelo teorema dos números primos com erro clássico e soma parcial,

$$
 P(x)=\frac{x^2}{2\log x}
       \left(1+\frac1{2\log x}+O((\log x)^{-2})\right).
$$

Para $x^{17/30+\varepsilon}\le H\le x^{0.99}$, o Corolário 1.3 de Guth–Maynard e o fato de todos os pesos primos estarem entre $x$ e $x+H$ dão

$$
 P(x+H)-P(x)=\frac{xH}{\log x}\left(1+O_\varepsilon((\log x)^{-2})\right).
$$

Na razão $Q(x+H)/Q(x)$, o termo $2H/x$ da massa adicional cancela o termo $-2H/x$ do denominador. O termo seguinte, vindo do coeficiente $1/(2\log x)$ em $P(x)$, dá

$$
 \frac{Q(x+H)}{Q(x)}
    =1-\frac{H}{x\log x}
           \left(1+O_\varepsilon((\log x)^{-1})\right).
$$

Aqui $H^2/x^2=o(H/(x(\log x)^2))$ na faixa. Se $x^{0.99}<H\le2x$, divida em intervalos de comprimentos comparáveis a $x^{0.98}$, aplique a mesma estimativa e some as diferenças de $Q$. Pode-se diminuir $\varepsilon$ previamente para que os intervalos da partição estejam na faixa de Guth–Maynard. Em toda a faixa resulta

$$
 Q(x)-Q(x+H)\asymp_\varepsilon\frac{H}{x(\log x)^2}.
 \tag{4}
$$

Ponha $Z(x)=8C(x)/(2x+1)^2=1-(2x+1)^{-2}-Q(x)$. Portanto $Z(B)-Z(B')\asymp_\varepsilon H_B/(B(\log B)^2)$ e $Z(B)\sim1$. As duas igualdades de massa dão exatamente

$$
 \left(\frac{\lambda_p}{\lambda_B}\right)^2
       =\frac{Z(B')}{Z(B)}\,\frac{Q(p)}{Q(p')}.
$$

O primeiro fator está abaixo de um por quantidade da ordem da primeira parcela de (3). O segundo está abaixo de um por quantidade da ordem da segunda, pois $Q(p')\asymp1/\log p$. Os dois fatores tendem a um, o que dá (3). [Guth–Maynard, Corolário 1.3](https://arxiv.org/html/2405.20552v2#S1) · [Comparação anterior de centros exatamente proporcionais](../../SmallDenominatorScalingOfTriangularPrimePrefixes.md)

Se as duas sobreposições fossem triangulares, (4) também separaria as correções exigidas na escala triangular. A identidade inferior $(2t+1)/(2B+1)=\sqrt{1-Q(B)}$ dá

$$
 \lambda_B(t+1/2)-(t'+1/2)\asymp_\varepsilon\frac{H_B}{(\log B)^2}>0.
$$

A identidade superior $((2t+1)/(2p+1))^2=Q(p)+(2p+1)^{-2}$ dá, com o sinal oposto,

$$
 (t'+1/2)-\lambda_p(t+1/2)\asymp_\varepsilon\frac{H_p}{(\log p)^{3/2}}>0.
$$

O expoente $3/2$ vem de dividir a diferença dos quadrados pela soma de duas razões da ordem de $1/\sqrt{\log p}$. Em particular, contrair ambos os cortes por um único fator em $[1/2,1)$, com arredondamentos de erro limitado, não pode levar a outra sobreposição quando os dois retrocessos satisfazem as cotas de potência. A diferença entre os dois fatores produzidos pelo arredondamento seria apenas $O(1/B+1/p)$, enquanto (3) exige uma diferença de ordem maior. O alvo triangular da possível sobreposição menor pode ser escolhido livremente neste argumento.

## Escolha dos cortes pela própria sequência prima

A cada primo grande $p$ associe a primeira triangular $T(t)>P(p)$ de mesma paridade que $P(p)$. Em quatro índices consecutivos aparecem ambas as paridades, então $0<T(t)-P(p)=O(t)$. Tome o primeiro inteiro $B_0$ que atinge $C(B_0)\ge T(t)$ e escolha um não primo $B\ge B_0+4$ a distância limitada de $B_0$ com $C(B)\equiv T(t)\pmod2$. Para isso, a cada dois inteiros há um composto par, e um múltiplo ímpar de três ocorre em, no máximo, seis passos. O avanço inicial por quatro inteiros garante que o excesso seja positivo. A construção dá

$$
 \Delta_p=T(t)-P(p)=O(t),\qquad
 \Delta_B=C(B)-T(t)\asymp B.
$$

Ambos os excessos são pares. Pelo teorema dos números primos e soma parcial,

$$
 B\sim t\sim\frac p{\sqrt{\log p}},\qquad
 B-t\sim\frac B{2\log B}.
$$

A última relação segue de $T(B)-T(t)=P(B)+\Delta_B$ e $P(B)\sim B^2/(2\log B)$.

Se $q$ é o primo imediatamente seguinte a $p$, então

$$
 T(t(q))-T(t(p))=q+\Delta_q-\Delta_p=O(p).
$$

Aqui $q\sim p$ e, em altura suficiente, essa diferença é positiva. Levar o prefixo dos não primos desse primeiro alvo ao segundo exige $O(p/B)=O(\sqrt{\log p})$ posições, pois em cada par de posições há um composto par de tamanho pelo menos $B_0$. O avanço adicional de paridade tem comprimento limitado. Portanto $|B(q)-B(p)|=O(\sqrt{\log p})$.

Defina $r(p)=p/B(p)$. O Corolário 1.3 de Guth–Maynard implica $q-p=O_\varepsilon(p^{17/30+\varepsilon})$, para qualquer $\varepsilon>0$ fixo suficientemente pequeno, por aplicação a um intervalo iniciado em $p$. Assim

$$
 |r(q)-r(p)|
 \le\frac{q-p}{B(p)}
       +\frac{q|B(q)-B(p)|}{B(p)B(q)}
 =O_\varepsilon\!\left(p^{-13/30+\varepsilon}\sqrt{\log p}\right)
 =o(p^{-\eta}).
$$

Na última igualdade escolha $\varepsilon<13/30-\eta$. A sequência $r(p)-p^{-\eta}/2$ tende a infinito. Para cada inteiro $n$ suficientemente grande, tome o primeiro primo $p$ em que ela é pelo menos $n$. No primo anterior, ela estava abaixo de $n$. A cota dos saltos, que também vale para a pequena correção $p^{-\eta}/2$, mostra que

$$
 r(p)=n+(1/2+o(1))p^{-\eta}.
 \tag{1}
$$

Essa é uma seleção pelos **cortes genuínos**. Não exige monotonicidade de $r$ nem coeficientes de uma expansão assintótica fina. [Guth–Maynard, Corolário 1.3](https://arxiv.org/html/2405.20552v2#S1)

## Separação de todos os cortes racionais

Ponha $A=\lfloor p^\eta\rfloor$. Todo racional $b/a>n$ com $1\le a\le A$ vale ao menos $n+1/a\ge n+p^{-\eta}$. Todo racional da mesma classe à esquerda de $n$ vale no máximo $n$. Por (1), para todo inteiro $b$ e $1\le a\le A$,

$$
 |b/a-r(p)|\ge p^{-\eta}/3
$$

em altura suficiente. Se $b/a\in[r(p)/2,2r(p)]$, segue

$$
 |ap/b-B|=\frac{B}{b/a}|r(p)-b/a|
              \ge\frac{B}{6r(p)p^\eta}.
 \tag{2}
$$

Fora dessa faixa a distância é de pelo menos $B/2$. A cota (2) é $\gg p^{1-\eta}/\log p$, que domina $B^\beta$.

Além disso, $a/b\le A/(A+1)$ para um racional próprio com esse numerador. Assim todos os quocientes próprios de $p$ ficam abaixo de $p-p/(A+1)$, e todos os de $B,t$ ficam abaixo de $B-B/(A+1)$. Essas distâncias dominam, respectivamente, $p^\beta$ e $B^\beta$. Os tamanhos relativos dos cortes também mantêm os quocientes de $B,t$ longe da janela em $p$. O arredondamento muda o índice em no máximo duas unidades. Todas as distâncias anteriores dominam $p^\beta$, pois $\beta<1-\eta$. Assim também se pode deslocar o índice inteiro em até $p^\beta$ unidades sem entrar nas janelas. Um índice negativo indica o prefixo vazio.

## Alterações balanceadas

Aplique o lema de deslocamento exato por compostos ásperos em cada janela, com expoente $\beta$, primeiro com deslocamento $\Delta_B$ em $B$, depois $\Delta_p$ em $p$. O lema usa pares de subfaixas estritamente afastadas do centro e devolve o mesmo número de elementos em cada metade. O deslocamento na metade direita é o negativo do deslocamento na esquerda. Cada janela, portanto, deixa inalteradas as contagens e somas de todos os prefixos que terminam fora dela. A versão com três fatores primos distintos permite escolher o menor fator de cada inserção acima da quarta raiz. [Lema de deslocamento exato e sua prova](../../RoughCompositeSwapsInShortWindows.md)

A primeira janela termina bem abaixo da segunda. Em $B$, a massa prima sobe em $\Delta_B$ e a soma não prima cai para $T(t)$. Em $p$, a janela anterior já tem saldo zero e a massa sobe em $\Delta_p$ até $T(t)$. As contagens no centro de cada janela continuam iguais às genuínas. As subfaixas de alteração deixam vizinhanças intactas de larguras $\gg B^\beta$ e $\gg p^\beta$ em seus centros. Como $B-t\sim B/(2\log B)\gg B^\beta$, todo o prefixo até $t$ e uma vizinhança de $t$ permanecem genuínos.

A cota no número de trocas do lema é $O(1+|\Delta|/x^\beta)$ por janela em $x$. Portanto o custo é o declarado, usando $t\asymp p/\sqrt{\log p}$. Para consultar os quocientes próprios, a separação anterior põe todos os índices fora das duas janelas. Cada balanço é exato como um inteiro, sem redução modular.

A construção admite uma janela inferior com saldo central macroscópico e custo mínimo da ordem $B^{1-\beta}$ para essa largura. Com efeito, se $D(y)=\pi_S(y)-\pi(y)$ no lado esquerdo da janela, a soma parcial, quando as contagens coincidem nos dois limites desse lado, dá $\Delta_B=-\int D(y)\,dy$. Algum $|D(y)|$ é então $\gg B/B^\beta$, e cada alteração modifica a contagem em uma unidade. Esse limite explica a diferença de custo em relação aos modelos que deixam janelas de tamanho proporcional ao corte. [Construção anterior por alterações balanceadas](../../ThreePrimeFactorChanges.md)

## Uma versão com infinitos alvos

A formulação principal pode usar um novo conjunto $S$ para cada altura e restaura **todos** os quocientes, inclusive os menores. Também se pode construir um único conjunto com infinitos alvos e preservar, em cada etapa, os quocientes próprios acima de um limiar $g(p)$ qualquer que tenda a infinito. Para isso, escolha cada novo $p$ na sequência (1) tão grande que as janelas anteriores terminem antes de $g(p)$ e as novas comecem acima de todos os cortes anteriores. As janelas anteriores têm saldo global zero. Portanto todos os quocientes próprios em $[g(p),p)$ recuperam as somas e contagens genuínas em cada alvo, e os prefixos no novo índice triangular $t$ voltam a ter as somas e contagens genuínas. Abaixo de $g(p)$, os dados já existentes podem incluir uma janela anterior. A distinção é necessária nesta formulação, porque os quocientes do novo $p$ podem alcançar todas as posições em uma janela fixa muito abaixo de $\sqrt p$.

## Controle inteiro

Um crivo de Eratóstenes encontra o controle $(t,B,p)=(31\,624,33\,348,105\,211)$. As somas genuínas são $P(p)=500\,048\,608$ e $C(B)=500\,054\,618$, enquanto $T(t)=500\,054\,500$. Quatro trocas, todas acima de $t$, ajustam as duas somas centrais à triangular. Cada inserção tem três fatores primos distintos maiores que a quarta raiz da inserção. O verificador confirma os prefixos recalculando as duas somas desde 1 e verifica os 6.444 índices distintos gerados por todas as contrações racionais próprias de numerador até 4, com ambos os arredondamentos, com e sem centralização, e deslocamentos inteiros de módulo até 5. As palavras de primalidade coincidem em raio 32 nos três cortes. Este controle verifica a distinção entre as duas igualdades em um exemplo finito. [Verificador](check_quotient_example.js) · [Saída](quotient-example.json)

    node check_quotient_example.js
