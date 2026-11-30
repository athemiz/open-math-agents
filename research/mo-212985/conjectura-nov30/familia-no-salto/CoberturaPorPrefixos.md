# Como produzir uma obstrução local com somas genuínas de primos

Seja \(S=P(p)\) o primeiro prefixo que alcança um alvo triangular \(Y=T(t)=C(B)\). Ponha \(X=8S+1,\ V=X+8(t+1)\). No [critério de posto](PostoNoSaltoPrimo.md) provou-se que, se \(S>Y\), o produto \(XV\) fica estritamente entre dois quadrados. Se \(S=Y\), os dois inteiros \(X,V\) são quadrados. Uma segunda aplicação é a diagonal \(S=P(p)=C(B)\), com \(V=(2B+1)^2\). Nesse caso investigamos se \(S\) é triangular.

Em ambos os casos, um encontro triplo ocorre **se e somente se**, para **todo** prefixo primo genuíno \(W=P(v)\ne S\), o sistema projetivo abaixo tem solução em \(\mathbb Q_\ell\) para todo primo ímpar \(\ell\). Escreva \(m=S-W,\ A=X-8m,\ C=V-8m\). As coordenadas homogêneas \((r,h,z,k)\) devem satisfazer
\[
       r^2+2mAh^2=2mz^2,\qquad r^2+2mCh^2=2mk^2.
\]
Este sistema exige uma classe quadrada específica na descida da curva especializada. Por isso o teste ainda pode excluir o encontro quando a curva tem pontos de ordem infinita em outras classes. Num encontro triplo, \((4m,1,\sqrt X,\sqrt V)\) é solução racional para cada referência, inclusive se ela estiver depois de \(p\).

## Uma obstrução para cada excesso positivo

Escolha um primo ímpar \(\ell\nmid XV\) para o qual \(X\) ou \(V\) seja não resíduo. Quando \(XV\) não é quadrado, tais primos existem pelo caráter quadrático não principal de sua parte livre de quadrados e pelo teorema de Dirichlet. Se \(\operatorname{ord}_\ell(m)\) for ímpar, o sistema não tem solução em \(\mathbb Q_\ell\). Com efeito, normalize as quatro coordenadas para serem inteiras em \(\mathbb Z_\ell\), com pelo menos uma unidade. O termo \(r^2/(2m)=z^2-Ah^2\) é inteiro e, quando diferente de zero, tem valoração ímpar positiva. Reduzindo módulo \(\ell\), obtemos \(z^2=Xh^2,\ k^2=Vh^2\). Se \(h\) não fosse unidade, as quatro coordenadas seriam divisíveis por \(\ell\). Isso obrigaria \(X,V\) a serem ambos resíduos. O argumento também se aplica se \(\ell\) divide apenas um dos dois inteiros e o outro é não resíduo.

Resta produzir a referência com uma soma genuína. Para todo primo ímpar fixo \(\ell\), existem blocos arbitrariamente distantes de \(2\ell-1\) primos consecutivos que valem 1 módulo \(\ell^2\). Inclua o prefixo anterior e os \(2\ell-1\) prefixos do bloco. Módulo \(\ell^2\), suas somas são \(2\ell\) inteiros consecutivos. Duas delas valem \(S\) módulo \(\ell\) e estão separadas por \(\ell\) módulo \(\ell^2\). Ao menos uma difere de \(S\) módulo \(\ell^2\), logo dá \(\operatorname{ord}_\ell(m)=1\). Isso demonstra a recíproca com uma referência genuína. Para uma lista finita de primos \(\ell_i\), um único bloco na classe 1 módulo \(\prod_i\ell_i^2\), de comprimento \(2\max_i\ell_i-1\), serve para todos os \(S\) e todos os \(\ell_i\). Depois de fixado o bloco, suas referências precedem todos os cortes futuros. [Teorema de Shiu sobre primos consecutivos em progressão](https://doi.org/10.1112/S0024610799007863).

### Quantidade de referências anteriores

O Teorema 3.3 de Maynard também quantifica as referências do argumento não ramificado. Para \(\ell\) fixo, há \(\gg_\ell p/\log p\) blocos adequados com primeiro primo até \(p/2\) e comprimento em valor \(O(\log p)\). Cada bloco fornece um \(v<p\), e um mesmo \(v\) pertence a no máximo \(2\ell\) blocos se incluirmos seus prefixos anteriores. Portanto, quando \(X\) ou \(V\) é não resíduo nesse \(\ell\), há \(\gg_\ell p/\log p\) referências anteriores distintas para todo \(p\) suficientemente grande em função de \(\ell\). [Maynard, *Dense clusters of primes in subsets*, Teorema 3.3](https://arxiv.org/pdf/1405.2593).

## Uma obstrução usando um fator do próprio discriminante

Também se pode escolher \(\ell^e\parallel X\) com \(e\) ímpar e \(a=X/\ell^e\), ou trocar \(X\) por \(V\). Como ambos são ímpares e positivos, pelo menos uma dessas escolhas existe se um deles não é quadrado. Escolha \(m=\ell^e u\), com \(u\) unidade, de modo que \(2u(8u-a)\) seja não resíduo módulo \(\ell\). Existem exatamente \((\ell-1)/2\) escolhas de \(u\bmod\ell\). De fato, o polinômio tem duas raízes distintas e coeficiente líder quadrado. A soma de seus símbolos de Legendre é \(-1\), como se vê por completar o quadrado e contar as \(\ell-1\) soluções de uma diferença de dois quadrados igual a uma constante não nula.

Numa solução local primitiva, \(h\) seria unidade pelo mesmo argumento de redução. O termo \(r^2/(2m)\), quando não nulo, não pode ter valoração menor do que \(e\), pois \(A\) é múltiplo de \(\ell^e\) e isso daria valoração ímpar para \(z^2\). Logo \(r=\ell^e r_0\) e \(\ell^{e+1}\mid z^2\). Dividindo a primeira equação, na forma \(z^2=r^2/(2m)+Ah^2\), por \(\ell^e\), segue que
\[
                  (r_0/h)^2\equiv 2u(8u-a)\pmod\ell .
\]
A escolha de \(u\) impossibilita essa igualdade. O teorema de Shiu no módulo \(\ell^{e+1}\) fornece \(\ell^{e+1}-1\) primos consecutivos na classe 1. Os prefixos, contando o anterior, atingem todas as classes de referência necessárias. Este argumento obtém uma testemunha a partir da fatoração de \(X\) ou \(V\).

## Um conjunto explícito de referências anteriores

Para qualquer referência anterior \(v<p\), teste o símbolo de Jacobi \((X/A)\), com \(A=8P(v)+1\). Se ele for \(-1\), a própria diferença \(m=S-P(v)>0\) fornece uma obstrução. De fato, escrevendo \(n\) para a parte ímpar de \(m\), temos
\[
       (X/n)=(A/n)=(n/A)=(m/A)=(X/A).
\]
Valem a reciprocidade, \(A\equiv1\bmod8\) e \(X=A+8m\). Portanto algum primo \(\ell\) de expoente ímpar em \(m\) tem \((X/\ell)=-1\). O mesmo vale para \((V/C)\). Isso dispensa a fatoração de \(m\).

Nos 19 encontros inferiores da lista acima de 28, bastou uma das três referências \(v=2,3,5\). Nos doze encontros da diagonal diferentes de 28, bastou \(v\le37\). Mesmo a curva de posto positivo apresentada no [estudo do salto](PostoNoSaltoPrimo.md) falha no sistema marcado: \(v=13,\ m=399,\ X=3521\), com \(\operatorname{ord}_3(m)=1\) e \(X\equiv2\bmod3\).

### Um único primo auxiliar para todas as somas

Para \(\ell=103\,307\), o crivo de Eratóstenes e a soma acumulada real dão o seguinte limite incondicional. Para **todo inteiro \(S\)**, existe um primo \(v\le23\,313\,793\) tal que \(\operatorname{ord}_\ell(S-P(v))=1\). São suficientes duas referências por resíduo \(S\bmod\ell\), desde que as suas somas difiram módulo \(\ell^2\). As primeiras \(1\,466\,774\) somas já fornecem esses dois representantes em cada uma das \(103\,307\) classes. O último segundo representante tem \(v=23\,313\,793,\ P(v)=16\,520\,566\,416\,031\) e resíduo \(29\,017\). Assim, sempre que \(p>23\,313\,793\) e \(X\) ou \(V\) for não resíduo módulo esse primo fixo, uma referência **anterior** ao corte já exclui o encontro em toda altura. O limite de \(v\) vale independentemente do tamanho de \(S\).

O mesmo primo fixo foi [certificado em Lean para a lista das diagonais](../duas-alturas-primas/TrezeValores.lean). Nos doze valores documentados diferentes de 28, \(X\) é não resíduo. As referências encontradas são anteriores ao corte em oito desses casos. Por exemplo, \(v=108\,517\) serve para \(p=561\,199\); \(v=3\,188\,239\) serve para \(p=2\,597\,969\,646\,739\). [Verificador inteiro das referências](conferir_referencias.py).

A conclusão universal acima garante uma referência quando o salto ultrapassa o alvo. Para provar a conjectura, ainda é necessário demonstrar que tal obstrução sempre aparece nos cortes reais posteriores a 28. O argumento de existência parte de um discriminante não quadrado; a classificação das referências, sozinha, não estabelece essa hipótese para o próximo encontro.
