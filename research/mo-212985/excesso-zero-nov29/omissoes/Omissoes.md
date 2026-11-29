# Omissões de primos genuínos com o primo terminal retido

Escreva $P(v)$ para a soma dos primos até $v$, $T(t)=t(t+1)/2$ e $C(v)=T(v)-P(v)$. Para um alvo inteiro positivo $Y$, sejam $p$ o primeiro primo com $P(p)\ge Y$ e $B$ o primeiro corte com $C(B)\ge Y$. Uma representação por omissões é

\[
Y=P(q)-\sum_{r\in D}r,
\qquad D\subset\{r\text{ primo}: B<r<q\},\quad q\text{ primo}.
\]

Assim todos os primos até $B$ ficam no prefixo e o primo terminal $q$ também fica. Os elementos omitidos são primos verdadeiros e distintos. A representação usa um subconjunto do prefixo genuíno. Apenas o caso $D=\varnothing$ certifica que $Y$ é uma soma prima de prefixo.

Com corte superior livre, exigir que o terminal fique não altera o mínimo. Se uma representação omite o próprio terminal, pode-se retroceder o corte ao maior primo retido e retirar da lista todas as omissões acima dele. O valor representado permanece igual e o número de omissões diminui. Como $Y>0$, sempre há um primo retido.

Todo alvo inteiro suficientemente grande admite uma representação com **exatamente três omissões** e com $q$ entre $p$ e seus dois sucessores. Em particular isso vale em todo acerto inferior suficientemente grande $T(t)=C(B)$. Para os 21 acertos inferiores da tabela contínua arquivada, os mínimos são um caso com zero, nenhum com um, treze com dois, cinco com três, um com quatro e um impossível. [Inventário de cortes genuínos](../../cobertura_36t.json) · [Cobertura contínua dos acertos inferiores](../../ContinuousCoverage36200.md)

## Quais cortes podem funcionar

Ponhamos $E=P(p)-Y$, de modo que $0\le E<p$. Numere os primos a partir do primeiro corte por $p_0=p,p_1,p_2,\ldots$. O corte de qualquer representação satisfaz $q\ge p$, pois as omissões só diminuem a soma. Para $q=p_j$, a massa a omitir é

\[
N_j=E+p_1+\cdots+p_j.
\]

Se forem omitidos $m\ge1$ primos, então $j<m$. De fato, se $j\ge m$, a massa $N_j$ é pelo menos $p_{j-m+1}+\cdots+p_j$. Os $m$ maiores primos antes de $p_j$ somam $p_{j-m}+\cdots+p_{j-1}$, um valor estritamente menor. O limite usa a retenção de $q$.

Quando $B\ge2$ e $p$ é ímpar, todas as parcelas omitidas e todos os sucessores de $p$ são ímpares. Portanto $j\equiv m-E\pmod2$. Seguem os testes exatos:

- Zero omissões exige e equivale a $E=0$, com $q=p$.
- Uma omissão exige e equivale a $E$ primo com $B<E<p$, e só pode usar $q=p$.
- Duas omissões usam somente $j=0$ se $E$ for par e $j=1$ se $E$ for ímpar. Com esse único $q=p_j$, exigem um par de primos distintos $B<a<N_j-a<q$. Em particular $N_j\le2B$ exclui o par. Quando for preciso enumerar, basta testar $a$ entre $\max(B+1,N_j-q+1)$ e $\min(q-2,\lfloor(N_j-1)/2\rfloor)$.

## A construção com três omissões

Para alvos crescendo, o teorema dos números primos e a soma parcial dão $Y\sim P(p)\sim p^2/(2\log p)$ e $C(B)\sim B^2/2$. Como $0\le C(B)-Y<B$ no primeiro corte, segue $B\sim p/\sqrt{\log p}=o(p)$. Para $j=1,2$, os sucessores satisfazem $p_j\sim p$. Escolha agora um total ímpar com a terça parte afastada dos dois extremos de $(B,q)$ por uma distância de ordem $p$:

| Condição | Corte $q$ | Total a omitir |
|---|---:|---|
| $E$ par | $p_1$ | $E+p_1$, entre $(1+o(1))p$ e $(2+o(1))p$ |
| $E$ ímpar e $E\ge p/3$ | $p$ | $E$, entre $p/3$ e $p$ |
| $E$ ímpar e $E<p/3$ | $p_2$ | $E+p_1+p_2$, entre $(2+o(1))p$ e $(7/3+o(1))p$ |

O teorema de Matomäki, Maynard e Shao dá três primos somando esse total $N_j$, cada um a distância $O(N_j^\theta)$ de $N_j/3$ para um $\theta$ fixo entre $11/20$ e $1$. Portanto todos ficam estritamente entre $B$ e $q$ nos três casos. Para exigir que sejam distintos, escolha as classes auxiliares da prova do Teorema 2.1 também distintas módulo 11. A soma de três classes não nulas distintas pode atingir todo resto módulo 11: use $(1,2,8)$ para zero e multiplique $(1,2,9)$ por qualquer resto não nulo para atingir esse resto. Em cada outro primo ímpar do módulo auxiliar qualquer alvo é soma de três unidades, pois qualquer resto é soma de duas unidades. Em 2 o total ímpar é compatível com três unidades. O teorema chinês dos restos reúne as escolhas e o módulo auxiliar contém 11 para argumentos suficientemente grandes. As estimativas na prova valem para qualquer tripla admissível de classes, de modo que os três primos produzidos são distintos. [Matomäki–Maynard–Shao, Teorema 1.1 e prova do Teorema 2.1, escolha das classes](https://arxiv.org/pdf/1610.02017#page=5)

Há infinitos alvos arbitrários para os quais três é o mínimo. Para cada primo grande $p$, tome $Y=P(p)-2$. Seu excesso é $E=2$ e seu corte canônico tem $B>2$. Não vale nenhum dos três testes para zero, uma ou duas omissões. A construção usa $q=p_1$ e omite três primos distintos somando $p_1+2$.

Há também infinitos **alvos triangulares** com mínimo três, embora os exemplos dessa família tenham excesso inferior positivo. Use o resultado de discrepância com resíduos de contagem, equação (6), com $M=4$, $t\equiv0\pmod4$ e a contagem superior $K(t)\equiv1\pmod4$. Então $T(t)$ e $P(p)$ são ambos pares, já que $P(p)\equiv K(t)-1\pmod2$. Nesse resultado $0<E/p=\rho_P<e^{-\sigma Z/4}$, com $Z=(\log t)^{3/5}(\log\log t)^{-1/5}$, logo $0<E=o(B)$ pois $p/B\asymp\sqrt{\log t}$. Isso também elimina zero, uma ou duas omissões, e três funcionam. [Recorrência com resíduos de contagem e excessos positivos](../../pivot_sieve244_exact.md)

## Os mínimos dos 21 acertos inferiores

Cada linha usa $Y=C(B)=T(t)$ genuíno. Deléglise–Rivat e Lagarias–Miller–Odlyzko deram as mesmas somas $P(B)$ e $P(p)$ em todos os 21 casos. Na linha $Y=1$ qualquer soma que retenha $q$ é pelo menos 2, mesmo com mais omissões. Em todas as demais, o verificador testa exatamente os critérios anteriores e certifica as testemunhas por divisão por todos os primos até a raiz quadrada. Também verifica que $q$ ocorre na posição sucessora indicada, com todos os possíveis primos entre os cortes testados.

| Corte inferior $B$ | Primeiro primo $p$ | Mínimo | Corte retido $q$ | Primos omitidos |
|---:|---:|---:|---:|:---|
| 1 | 2 | impossível | | |
| 9 | 11 | 0 | 11 | nenhum |
| 34 | 59 | 3 | 67 | 37, 43, 53 |
| 160 | 347 | 3 | 349 | 167, 197, 227 |
| 989 | 2467 | 4 | 2477 | 1279, 1327, 1361, 1429 |
| 1575 | 4091 | 2 | 4093 | 3931, 4007 |
| 2923 | 7937 | 2 | 7949 | 5641, 5737 |
| 30808 | 96731 | 3 | 96737 | 40961, 41047, 41141 |
| 41653 | 132911 | 2 | 132929 | 93763, 93979 |
| 472830 | 1686749 | 2 | 1686749 | 798871, 798961 |
| 1877617 | 7065041 | 2 | 7065089 | 6517747, 6517891 |
| 2432340 | 9239887 | 3 | 9239933 | 3520163, 3520427, 3520667 |
| 11504355 | 46077943 | 2 | 46077961 | 23130509, 23130889 |
| 41577291 | 173297087 | 2 | 173297107 | 137306969, 137307403 |
| 58350828 | 245648639 | 2 | 245648659 | 193819079, 193819123 |
| 87388600 | 372208231 | 2 | 372208231 | 109765153, 109765393 |
| 304770375 | 1343338849 | 2 | 1343338879 | 1311495677, 1311496463 |
| 419791181 | 1865955979 | 2 | 1865955997 | 1074525533, 1074526199 |
| 663430730 | 2983842709 | 2 | 2983842733 | 1986502957, 1986503041 |
| 17009850813 | 82559408543 | 3 | 82559408641 | 37819338343, 37819338521, 37819338701 |
| 19124668901030 | 106016100865679 | 2 | 106016100865679 | 19383490431049, 19383490431427 |

Nenhum excesso $E>B$ da tabela pode ser a única omissão. Todos são divisíveis por 2, 3 ou 5, exceto $141989543=7537\cdot18839$. Nos seis cortes com mínimo três ou quatro, o único total candidato a duas omissões é no máximo $2B$. O caso que requer quatro é $Y=415416$, com $B=989$, $p=2467$ e $E=446$. Três omissões só poderiam usar $j=1$ pela paridade, mas $N_1=446+2473=2919<3B$. Já em $q=p_2=2477$ as quatro parcelas da tabela somam $5396=446+2473+2477$.

Neste diretório, rode `python -B check_omissoes.py`. Para recalcular as somas nos dois cortes genuínos de cada linha por Deléglise–Rivat e Lagarias–Miller–Odlyzko, passe `--primesum /caminho/para/primesum`. As diferenças entre o primeiro corte e $q$ são então obtidas somando os sucessores certificados. [Verificador](check_omissoes.py)
## Certificado em Lean para o mínimo quatro

Para o valor triangular 415416, o Lean verifica tanto a representação com quatro omissões quanto a impossibilidade de usar três ou menos, permitindo qualquer primo terminal. O lema geral `successor_index_lt` limita o número de sucessores que podem ser percorridos quando há omissões. O arquivo imprime os axiomas das duas conclusões e dos lemas que identificam os cortes. [Demonstração em Lean](QuatroOmissoes.lean)
