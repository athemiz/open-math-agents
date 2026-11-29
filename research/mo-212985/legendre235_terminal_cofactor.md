# O cofator da soma de intervalo no primo terminal

Em uma eventual segunda coincidência, escreva
\(Y=P(p)=C(B)=T(t)\), \(U=P(B)\), \(S=Y-U\), \(h=B-t\),
\(J=B+t+1\). O primo terminal é \(p\) e seu predecessor é \(p^-\).
As cotas da faixa dão \(p>5B\), \(2S<B^2\) e \(2t\ge B\).
[Cotas utilizadas](legendre235_rank_note.md)

## Exclusão pela fatoração de Pell

As identidades \(8Y+1=(J-h)^2\) e \(2U=hJ\) dão
\[
8S=(J-3h)^2-(8h^2+1).
\]
Se \(8h^2+1=x^2\), com \(x>0\), então \(x\le3h\). Além disso
\(J-3h=2B+1-4h\ge1\), pois \(2t\ge B\). Como \(S>0\), os inteiros
\(J-3h-x\) e \(J-3h+x\) são positivos e no máximo \(J\). Seu produto
é \(8S\). Portanto **nenhum primo maior que \(J\) divide \(S\)** nessa
família, e em particular \(p\nmid S\). O Lean verificou a identidade,
o tamanho dos dois fatores e a exclusão para cada primo maior que \(J\).
[Teorema formal](QuadradoPellNaDiferenca.lean)

Se \(p\mid S\), segue também que \(8h^2+1\) é quadrado **não nulo módulo
\(p\)**, mas não é quadrado inteiro. Como \(p>5B\), sua raiz absoluta
mínima módulo \(p\) seria \(J-3h<p/2\). Essa prova usa a fatoração real
quando o discriminante é quadrado e oferece o teste de caráter quando
ele não é. Ela não demonstra que o discriminante seja sempre quadrado
inteiro ou não resíduo módulo \(p\).

## Exclusão pelo salto primo precedente

Ponha \(W=P(p^-)=Y-p\), \(S^-=W-U=S-p\). Temos \(S^->0\) porque
\(p>5B\) e Bertrand já dá pelo menos um primo em \((B,p)\). Se
\(p\mid S\), temos \(S=pc\), \(1<c<B/10\), e portanto
\[
S^-=p(c-1).
\]
Assim **qualquer divisor primo de \(S^-\) maior que \(B/10\) tem de
ser \(p\)**. Uma hipótese adicional genuína que exclui \(p\mid S\) é
a presença de qualquer outro primo nessa faixa em \(S^-\). Também o
exclui \(S^-\) ser uma potência perfeita inteira positiva maior que 1,
pois \(v_p(S^-)=1\).

Em particular, suponha que exista um dos fatores de fronteira
\(r_Y\mid Y\) ou \(r_U\mid U\) da metade superior. Pela classificação,
\(r_Y=t\) ou \(t+1\), e \(J=2r_U\) ou \(3r_U\). Então
\[
\begin{aligned}
r_Y\mid S^- &\iff p\equiv-h(h+\epsilon)/2\pmod{r_Y},\\
r_U\mid S^- &\iff 8p\equiv h^2-1\pmod{r_U},
\end{aligned}
\]
onde \(\epsilon=1\) para \(r_Y=t\) e \(\epsilon=-1\) para \(r_Y=t+1\).
As divisões por 2 são inteiras ou equivalentes a inverter 2 no módulo
ímpar. A primeira congruência usa \(Y\equiv0\) e \(J\equiv h+\epsilon\).
A segunda usa \(U\equiv0\) e \(8Y+1=(J-h)^2\). Qualquer uma delas
exclui \(p\mid S\), pois, se \(S=pc\), forçaria \(c\equiv1\) no
respectivo primo e \(1<c<B/10<r_Y,r_U\).

Quando ambas as pontas existem, elas são distintas. Exigir que ambas
dividam \(S^-\) já é impossível independentemente de \(p\mid S\):
escrevendo \(q=r_Y\), temos \(Y=q(q+\epsilon)/2\) e
\(q r_U\ge qJ/3>q(q+\epsilon)/2=Y>S^-\). A condição útil é a divisibilidade
por **uma** das pontas. Além disso, \(r_Y\nmid W\) sempre, pois
\(W=Y-p\), enquanto \(r_U\mid S^-\) equivale a \(r_U\mid W\).

Sem a divisibilidade anterior ou a condição Pell, as duas pontas só
impõem que os dois restos escalados de \(c\), um módulo \(r_Y\) e outro
módulo \(r_U\), sejam o mesmo inteiro em \((1,B/10)\). Isso é um teste
reproduzível, mas não implica por si uma contradição. Por exemplo, os
dados **construídos** \(B=261,t=257,h=4,J=519\) têm as pontas primas
\(257,173=J/3\) e \(Y^*=33153,U^*=1038\). A diferença é
\(32115=2141\cdot15\), com primo \(2141>5B\) e \(1<15<B/10\). Esses
dados provam compatibilidade das fatorações e dos restos elementares,
e são distintos dos prefixos reais \(P(261)=6338\) e \(P(2141)=318562\).
No mesmo modelo, escolher o primo \(p=1789\) dá
\(S^*-p=257\cdot118\), e escolher \(p=1321\) dá
\(S^*-p=173\cdot178\). As duas hipóteses individuais do teste precedente
são, portanto, compatíveis com as fatorações dos índices.

## Controles com prefixos genuínos

Nos 20 cortes inferiores exatos anteriores, ambas as pontas aparecem
**separadamente** em casos reais. Em \(B=34\), \(r_Y=29\), \(U=160\) e
o primo terminal que de fato alcança 435 é 59. Temos \(S^-=221=13\cdot17\)
e \(S^-\equiv18\bmod29\). O exemplo ilustra um divisor real de \(S^-\)
acima de \(B/10\). Aqui \(p=59<5B\), fora da hipótese de tamanho do teorema.
Em \(B=41653\), \(r_U=27067\) e \(p=132911\)
dão \(S^-=696419627\equiv12784\bmod27067\). Nenhum desses pares é
triplo. Entre os cortes registrados, nenhum possui as duas pontas e o
único caso onde uma ponta divide \(S^-\) é \(28\), com \(p=11\), \(r_Y=7\)
e \(S^-=0\), fora da hipótese de positividade. Nenhum dos 20 tem
\(8h^2+1\) quadrado. [Verificador](verify_terminal_cofactor_controls.py) · [Cortes e divisores reais](legendre235_rank.json) ·
[Prefixos superiores e predecessores](cobertura_36t.json)

O caso \(p\mid S\) pode ocorrer com prefixos genuínos fora da coincidência
tripla. Para \(p=97\), o corte canônico é \(B=54\), \(Y=P(97)=1060\),
\(U=P(54)=381\), \(S=679=7p\) e \(P(89)-U=582=6p\). A igualdade
triangular falha. Nesse exemplo as somas primas genuínas realizam o salto
anterior com \(p\mid S\).
[Controle genuíno anterior](MediaNoIntervaloPrimo.md)
