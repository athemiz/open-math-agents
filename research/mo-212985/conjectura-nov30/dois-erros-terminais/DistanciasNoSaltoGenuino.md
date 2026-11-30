# Distâncias aos dois prefixos dentro do salto primo genuíno

Sejam \(P(x)\) a soma dos primos até \(x\), \(T(t)=t(t+1)/2\) e \(C(B)=T(B)-P(B)\). Parta de um encontro inferior verdadeiro \(Y=T(t)=C(B)\), em que \(B\) é não primo. Tome \(p\) o primeiro primo com \(P(p)\ge Y\), \(u\) seu predecessor primo e \(E=P(p)-Y\). Escreva \(h=B-t,\ L=\log B\) e suponha \(L>31.4\).

**Em todo o salto \((P(u),P(p)]\), os triangulares distintos de \(Y\) têm distância pelo menos \(h\) de todo prefixo não primo.** A distância é determinada pela palavra de primalidade em no máximo \(2\lceil1.1\sqrt L\rceil\) posições de cada lado de \(B\). Além disso, **há no máximo um triangular no salto a distância \(B/(5\sqrt L)\) tanto da sequência não prima quanto de um dos dois extremos primos**. Este segundo enunciado usa as distâncias nos dois extremos do mesmo salto, inclusive quando o extremo mais próximo de um triangular está do lado oposto ao de outro. [Separação anterior dos encontros genuínos no salto](../../SpacingAtLowerCoincidences.md)

## Os quatro erros exatos

Numere os não primos consecutivos ao redor de \(B\) como \(B_j\), com \(B_0=B\), e tome \(K=\lceil1.1\sqrt L\rceil\). Para todo inteiro \(k\) com \(Z_k=T(t+k)\in(P(u),P(p)]\), temos \(|k|\le K\). Escreva \(\Delta_k=Z_k-Y\). Os erros primos são
\[
   Z_k-P(u)=p-E+\Delta_k,\qquad P(p)-Z_k=E-\Delta_k.
\]
Para \(k>0\), os vizinhos inferiores são \(C(B_{k-1})\) e \(C(B_k)\). Seus erros, em ordem crescente dos prefixos, são \(B_k-D_k\) e \(D_k\), onde
\[
 D_k=C(B_k)-Z_k=kh+\sum_{i=1}^{k}(B_i-B-i),\qquad
 kh\le D_k\le kh+T(k).
\]
Para \(k=-r<0\), os vizinhos inferiores são \(C(B_{-r})\) e \(C(B_{-r+1})\). Seus erros são \(D_{-r}\) e \(B_{-r+1}-D_{-r}\), onde
\[
 D_{-r}=Z_{-r}-C(B_{-r})
       =rh-\sum_{i=0}^{r-1}(B-B_{-i}-i),\qquad
 rh-T(r-1)\le D_{-r}\le rh.
\]
Para \(k=0\), a distância é \(D_0=0\) e o corte exato é \(B_0\). As fórmulas para \(D_k\) resultam de subtrair as parcelas dos prefixos termo a termo. Cada incremento entre não primos é 1 ou 2, pois todo par maior que 2 é não primo. Logo cada diferença entre parênteses pertence a \([0,i]\). Equivalentemente, é a contagem de primos atravessados entre \(B\) e \(B_{\pm i}\), na direção indicada. Em particular, o erro inferior mais próximo cresce estritamente conforme \(|k|\) aumenta em cada lado. O aumento é \(h+B_k-B-k\) no lado positivo e \(h-(B-B_{-r}-r)\) ao passar de \(-r\) para \(-(r+1)\).

Para justificar as margens, use as cotas genuínas
\[
.98B<t,\qquad \frac{B}{2L}<h<\frac{.52B}{L},
\qquad .97B\sqrt L<p<1.05B\sqrt L,\qquad B>100L^3.
\]
Para a cota inferior de \(p\), as estimativas de Axler dão \(2Y/B^2>1-1.02/L\) e \(2P(5B)/B^2<25(1.02)/L<2Y/B^2\), logo \(p>5B\). Em \(p\), \(Y\le P(p)<1.02p^2/(2\log p)\), de modo que \(p^2/(B^2 L)>(1-1.02/L)/1.02>.97^2\). [Axler, Teoremas 1.1–1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Para \(k>0\), \(Z_k-Y\ge k(t+1)\) e \(Z_k-Y<p\), logo \(k<1.1\sqrt L\). Para \(k=-r<0\), inicialmente \(Y-Z_{-r}=r(2t-r+1)/2\ge rt/2\) dá \(r<2.15\sqrt L\). Como então \(t-(r-1)/2>.97B\), a mesma diferença é maior que \(.97Br\), e \(r<1.1\sqrt L\). As cotas dão \(K\le1.28\sqrt L\), \(K<.01B\), \(h-(K-1)/2>.49B/L\) e \(Kh+T(K)<B/4\). Por exemplo, \(Kh/B\le .6656/\sqrt L\) e \(T(K)<2L\). Assim \(0<D_k<B/4\) para \(k\ne0\), e cada salto inferior que aparece nas fórmulas é pelo menos \(B-2K>.98B\). Isso prova que são os vizinhos corretos e \(D_k\) é a menor das duas distâncias. Temos \(D_k\ge h\) também para \(k<0\), pois \(rh-T(r-1)-h=(r-1)(h-r/2)\ge0\). [Margens para \(t,h,B\)](../../conjectura-nov29/area-dos-dois-cortes/README.md) · [Margens para \(p\)](../divisores-nos-centros/DoisDivisoresNaTravessia.md)

## Erros pequenos nos dois lados do salto

Sejam \(R_P,R_C\ge0\) margens para a distância prima e a distância não prima, respectivamente. Suponha \(2R_P<p\) e que haja triangulares \(Z_{k_-}, Z_{k_+}\) no salto com
\[
Z_{k_-}-P(u)\le R_P,\qquad P(p)-Z_{k_+}\le R_P,\qquad
D_{k_-},D_{k_+}\le R_C .
\]
Então necessariamente \(J=k_+-k_->0\) e
\[
 p-2R_P\ \le\ Z_{k_+}-Z_{k_-}\ \le\ J(t+K),
\qquad
 2R_C\ \ge\ J\left(h-\frac{K-1}{2}\right).                 \tag{1}
\]
A primeira relação usa a soma dos \(J\) incrementos triangulares. A segunda segue de \(D_k\ge |k|(h-(K-1)/2)\) de cada lado e \(|k_-|+|k_+|\ge J\). Em particular, \(R_P=R_C=B/(5\sqrt L)\) é impossível. De fato, \(p-2R_P>.95B\sqrt L\) e \(t+K<1.01B\), logo \(J>.94\sqrt L\). A segunda relação daria \(R_C>.2303B/\sqrt L\). Dois candidatos próximos do mesmo extremo também são impossíveis nessa margem, pois o menor salto triangular no intervalo excede \(t-K>.97B\).

Assintoticamente, se \(R_P=O(B/\sqrt L)\), a condição (1) exige
\[
               R_C\ge\left(\frac14-o(1)\right)\frac B{\sqrt L}.
\]
Com efeito, nos encontros inferiores \(p\sim B\sqrt L\), \(t\sim B\) e \(h\sim B/(2L)\). A primeira relação vem de \(P(p)=C(B)+O(p)\) e \(P(x)\sim x^2/(2\log x)\), e a última vem de \(2P(B)=h(B+t+1)\).

Há ainda uma condição inteira conjunta nos dois erros primos. Se \(R_-=Z_{k_-}-P(u)\) e \(R_+=P(p)-Z_{k_+}\), então
\[
    R_-+R_+=p-\frac{J(2t+k_-+k_++1)}2.
\]
Em particular \(R_-+R_+\equiv p\pmod{J/\gcd(J,2)}\), pois o segundo fator é par quando \(J\) é ímpar. Isso permite excluir margens pequenas adicionais quando o resto de \(p\) é maior que \(2R_P\). A desigualdade \(D_k\ge h\) para \(k\ne0\) deixa um único índice quando se pede erro inferior estritamente menor que \(h\). Nesse índice, \(k=0\), a conjectura requer demonstrar \(E>0\) para todo novo encontro inferior.

## Verificação com prefixos genuínos

O verificador separa os 73 triangulares nos 19 saltos associados aos encontros catalogados depois de 28. Ele usa as somas genuínas já verificadas no catálogo e recompõe as somas locais de não primos termo a termo pelo crivo e pela divisão. Confere os quatro erros em cada triangular. Com \(R=B/(5\sqrt{\log B})\), apenas o índice \(k=0\) do encontro em \(B=11\,504\,355\) satisfaz a margem conjunta, com excesso primo de \(183\,437\). [Catálogo de somas genuínas](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Verificador](conferir_distancias.py)

No maior encontro inferior do catálogo, \(B=19\,124\,668\,901\,030\), os seis triangulares têm as seguintes distâncias às duas sequências.

| \(k\) | Menor erro primo | Menor erro não primo |
|---:|---:|---:|
| \(-3\) | \(10\,837\,077\,424\,314\) | \(961\,964\,124\,198\) |
| \(-2\) | \(29\,641\,091\,617\,276\) | \(641\,309\,416\,132\) |
| \(-1\) | \(48\,445\,105\,810\,239\) | \(320\,654\,708\,066\) |
| \(0\) | \(38\,766\,980\,862\,476\) | \(0\) |
| \(1\) | \(19\,962\,966\,669\,511\) | \(320\,654\,708\,066\) |
| \(2\) | \(1\,158\,952\,476\,545\) | \(641\,309\,416\,132\) |

Execute na pasta da nota com Python 3.12.

```powershell
python -B conferir_distancias.py
```
