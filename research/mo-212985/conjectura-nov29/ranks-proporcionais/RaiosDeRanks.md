# Exclusão das razões de ranks 6 e 17/3

Se \(p_i\) é o \(i\)-ésimo primo e \(b_j\) o \(j\)-ésimo inteiro positivo não primo, então nenhum encontro \(P(p_i)=C(b_j)\) tem \(j/i=6\) ou \(j/i=17/3\). O critério usa as somas de primos e não primos e vale também para valores comuns não triangulares.

Para uma razão reduzida \(a/b\), escreva \(i=bg\), \(j=ag\), com \(g\) inteiro positivo. O sinal de \(P(p_i)-C(b_j)\) coincide com o de

\[
U_{bg}-\frac ab V_{ag},\qquad
U_i=\frac{\sqrt{8P(p_i)+1}}i,\quad
V_j=\frac{\sqrt{8C(b_j)+1}}j.
\]

A expressão é estritamente crescente em \(g\) para \(bg\ge4\) e \(ag\ge2\), pelas monotonicidades estritas de \(U_i\) e \(V_j\). Dois valores consecutivos com sinais negativo e positivo excluem um zero nesse domínio. Para \(j/i=6\), os três valores adicionais \(g=1,2,3\) têm \(P(p_i)\le10\) e \(C(b_j)\ge T(j)\ge21\). Para \(j/i=17/3\), o único valor adicional é \(g=1\), com \(P(p_3)=10<C(b_{17})\), pois \(C(b_{17})\ge T(17)\). Aqui \(C(b_j)\ge T(j)\) porque a soma de \(j\) inteiros positivos distintos é pelo menos \(1+\cdots+j\). [Prova da monotonicidade](../ranks/RankMonotonicity.md)

| \(j/i\) | \(g\) | \(p_i\) | \(b_j\) | \(P(p_i)-C(b_j)\) |
| --- | ---: | ---: | ---: | ---: |
| 6 | 1.535.292.376.981.261 | 57.673.857.605.564.293 | 9.476.780.365.395.277 | −517.016.411.299.157 |
| 6 | 1.535.292.376.981.262 | 57.673.857.605.564.311 | 9.476.780.365.395.283 | +296.159.001.893.471 |
| \(17/3\) | 11.796.372.055.337 | 1.192.002.571.815.299 | 207.021.878.064.768 | −15.309.405.968.898 |
| \(17/3\) | 11.796.372.055.338 | 1.192.002.571.815.499 | 207.021.878.064.786 | +41.326.382.376.229 |

[Certificado da razão 6](bracket-6.json) · [Certificado da razão 17/3](bracket-17-3.json)

## Localização e verificação

[anchor.py](anchor.py) encontra \(p_i\) com a função de \(i\)-ésimo primo e localiza \(b_j\) pela equação \(b_j-\pi(b_j)=j\). Um passo aproximado para a troca de sinal divide o resíduo corrente por \(b p_i-a b_j\). Esse valor serve apenas para localizar a segunda âncora. O verificador final não usa sua precisão. [Âncora para 6](anchor-6-second.json) · [Âncora para 17/3](anchor-17-3-second.json)

[bracket.py](bracket.py) faz uma caminhada curta da âncora até a troca de sinal, retirando ou acrescentando os primos e os não primos individualmente. Depois confirma independentemente os quatro ranks reais de cada razão, por Deléglise–Rivat, enquanto a localização usou Gourdon para as contagens. Recalcula as duas somas primas \(P(p_i)\) e \(P(b_j)\) na ponta esquerda com `primesum` e usa somente os termos certificados entre os cortes para recuperar as somas na ponta direita. As classificações individuais usam Miller–Rabin nos primeiros doze primos, cuja cota validada excede todos os inteiros testados. Cada consulta externa tem limite de 170 segundos. [Sorenson e Webster](https://doi.org/10.1090/mcom/3134)

A tentativa adicional com Lagarias–Miller–Odlyzko para a soma até \(1\,192\,002\,571\,815\,299\) atingiu o limite de 170 segundos. Os certificados usam o recálculo concluído por Deléglise–Rivat.

Para reproduzir, aponte `$ray` para a pasta desta nota e `$pc` e `$ps` para os executáveis de primecount e primesum. Os dois certificados publicados usam Deléglise–Rivat para as somas. A tentativa adicional com Lagarias–Miller–Odlyzko na soma até 1.192.002.571.815.299 atingiu o limite de 170 segundos.

```powershell
python -B "$ray/bracket.py" --anchor "$ray/anchor-6-second.json" --primecount $pc --primesum $ps --out "$ray/bracket-6.json"
python -B "$ray/bracket.py" --anchor "$ray/anchor-17-3-second.json" --primecount $pc --primesum $ps --out "$ray/bracket-17-3.json"
```
