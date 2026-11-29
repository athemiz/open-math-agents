# Divisibilidade pelo último primo inferior

Sejam \(P(B)\) a soma dos primos até \(B\), \(T(t)=t(t+1)/2\) e
\(C(B)=T(B)-P(B)\). Para um corte não primo \(B\ge4\), seja \(q\) o último
primo até \(B\). **Se \(q\mid P(q)\), então \(C(B)\) nunca é triangular.**
Em particular, todo acerto isolado \(T(t)=C(B)=P(p)\) tem
\(q\nmid P(B)\). O resultado vale sem limite de altura para \(B\).

## Classificação aritmética no intervalo sem primos

Sejam \(q\ge5\) primo, \(q^+\) o primo imediatamente seguinte e
\(U=P(q)=P(B)\) para \(q\le B<q^+\). Suponha \(q\mid U\) e escreva
\(u=U/q\). Se \(C(B)=T(t)\), defina \(h=B-t\) e \(J=B+t+1\). Então
\[
0<h<J,\qquad hJ=2U,\qquad h+J=2B+1.
\]
Todos os primos até \(q\) exceto 2 são ímpares. Tirar 1 e acrescentar 2
à soma de todos os ímpares até \(q\) dá
\(U\le ((q+1)/2)^2+1\), daí \(h^2<2U<q^2\) para \(q\ge5\).
Como \(q\) é primo, \(q\mid J\). O postulado de Bertrand dá \(B<2q\),
e assim \(q<J\le2B<4q\). Restam só os casos abaixo.

| \(J\) | Condição | \(h\) | Único índice \(B\) |
| --- | --- | --- | --- |
| \(2q\) | \(u\) ímpar | \(u\) | \(q+(u-1)/2\) |
| \(3q\) | \(3\mid u\) | \(2u/3\) | \((3q+2u/3-1)/2\) |

Reciprocamente, se um índice da tabela está em \([q,q^+)\), tome
\(t=(J-h-1)/2\). As condições dão paridades opostas e \(0<h<q<J\),
portanto \(t\) é um inteiro não negativo. Como \(hJ=2U\) e \(P(B)=U\),
resulta \(C(B)=T(t)\). Assim a classificação é exata, inclusive quando a
lacuna e o quociente são fornecidos como dados inteiros.

Há também um filtro para qualquer primo \(s\) estritamente entre
\(\max(h,J/2)\) e \(B+1\). Ele é menor que \(J\) e maior que \(h\), e
nenhum múltiplo positivo de \(s\) é igual a \(J\). Portanto \(s\nmid P(B)\).
Para o próprio \(q\), a condição \(h>2(B-q)+1\) equivale a \(q>J/2\),
enquanto \(q>h\) já segue da cota pela soma dos ímpares.

## Exclusão em todas as alturas

Para \(q\ge6\,034\,256\), ponha \(w=\log q\). A cota para a lacuna real
dá \(q^+-q\le0.087q/w^3\), de modo que \(q^+<3q/2\) e o segundo índice
da tabela já está fora do domínio. [Axler, Teorema 4](https://math.colgate.edu/~integers/s52/s52.pdf)

Temos \(\log(q/2)>14\) e \(151.3/14^4<1/100\), logo
\(\vartheta(q)-\vartheta(q/2)>(0.99-1.01/2)q=0.485q\) pela estimativa
\(\lvert\vartheta(x)-x\rvert<151.3x/(\log x)^4\). Cada um dos primos
desse intervalo tem logaritmo no máximo \(w\) e é maior que \(q/2\).
Portanto \(P(q)>0.2425q^2/w>q^2/(5w)\). [Dusart, Teorema 4.2](https://piyanit.nl/wp-content/uploads/2020/10/art_10.1007_s11139-016-9839-4.pdf)

Finalmente, \(0.174/w^2<1/10\) e \(q/(10w)>w^2/60>1\). A última cota
usa \(e^w>w^3/6\). Daí
\[
2(q^+-q)+1\le 0.174q/w^3+1<q/(5w)<P(q)/q.
\]
Isso coloca o primeiro índice da tabela estritamente acima de \(q^+\).
O argumento usa cotas efetivas para as lacunas e para a soma. A seleção
dos únicos índices possíveis vem da divisibilidade exata do prefixo.

As mesmas cotas mostram que, em qualquer igualdade \(C(B)=T(t)\) com
\(q\ge6\,034\,256\), o último primo inferior \(q\) é coprimo a **ambos**
os prefixos \(P(B)\) e \(T(t)\). De fato,
\(h\ge P(q)/B>2q/(15w)\), pois \(B<3q/2\). Como
\(0.174/w^2<1/15\) e \(1<q/(15w)\), temos \(h>2(q^+-q)+1\).
Segue \(q>J/2\) e, como \(h>1\), temos \(t+1<J/2\).
A fatoração \(2T(t)=t(t+1)\) dá \(q\nmid T(t)\), e o filtro da seção
anterior dá \(q\nmid P(B)\). Assim \(q\mid P(p)\) também exclui
um acerto nesses cortes.

O complemento \(q<6\,034\,256\) foi crivado por Eratóstenes. Entre os
415.069 primos abaixo do limiar, os únicos com \(q\ge5\) e \(q\mid P(q)\)
são os três seguintes. O verificador também examinou diretamente os
valores de \(8C(B)+1\) em cada um dos intervalos correspondentes.

| \(q\) | \(q^+\) | \(P(q)\) | Índices previstos |
| ---: | ---: | ---: | --- |
| 5 | 7 | 10 | nenhum |
| 71 | 73 | 639 | 75 e 109 |
| 369119 | 369133 | 5537154119 | 376619 |

O total de primos foi refeito por Gourdon e Deléglise–Rivat, e as três
somas por Deléglise–Rivat e LMO. Para \(q=3\), \(P(3)=5\). Para \(q=2\),
o intervalo \([2,3)\) não contém um corte não primo. No acerto de valor 28,
\(B=9\), \(q=7\) e \(P(7)=17\), como exige a conclusão.
[Verificador](isolated_arithmetic_checks.py) · [Registro](isolated_arithmetic_checks.json)

A prova elimina a subfamília definida por \(q\mid P(q)\) em qualquer
altura. Ela não requer que essa divisibilidade ocorra infinitas vezes e
não resolve o caso \(q\nmid P(q)\).
