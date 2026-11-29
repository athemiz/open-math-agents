# Restos assinados até 5.000 nos encontros inferiores

Escreva \(P(B)\) para a soma dos primos até \(B\), \(T(t)=t(t+1)/2\) e \(C(B)=T(B)-P(B)\). Suponha que \(B\) seja o último não primo de um encontro genuíno \(Y=C(B)=T(t)>0\), com \(U=P(B)>0\), e ponha \(g=\gcd(B-t,B+t+1)\). Se \(B>36\,200\,000\,000\,000\) e \(U\mid Y-A\) para algum inteiro \(|A|\le5\,000\), então
\[
                      8A+1=g^2.
\]
Em particular, todo resto desse tamanho tem de ser triangular e seu índice é \((g-1)/2\). A implicação vale para cada encontro inferior isolado. Para um encontro triplo toma-se \(Y=P(p)\) na mesma condição. [Problema original](https://mathoverflow.net/questions/212985)

Juntando a cobertura menor, para **todo** resto não triangular no intervalo \([-5\,000,5\,000]\), os únicos encontros inferiores possíveis com \(U>0\) estão na tabela. As congruências da coluna do meio são lidas entre os restos não triangulares do intervalo.

| \(B\) | Restos assinados \(A\) | \(Y\) |
| ---: | --- | ---: |
| 9 | \(A\equiv11\pmod{17}\) | 28 |
| 34 | \(A\equiv115\pmod{160}\) | 435 |
| 160 | \(A\in\{-2\,624,-40,2\,544\}\) | 10.296 |

Nos cortes 34 e 160 a soma triangular fica estritamente entre prefixos primos consecutivos. Assim 28 é o único encontro triplo na união de todas essas classes não triangulares. Individualmente, uma classe contém 28 se e somente se \(A\equiv11\pmod{17}\). [Encontros inferiores e saltos primos](../../cobertura_36t.json) · [Cobertura contínua até 36,2 trilhões](../../ContinuousCoverage36200.md)

## Redução exata aos pares finais de Viète

Defina \(h=B-t\), \(J=B+t+1\), \(K=8A+1\) e \(n=4(Y-A)/U+2\). A identidade \(hJ=2U\), junto com \((J-h)^2=8Y+1\), dá
\[
 h^2+J^2-K=nhJ,\qquad n\equiv2\pmod4,\qquad g^2\mid K.
\]
Ponha \(K'=K/g^2\), \(x=h/g\), \(y=J/g\). Os dois inteiros \(x<y\) são positivos, coprimos e de paridades opostas. A troca \((x,y)\mapsto (nx-y,x)\) preserva essas condições e a equação \(x^2+y^2-K'=nxy\) sempre que \(0<nx-y<x\). O primeiro termo diminui estritamente, de modo que as trocas terminam.

- Se \(K'>0\), a troca vale enquanto \(x^2>K'\), pois \(nx-y=(x^2-K')/y\). Se parar em \(x^2=K'\), temos \(y=nx\) e a coprimalidade dá \(x=1\), logo \(K'=1\). Essa é precisamente a família permitida pelo enunciado. Para todas as outras, o par final satisfaz \(x^2<K'\), \(y\mid K'-x^2\) e \(n<y/x\le K'/x\).
- Se \(K'<0\), ponha \(F=-K'\). No par final, \(y\) e \(y'=nx-y=(x^2+F)/y\) são ambos pelo menos \(x\). A soma desses dois números é \(nx\), logo \((y-x)(y'-x)\ge0\) dá \(x^2+F=yy'\ge(n-1)x^2\). Segue que \(x^2\le F/(n-2)\). Basta enumerar os divisores \(y>x\) de \(x^2+F\) tais que \(y'\ge x\), além das condições de coprimalidade, paridade e integralidade de \(n\).

Em ambos os sinais, quando \(K\ne g^2\) e \(n>2\) temos \(|8A+1|\ge g^2(n-2)\), sem precisar fixar um intervalo para \(A\). Em particular, para \(B>B_*\) e \(|A|\le U/2\), vale \(|A|>g^2(\log B-2,02)/2-1/8\) nesse ramo. Aqui se usa \((n-2)/4=T(B)/U-1-A/U>\log B-2,02\), pela cota na próxima seção.

Cada passo se inverte unicamente por \((x,y)\mapsto(y,ny-x)\). Portanto, depois de enumerar todos os pares finais permitidos e todos os divisores ímpares \(g\) com \(g^2\mid K\), basta percorrer essas órbitas crescentes. Em cada ponto, o corte exigido é \(B=(g(x+y)-1)/2\) e a soma prima exigida é \(U=g^2xy/2\). O fator de crescimento de \(B\) a cada passo é maior que \(n/2\) porque \((n+1)y-x>ny\) e \(x+y<2y\).

## Janela logarítmica e primeira enumeração até 1.000

Ponha \(w=\log B\) e \(f_c(v)=v+v^2/2+v^3/2+cv^4\). Para \(B>B_*=36,2\cdot10^{12}\), temos \(w>31\) e os Teoremas 1.1 e 1.2 de Axler dão
\[
 f_{3/10}(1/w)<\frac{2U}{B^2}<f_{53/40}(1/w).
\]
Em particular \(U>B^2/(2w)\). As mesmas cotas dão \(w-13/25<T(B)/U<w-1/2\). Para o lado esquerdo, multiplique \(f_{53/40}(1/w)\) por \(w-13/25\) e obtenha um produto menor que 1 para \(w>31\). Para o lado direito, \((w-1/2)f_{3/10}(1/w)>1+1/(4w^2)>1+1/B\), usando \(B>4w^2\). O programa confirma \(31<\log B_*<32\) e \(B_*^2/64>10^6\). Como \(B^2/\log B\) cresce aqui, temos \(|A|/U<1/1.000\). Da relação exata
\[
                    T(B)/U=(n+2)/4+A/U
\]
obtemos \(n\ge122\) e a janela
\[
                  n/4+0,999 < \log B < n/4+1,021 .
\]
Ela tem largura \(0,022\). As órbitas crescentes podem ser encerradas definitivamente quando seu logaritmo passa da borda superior, e cada uma tem no máximo um corte dentro da janela. Para \(|A|\le1.000\), as restrições do par final reduzem o maior \(x\) a 65 para \(K'>0\) e a 8 para \(K'<0\). [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

| Família submetida à enumeração | Pares finais | Na janela | Restantes após Axler |
| --- | ---: | ---: | ---: |
| \(A<0\) | 10.130 | 33 | 0 |
| \(A\ge0\) não triangular | 8.346 | 32 | 0 |
| \(A\) triangular, \(g^2\ne8A+1\) | 488 | 2 | 0 |
| Total | 18.964 | 67 | 0 |

O maior \(n\) da enumeração é 4.002. Dos 67 cortes na janela, 60 requerem uma soma prima acima da cota superior de Axler e sete abaixo da inferior. O verificador principal limita \(\log B\) por racionais com denominador \(2^{80}\) usando a série de \(2\operatorname{arctanh}\), com 32 termos e uma cota geométrica para a cauda. Depois compara a massa requerida com os polinômios avaliados por frações nos extremos do intervalo. O segundo código enumera os pares finais por divisões dos produtos das raízes de Viète e usa `Decimal.ln` corretamente arredondado, cercado pelos dois valores decimais adjacentes. Os dois códigos reproduzem os mesmos 67 cortes e as mesmas exclusões. [Verificador racional](check_remainders.py) · [Verificador independente](check_independent.py) · [Registro integral dos cortes](remainders.json) · [Documentação de `Decimal.ln`](https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln)

```text
python -B check_remainders.py --check remainders.json
python -B check_independent.py
```

Todo ramo enumerado foi encerrado. Os ramos \(K'=1\), ou seja, os 45 restos triangulares \(T(a)\) para \(0\le a\le44\) com \(g=2a+1\), podem ter parâmetro \(n\) arbitrariamente grande na equação de Viète. A enumeração deixa em aberto esses ramos e os encontros sem representante no intervalo estudado.

## A mesma exclusão até 2.500

Os dois verificadores confirmam a mesma implicação \(8A+1=g^2\) para todos os inteiros \(|A|\le2\,500\) e \(B>B_*\). As etapas analíticas permanecem válidas, pois \(|A|/U<1/1.000\) ainda vale pelo limite \(U>B_*^2/64\). Na enumeração, \(x\le163\) para \(K'>0\) e \(x\le12\) para \(K'<0\). Os únicos cortes inferiores menores com um representante nesse intervalo continuam sendo 9, 34 e 160, com as mesmas congruências da primeira tabela. Em particular, nesse intervalo ampliado 28 continua sendo o único encontro triplo com representante não triangular.

| Família submetida à enumeração | Pares finais | Na janela | Restantes após Axler |
| --- | ---: | ---: | ---: |
| \(A<0\) | 36.180 | 124 | 0 |
| \(A\ge0\) não triangular | 30.606 | 101 | 0 |
| \(A\) triangular, \(g^2\ne8A+1\) | 1.342 | 5 | 0 |
| Total | 68.128 | 230 | 0 |

O maior \(n\) encontrado nos ramos enumerados é 10.002. Dos 230 cortes na janela, 208 exigem uma soma prima acima da cota superior e 22 abaixo da inferior. A ampliação deixa 71 ramos \(K'=1\) sem exclusão analítica, correspondentes a \(A=T(a)\) com \(0\le a\le70\) e \(g=2a+1\). [Registro completo até 2.500](remainders-2500.json)

```text
python -B check_remainders.py --max-residue 2500 --check remainders-2500.json
python -B check_independent.py remainders-2500.json
```

## Exclusão até 5.000 com uma soma prima exata

O mesmo limite de \(|A|/U\) continua válido, com \(x\le327\) para \(K'>0\) e \(x\le18\) para \(K'<0\). Os dois verificadores concordam nos 170.976 pares finais, no maior \(n=20.002\) e em cada um dos 599 cortes na janela. As cotas de Axler eliminam 515 cortes acima da cota superior e 83 abaixo da inferior. O único caso restante tem \(A=3.651\), \(g=1\), \(n=122\) e vem de cinco passos invertidos a partir do par \((29,3.546)\). [Resultado e valores exatos do último caso](remainders-5000-summary.json)

O corte é \(B=48\,295\,600\,125\,772\) e o índice requerido é \(t=47\,510\,253\,475\,758\). A fatoração exigiria \(P(B)=37\,620\,403\,088\,847\,043\,835\,785\,717\). Deléglise–Rivat e Lagarias–Miller–Odlyzko calculam a mesma soma genuína, \(37\,620\,376\,055\,926\,576\,939\,119\,657\). A diferença exata é \(27\,032\,920\,466\,896\,666\,060\), portanto \(C(B)\) não é o valor triangular requerido. Esse teste encerra o último dos 599 cortes, sem precisar chegar ao corte primo superior.

Em qualquer altura acima de \(B_*\), os únicos ramos admitidos pelo resultado até 5.000 correspondem aos 100 valores triangulares \(A=T(a)\), com \(0\le a\le99\) e \(g=2a+1\). Sua existência e a unicidade fora da classe de restos não triangulares continuam em aberto.

```text
python -B -X int_max_str_digits=0 check_remainders.py --max-residue 5000 --output windows-5000.json
python -B -X int_max_str_digits=0 check_independent.py windows-5000.json
primesum 48295600125772 -d -t2
primesum 48295600125772 -l -t2
```
