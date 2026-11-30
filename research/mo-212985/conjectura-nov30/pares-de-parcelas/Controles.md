# Primos dos dois prefixos que dão testemunhas de norma

Para um encontro genuíno \(S=P(p)=T(B)-P(B)\), defina \(X=8S+1\), \(Y_0=2B+1\) e
\[
N(d,R)=Y_0^2+dXR^2.
\]
Se \(X=x^2\), o próprio número \(Y_0+xR\sqrt{-d}\) tem norma \(N(d,R)\). Um primo ímpar \(\ell\) com \((-d/\ell)=-1\) e \(v_\ell(N(d,R))=1\) exclui essa identidade. Nos 11 encontros genuínos arquivados com \(B>9\), o mesmo primo inferior **\(d=5\)** dá uma testemunha, com \(R\) primo em \((B,2B]\). Em todos esses cortes \(p>2B\), portanto \(R\) é um somando de \(P(p)\) acima do corte inferior, e 5 é um somando de \(P(B)\). [Catálogo de prefixos](../../cross248_controls.json)

## Um só primo inferior em todos os 11 cortes

A última coluna dá \(N(5,R)/\ell\) módulo \(\ell\). Cada entrada é não nula. O verificador confere a primalidade de \(R,\ell\) e a condição de não resíduo pelo critério de Euler.

| \(B\) | \(p\) | \(R\) | \(\ell\) | \(N(5,R)/\ell\bmod\ell\) |
|---:|---:|---:|---:|---:|
| 414 | 967 | 431 | 11 | 5 |
| 423 | 983 | 457 | 31 | 7 |
| 142511 | 482593 | 142529 | 11 | 4 |
| 164637 | 561199 | 164683 | 13 | 10 |
| 4031808 | 15592813 | 4031879 | 11 | 1 |
| 4878612 | 18991039 | 4878617 | 11 | 6 |
| 14793444 | 59735051 | 14793511 | 11 | 6 |
| 83961758 | 357198967 | 83961853 | 11 | 3 |
| 77569266495 | 388702976989 | 77569266517 | 19 | 5 |
| 310800308114 | 1600816664717 | 310800308201 | 13 | 5 |
| 499848655087 | 2597969646739 | 499848655217 | 37 | 15 |

## Contagem completa em 414 e 423

Em cada corte há 11 primos \(d\le31\) e 64 primos \(R\) em todo o intervalo \((B,2B]\), dando 704 pares. Um par é contado uma vez se pelo menos um primo ímpar \(\ell\) satisfaz as duas condições. Uma tripla \((d,R,\ell)\) é contada para cada testemunha individual. O programa fatora integralmente cada \(N(d,R)\) por divisão pelos primos do crivo até sua raiz. Assim a contagem inclui todos os \(\ell\) possíveis.

| \(d\) | Pares em 414 | Triplas em 414 | Pares em 423 | Triplas em 423 |
|---:|---:|---:|---:|---:|
| 2 | 45 | 98 | 42 | 91 |
| 3 | 42 | 90 | 42 | 82 |
| 5 | 41 | 94 | 31 | 62 |
| 7 | 31 | 62 | 64 | 102 |
| 11 | 45 | 103 | 22 | 46 |
| 13 | 30 | 60 | 48 | 98 |
| 17 | 31 | 62 | 45 | 100 |
| 19 | 40 | 90 | 29 | 58 |
| 23 | 48 | 105 | 43 | 86 |
| 29 | 46 | 99 | 29 | 60 |
| 31 | 47 | 102 | 26 | 52 |
| **Total** | **446** | **965** | **421** | **837** |

Cada um dos 64 primos \(R\) de cada intervalo tem algum \(d\le31\) que o certifica. Os totais de pares também seriam os mesmos permitindo qualquer valoração ímpar. Em todo par com um expoente ímpar num primo ímpar inerte há pelo menos um desses primos com expoente 1.

Em \(B=423\), \(d=7\) funciona para os 64 valores de \(R\). Temos \(Y_0=847\), \(N(7,R)/7\equiv XR^2\pmod7\) e \(X=593113\equiv3\pmod7\), logo o símbolo de Legendre \(\left(\frac{N(7,R)/7}{7}\right)\) é \(-1\). Como \((2/7)=1\) e \((q/7)=(-7/q)\) para primos ímpares \(q\ne7\), a fatoração de \(N(7,R)/7\) precisa ter algum primo ímpar inerte com expoente ímpar. A fatoração completa comprova que há uma testemunha com expoente 1 em todos os 64 casos.

## Amostras dos três maiores cortes

Com \(d=5\), o crivo segmentado tomou os primeiros 64 primos acima de cada \(B\) e testou apenas os primos \(\ell\le199\). A contagem é exata para esse recorte, sem fatorar os \(N(5,R)\) inteiros.

| \(B\) | Último \(R\) incluído | \(R\) certificados entre 64 |
|---:|---:|---:|
| 77569266495 | 77569268123 | 23 |
| 310800308114 | 310800309791 | 24 |
| 499848655087 | 499848656911 | 13 |

## Os dois cortes pequenos

Em 28, \(B=9\) e \(p=11\), e o único primo disponível acima de \(B\) no prefixo superior é \(R=11\). Os primos inferiores possíveis são \(2,3,5,7\). Os quatro valores de \(N(d,11)\) são \(54811,82036,136486,190936\), respectivamente, todos da forma \(19^2+d\cdot165^2\). No encontro \(B=4,p=3\), o prefixo superior termina antes do corte inferior e a faixa admissível de \(R\) é vazia.

O verificador usa aritmética inteira e recompõe os prefixos menores por Eratóstenes. Com o argumento opcional, ele recalcula \(P(B)\) e \(P(p)\) em todos os 13 encontros por Deléglise–Rivat e Lagarias–Miller–Odlyzko. [Verificador](conferir_pares.py)

~~~sh
python -B conferir_pares.py --primesum PATH_TO_PRIMESUM
~~~
