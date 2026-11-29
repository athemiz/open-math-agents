# Altura mínima das relações lineares dos prefixos

Para cada um dos 21 prefixos não primos triangulares e dos 10 prefixos primos triangulares dos registros, calculamos o menor $H=\max(|a|,|b|,|c|)$ de uma relação inteira não nula $an+bt+cj=0$. No primeiro grupo $n=B$ e $j=B-\pi(B)$. No segundo, $n=p$ e $j=\pi(p)$. Deléglise–Rivat e Gourdon, no primecount 9.1, deram a mesma contagem em cada um dos 31 extremos. [Prefixos não primos](cobertura_36t.json), [prefixos primos](two_index_windows.json)

| Prefixo | $(n,t,j)$ | Menor $H$ | Relações mínimas, a menos de sinal |
| --- | --- | --- | --- |
| Não primo com soma 28 | $(9,7,5)$ | 2 | $(1,-2,1)$ |
| Primo com soma 28 | $(11,7,5)$ | 3 | $(1,-3,2)$ e $(2,-1,-3)$ |
| Primo em $8539$ | $(8539,2904,1065)$ | 83 | $(18,-83,82)$ |
| Último não primo da lista | $(19124668901030,18804014192964,18477374300002)$ | 3.383.303 | $(1934353,1357194,-3383303)$ |
| Último primo da lista | $(8895645933511,1643184242208,309101198255)$ | 1.756.367 | $(295881,-1756367,821679)$ |

Em $8539$, o melhor dos dois vetores da base reduzida tem altura 93. A enumeração encontra a relação de altura 83. O certificado guarda os 31 mínimos, as relações mínimas a menos de sinal, a base reduzida e a quantidade de vetores não nulos enumerados. [Certificado JSON](alturas_lineares_dos_prefixos.json)

## Certificação do mínimo

Ponha $g=\gcd(n,t)$ e $d=\gcd(g,j)$. Escolha $r,s$ com $rn+st=g$. O núcleo inteiro tem a base

$$
\left(\frac tg,-\frac ng,0\right),
\qquad
\left(-r\frac jd,-s\frac jd,\frac gd\right).
$$

De fato, $g\mid cj$ em qualquer relação, logo $g/d\mid c$. Subtrair um múltiplo do segundo vetor reduz ao caso $c=0$, em que todas as relações são múltiplos do primeiro vetor.

Reduza essa base por Gauss, usando apenas trocas e subtrações de múltiplos inteiros. Para a base reduzida $u,v$, escreva $A=u\cdot u$, $D=u\cdot v$, $C=v\cdot v$, $\Delta=AC-D^2>0$. Verificamos $A\le C$ e $2|D|\le A$, bem como o produto vetorial igual a $\pm(n,t,j)/d$. Seja $H_0$ a menor das duas alturas da base e $R^2=3H_0^2$. Toda relação de altura $\le H_0$ está na esfera euclidiana de raio $R$. Para enumerar essa esfera, use

$$
A\|xu+yv\|_2^2=(Ax+Dy)^2+\Delta y^2.
$$

Basta tomar $|y|\le\lfloor\sqrt{AR^2/\Delta}\rfloor$. Para cada $y$, seja $M=\lfloor\sqrt{AR^2-\Delta y^2}\rfloor$ e percorra os inteiros $\lceil(-M-Dy)/A\rceil\le x\le\lfloor(M-Dy)/A\rfloor$. Os limites usam divisão inteira e raiz quadrada inteira. O menor máximo obtido sobre os vetores não nulos é o mínimo global, pois já havia uma relação de altura $H_0$.

Há também uma checagem curta para a enumeração. Temos $\Delta\ge3A^2/4$ e $H_0^2\le A$, então os coeficientes dos vetores da esfera satisfazem $|y|\le2$ e $|x|\le\sqrt3+|y|/2<3$. A segunda enumeração dos 25 pares em $[-2,2]^2$, filtrando pela norma quadrática, confirmou as 31 listas.

## Reprodução

A verificação das alturas usa apenas a biblioteca padrão do Python e os trios gravados no JSON. As opções facultativas comparam as fontes identificadas pelos hashes SHA-256 e repetem as duas contagens. [Verificador](verificar_alturas_lineares.py)

~~~sh
python verificar_alturas_lineares.py verify
python verificar_alturas_lineares.py verify --nonprime cobertura_36t.json --prime two_index_windows.json --primecount /path/to/primecount
~~~
