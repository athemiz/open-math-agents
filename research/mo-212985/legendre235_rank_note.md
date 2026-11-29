# Divisores nos primeiros postos do corte inferior

Seja \(C(B)=T(t)=Y\), com \(B\ge4\) composto, \(U=P(B)\), \(h=B-t\) e
\(J=B+t+1\). Denote por \(q_k\) o \(k\)-ésimo maior primo abaixo de \(B\),
quando ele existe. Então **\(q_2\mid Y\) ocorre exatamente em \(B=34\)**,
com \(Y=435\) e \(q_2=29\). Além disso, **\(q_2\nmid U\)** sempre. Como
\(P(53)=381<435<P(59)=440\), o penúltimo primo inferior nunca divide a
soma comum em uma coincidência tripla, em qualquer altura.

Os postos só entram na afirmação quando existem. O valor \(B=1\) tem
\(C(1)=1=T(1)\), sem primos inferiores, e nenhuma soma prima positiva
iguala 1. O primeiro corte não primo seguinte é \(B=4\).

## Um raio efetivo e o complemento finito

Temos \(2t\ge B\) pela contribuição dos pares compostos e de 1, e
\(2U=hJ\). Portanto \(J/2\ge3B/4\). Se \(q>J/2\) é primo até \(B\) e
\(h>1\), então \(q>t+1\) e \(q>h\), além de \(q<J<2q\).
As fatorações mostram \(q\nmid YU\), e \(q\nmid T(B)\) também segue da
faixa publicada. [Faixa anterior](LastPrimeOfATriangularNonprimeSum.md)

Para \(B\ge8\,100\,000\), ponha \(w=\log B>14\). Dusart dá
\(|\vartheta(x)-x|<151.3x/(\log x)^4\) para \(x\ge2\). Como \(\log(B/2)>14\), a soma
dos logaritmos dos primos entre \(B/2\) e \(B\) excede \(0.485B\).
Consequentemente \(P(B)>B^2/(5w)\) e \(h\ge U/B>B/(5w)\).
Para \(J/2\le x\le B\), temos \(x\ge6\,075\,000\) e
\(\log x>w-1>(13/14)w\). A cota de Axler para o próximo primo então dá
um primo em \((x,x+.11B/w^3]\), pois \(.087(14/13)^3<.11\). O limiar
original dessa cota é \(x\ge6\,034\,256\).
Começando em \(x=J/2\), pode-se repetir até \(\lfloor w^2/2\rfloor\) vezes,
já que o deslocamento total é no máximo \(.055B/w\), enquanto
\(B-J/2=(h-1)/2>B/(10w)-1/2>.055B/w\). Assim os primeiros
\(\lfloor w^2/2\rfloor\) postos são todos seguros para \(Y,U,T(B)\).
[Dusart, Teorema 4.2](https://doi.org/10.1007/s11139-016-9839-4) ·
[Axler, Teorema 4](https://math.colgate.edu/~integers/s52/s52.pdf)

Para \(B\ge36\cdot10^{12}\), obtém-se o raio mais forte
\[
\pi(B)-\pi(J/2)>\frac{B}{5(\log B)^2}.
\]
De fato, as cotas para a soma prima dão \(h>B/(2w)\). O erro ao substituir
\(\vartheta(B)-\vartheta(J/2)\) por \(B-J/2\) é menor que
\(.15(1+(31/30)^3)B/w^3<.32B/w^3\). Usamos
\(|\vartheta(x)-x|<.15x/(\log x)^3\) para \(x\ge19\,035\,709\,163\),
aplicável a ambas as pontas. Assim a diferença dos logaritmos excede
\(B/(4w)-1/2-.32B/w^3>B/(5w)\). [Axler, Teorema 1](https://math.colgate.edu/~integers/s52/s52.pdf) ·
[Cotas da soma prima e de \(h\)](AnteriorCofactors.md)

O crivo independente até \(B<8\,100\,000\) encontrou 11 cortes triangulares.
Entre os postos 2 a 16, os únicos divisores observados foram os da tabela.
O programa também recompôs por quocientes decrescentes as somas primas
imediatamente em torno dos três valores correspondentes.

| \(B\) | \(Y\) | Postos que dividem \(Y\) | Postos que dividem \(U\) | Soma precedente e corrente |
| ---: | ---: | --- | --- | --- |
| 9 | 28 | 4 | nenhum | 17, 28 |
| 34 | 435 | 2, 9, 10 | 9, 11 | 381, 440 |
| 989 | 415416 | 11 | nenhum | 413395, 415862 |

Consequentemente, em qualquer eventual segunda coincidência tripla, os
postos 2 a 16 são coprimos ao produto \(YU\). A análise da última parcela
prima é separada no resultado anterior. [Verificador](legendre235_rank.py) ·
[Registro](legendre235_rank.json)

## A fronteira além dos postos iniciais

Para todo primo \(r\in((B+1)/2,B]\), vale a classificação exata
\[
\begin{array}{rl}
r\mid Y &\Longleftrightarrow\ r\in\{t,t+1\},\\
r\mid U &\Longleftrightarrow\ J\in\{2r,3r\},\\
r&\nmid T(B).
\end{array}
\]
De fato, os fatores \(t,t+1,B,B+1\) são menores que \(2r\), e \(h<r\),
\(r<J<4r\). Como \(B\) é composto, \(r<B\), o que prova a terceira linha.
Há no máximo uma exceção para cada soma. Para \(Y\), apenas um dos
vizinhos pode ser primo ímpar. Para \(U\), as opções simultâneas exigiriam
\(J/2=3j\) e \(J/3=2j\) ambos primos, logo \(J=6\), fora da faixa
\(r>(B+1)/2\). Cada fator tem valoração um e eles são distintos quando
ambos existem, pois \(Y+U=T(B)\). Na opção \(J=3r\), a única possível
repetição seria \(r=3\), o que exigiria \(B\le4\) pela faixa e
\(9=J\le2B\), impossível. A possibilidade \(J=3r\) é genuína.
Em \(B=41653\), \(t=39547\), temos \(J=81201=3\cdot27067\) e
\(P(B)=85504653=3159\cdot27067\), com \(27067\) primo. Aqui a soma
superior verdadeira excede \(Y\) em 54813. A prova da faixa acima de
\(J/2\) mostra por que esse divisor real não está perto dos últimos postos.

## A soma de intervalo e o primo terminal

Em um acerto triplo, \(S=Y-U=P(p)-P(B)\). Já nas duas sequências inferiores,
seja \(S=C(B)-P(B)\). Para qualquer primo \(r\in(t+1,B]\), escreva
\(a=r-1-t\), \(\ell=B-r\), com \(a+\ell=h-1\). As duas reflexões
triangulares dão \(Y\equiv T(a)\), \(T(B)\equiv T(\ell)\pmod r\). Logo
\[
2S\equiv F(a)=a^2+(2h+1)a-h(h-1)\pmod r.
\]
Quando \(|F(a)|<r\), um divisor \(r\mid S\) exige \(F(a)=0\). Um caso
efetivo é \(|a-a_0|\le(t+1)/(4h)\), onde
\[
a_0=\frac{\sqrt{8h^2+1}-(2h+1)}2.
\]
Com efeito, \(a,a_0\in[0,h-1]\) e \(F'\le4h-1\) no segmento. Portanto
nesta faixa em torno de \(r=t+1+a_0\) o único possível divisor primo
exige que \(8h^2+1=x^2\) e \(a=a_0\) seja inteiro. A largura é da ordem
de \(\log B\) em cortes grandes.

Se \(t\) é ímpar, esse divisor não existe nem no caso quadrado. Com efeito,
para toda solução positiva de \(x^2-8h^2=1\), temos
\(x-2h-1\equiv0\bmod4\). A descida
\((x,h)\mapsto(3x-8h,3h-x)\) mantém a equação e esse resíduo. Para
\(h\ge1\), o novo \(h\) fica entre 0 e \(h-1\) e o novo \(x\) é positivo,
pois \((8/3)h<x\le3h\) e \(x>2h\). A base é \((1,0)\). Assim \(a_0\)
é par, e \(r=t+1+a_0\) seria par. A descida, a identidade modular e a exclusão para índices ímpares também foram formalizadas. [Prova em Lean](ParidadeDaFaixaPell.lean) Nos 20 cortes inferiores registrados com \(B\ge4\),
nenhum \(h\) passou no teste quadrado e os 21 primos com \(|F(a)|<r\)
são todos coprimos à diferença inferior genuína. A enumeração é completa
nessa faixa, pois \(F(a)=(a-a_0)(a+a_0+2h+1)\) dá
\(|a-a_0|<B/(2h+1)\).

Se \(p\mid S\) em uma segunda coincidência tripla, \(2S<B^2\) e \(p>5B\)
dão \(S=pc\), com \(0<c<B/10\). Logo todo divisor primo de \(S\) maior
que \(B/10\) é necessariamente \(p\). Há um teste curto de compatibilidade
para \(c\) nos fatores excepcionais da metade superior. Se \(r\mid U\)
e \(J=2r\) ou \(3r\), então
\[
8pc\equiv h^2-1\pmod r.
\]
Se \(r=t\) divide \(Y\), o lado direito é \(-4h(h+1)\), e se \(r=t+1\),
é \(-4h(h-1)\). Essas fórmulas vêm, respectivamente, de
\(8Y+1=(J-h)^2\) e \(2U=hJ\). Como \(c<r\), cada resto é uma condição
exata para o mesmo pequeno cofator quando houver esses divisores. As
condições não forçam a presença de divisor em nenhum dos dois prefixos.
Só o ponto de 28 tem \(p\mid C(B)-P(B)\) entre os 20 cortes registrados,
com \(p\) escolhido como o primeiro primo a alcançar \(C(B)\). Os outros
19 não são coincidências triplas. [Cotas para \(S\) e \(p\)](RigidezDaRepresentacaoDaMedia.md) ·
[Controle dos prefixos](legendre235_rank.json)

Para reproduzir os controles a partir do diretório de pesquisa, execute
`python3 legendre235_rank.py` e `python3 legendre235_check.py`. Ambos
leem o registro público [cobertura_36t.json](cobertura_36t.json).
