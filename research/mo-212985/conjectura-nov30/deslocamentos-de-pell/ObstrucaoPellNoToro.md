# Valorações no toro dos deslocamentos de Pell

Num encontro genuíno \(S=P(p)=T(B)-P(B)\), escreva \(U=P(B)>0\), \(X=8S+1\), \(V=X+8U=(2B+1)^2\) e \(F=(X+V)/2\). Escolha \(j,k\) inteiros com \(j(j-1)=2k^2\) e ponha \(L_j=X+j(V-X)\). Uma tripla, com \(X=x^2,V=y^2\), implica
\[
L_j=(x+j(y-x))^2-2(k(y-x))^2 .
\]
Assim, um primo ímpar \(\ell\equiv3,5\pmod8\) com \(v_\ell(L_j)\) ímpar exclui a tripla. Essa condição usa um deslocamento inteiro da equação de Pell e vale para normas assinadas. [Catálogo dos encontros genuínos](../../cross248_controls.json)

## Critério local incondicional

Ponha \(\epsilon=3+2\sqrt2\), \(r_n=(\epsilon^n+\epsilon^{-n})/2\), \(j_n=(1+r_n)/2\). Os \(j_n\) para \(n\ge1\) são inteiros maiores que 1 e satisfazem a equação de Pell indicada. A soma deslocada é \(L_{j_n}=F+4Ur_n\).

Para \(\ell\) inerte em \(\mathbb Q(\sqrt2)\), seja \(T(\mathbb Z_\ell)\) o grupo das unidades de norma 1 de \(\mathbb Q_\ell(\sqrt2)\), e seja \(d\) a ordem de \(\epsilon\) no grupo residual, de ordem \(\ell+1\). Escreva \(h_\ell=v_\ell(\epsilon^d-1)\). No grupo módulo \(\ell^a\), a ordem de \(\epsilon\) é \(d\ell^{\max(0,a-h_\ell)}\). De fato, o binômio em característica residual ímpar dá \(v_\ell((\epsilon^d)^m-1)=h_\ell+v_\ell(m)\). O fecho das potências contém todo o subgrupo principal de elementos 1 módulo \(\ell^{h_\ell}\). Como \(\epsilon=(1+\sqrt2)^2\) e \(1+\sqrt2\) tem norma \(-1\), temos \(\epsilon^{(\ell+1)/2}\equiv-1\pmod\ell\). Em particular \(-1\) pertence ao fecho também em todos os níveis, pois \(-1\) é a única unidade de ordem 2.

Na carta de Cayley
\[
t=\frac{1+\sqrt2 z}{1-\sqrt2 z},\qquad r=\frac{t+t^{-1}}2,
\]
obtemos
\[
F+4Ur=\frac{V-2Xz^2}{1-2z^2}.
\]
A carta usa \(z\in\mathbb Q_\ell\), com \(t=-1\) no infinito. Se \(v_\ell(X)\) é ímpar, o valor em \(t=-1\) já é \(X\), e uma vizinhança aberta fornece índices positivos. Se \(X\) tem valoração par e é não quadrado em \(\mathbb Q_\ell\), então \(2X\) é quadrado e existem duas raízes simples \(z=\pm\sqrt{V/(2X)}\). Se uma raiz pertence ao fecho das potências de \(\epsilon\), as duas pertencem, pois trocar o sinal inverte \(t\). Nas suas vizinhanças é possível obter valoração ímpar.

Consequentemente, se \(d=\ell+1\) e \(h_\ell=1\), **existe um índice positivo com valoração ímpar se e somente se \(X\) é não quadrado em \(\mathbb Q_\ell\)**. A volta decorre da identidade inicial de norma, agora com raízes no corpo local. A condição sobre \(\epsilon\) verifica-se em \(\ell=3,5,11,19,37\). Para \(X\) não quadrado com valoração par, a condição \(c=|v_\ell(V)-v_\ell(X)|/2\ge h_\ell\) basta mesmo quando \(d<\ell+1\). As raízes de Cayley ficam então módulo \(\ell^{h_\ell}\) perto de \(+1\) ou \(-1\) no toro e pertencem ao fecho. Isso inclui divisores de \(2B+1\) no corte real, sem exigir que \(X,V\) sejam ambos unidades.

## Densidade exata dos índices de Pell

Suponha \(h_\ell=1\), \(v_\ell(X)\) par, \(X\) não quadrado em \(\mathbb Q_\ell\) e ambas as raízes no fecho. Use \(z\) ou \(1/z\) conforme a ordem das valorações de \(X,V\). Nessa carta as raízes têm ordem \(c\) e diferem entre si por um elemento de ordem \(c\). Perto de uma raiz, à distância de ordem \(c+e\), \(e\ge1\), a valoração de \(L\) é \(\max(v_\ell(X),v_\ell(V))+e\). De fato, um fator linear do numerador tem ordem \(c+e\), o outro tem ordem \(c\), e o denominador é unidade nessa carta. Fora das duas classes de raiz módulo \(\ell^{c+1}\), o numerador após retirar o quadrado comum tem ordem par, pela mesma expressão quadrática.

No período \(d\ell^{c+e}\), cada raiz fornece \(\ell-1\) classes de índices à distância exata indicada. Assim, os índices com valoração ímpar têm densidade natural
\[
\sum_{i\ge0}\frac{2(\ell-1)}{d\ell^{c+1+2i}}=\frac{2\ell^{1-c}}{d(\ell+1)}.
\]
A frequência da cauda fica limitada pelas duas classes resíduais das raízes em níveis crescentes, cujas densidades tendem a zero. Em particular, há uma testemunha com valoração \(\max(v_\ell(X),v_\ell(V))+1\) já para \(n\le d\ell^{c+1}\). As cotas são sobre índices dos deslocamentos inteiros de um corte fixo.

## Certificados em prefixos genuínos

Os 12 encontros arquivados distintos de 28 admitem o seguinte primo testemunha com \(v_\ell(L_{j_n})=1\) e \(\ell\nmid 2UXV\).

| \(B\) | \(\ell\) | \(n\) | \(j_n\) |
|---:|---:|---:|---:|
| 4 | 13 | 3 | 50 |
| 414 | 11 | 5 | 1682 |
| 423 | 5 | 1 | 2 |
| 142511 | 5 | 1 | 2 |
| 164637 | 3 | 1 | 2 |
| 4031808 | 5 | 1 | 2 |
| 4878612 | 3 | 3 | 50 |
| 14793444 | 11 | 4 | 289 |
| 83961758 | 5 | 2 | 9 |
| 77569266495 | 19 | 2 | 9 |
| 310800308114 | 13 | 6 | 9801 |
| 499848655087 | 37 | 7 | 57122 |

Em \(B=4\), os dois valores iniciais já são normas, pois \(X=41=7^2-2\cdot2^2\) e \(V=81=9^2\). Entretanto \(L_{50}=2041=13\cdot157\). Módulo 13, as raízes aparecem nas classes \(n\equiv\pm3\pmod{14}\). Como \(h_{13}>1\), essas classes preservam o valor de \(L\) módulo \(13^2\) e têm densidade \(1/7\). O caminho ramificado com \(\ell=3\) também funciona nesse controle, com \(v_3(V)=4\), \(n=24\) e \(v_3(L)=5\). A densidade de valorações ímpares em 3 é \(1/24\). A valoração 5 ocorre precisamente nas quatro classes \(24,48,60,84\pmod{108}\). O verificador usa a recorrência inteira para as potências de \(\epsilon\) e o argumento opcional refaz \(P(B)\) e \(P(p)\) por dois algoritmos. [Verificador](check_pell.py)

~~~sh
python -B check_pell.py --primesum PATH_TO_PRIMESUM
~~~

## O que ainda exige um argumento uniforme

Fora dos primos de \(2UXV\), uma testemunha pode surgir apenas quando \((2/\ell)=(X/\ell)=-1\). Nesse caso as duas raízes no grupo residual de norma 1 são \(\tau,\tau^{-1}\), com
\[
\tau=-\frac{\sqrt V-\sqrt X}{\sqrt V+\sqrt X}\in\mathbb Q(\sqrt X).
\]
A condição para atingir a raiz é \(\operatorname{ord}_\ell(\tau)\mid\operatorname{ord}_\ell(\epsilon)\), computada no corpo residual quadrático de \(\mathbb Q(\sqrt2,\sqrt X)\). Essa redução envolve as partes ímpares das ordens. Quando \(X\) é não quadrado, \(\tau\) e \(\epsilon\) pertencem a subcampos quadráticos distintos e são multiplicativamente independentes. Os resultados de densidade para divisibilidade de ordens em recorrências deslocadas análogas usam hipóteses adicionais. Aqui a demonstração incondicional vale para os primos e classes locais acima, sem garantir que todo corte falso satisfaça ao menos uma delas. [Moree e Stevenhagen, §§3–4](https://jtnb.centre-mersenne.org/item/JTNB_2001__13_1_241_0/)
