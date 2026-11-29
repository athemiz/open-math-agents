# Índices triangulares mínimos nos primos próximos do corte

Seja \(Y=P(p)\), \(A=\min\{a:T(a)\ge Y\}\), \(B=\min\{b:C(b)\ge Y\}\),
\(U=P(B)\) e \(Z=Y+U\). Os excessos reais dos dois cortes são
\[
e_T=T(A)-Y\in[0,A),\qquad e_C=T(B)-Z\in[0,B).
\]
Para um primo ímpar \(r\), denote por \(\rho_r(V)\) o menor índice inteiro
não negativo com \(T(\rho_r(V))\equiv V\pmod r\), quando existe. As duas
raízes dos índices são opostas por \(i\mapsto r-1-i\). Em particular
\(\rho_r(V)\in[0,(r-1)/2]\).

## A soma prima superior

Considere primos ímpares \(q<s\), com \(A<q\), \(\alpha=q-A\), \(g=s-q\).
Quando os dois mínimos superiores existem, defina
\[
j_r=r-1-\rho_r(Y)-A\qquad(r=q,s).
\]
Se \(M\ge1\) é inteiro e
\[
2M(\alpha+g)+M(M+1)<q,\qquad
2g(M+1)<2\alpha-2M-1,
\tag{1}
\]
então **\(|j_q|,|j_s|\le M\) implica \(Y=T(A)\) e \(j_q=j_s=0\)**. O lema de rigidez dos dois deslocamentos e a identidade de reflexão foram verificados em Lean. [Demonstração formal](RigidezDosIndicesMinimos.lean)

De fato, com \(\alpha_r=r-A\), a congruência necessária é
\[
e_T\equiv f_r(j_r):=\alpha_r j_r-T(j_r)\pmod r.
\]
A primeira desigualdade de (1) dá \(|f_r(j_r)|<q/2\). Pela segunda,
\(\alpha>M\), logo o sinal de \(f_r(j_r)\) é o de \(j_r\). Pela faixa
\(0\le e_T<A<q\), as possibilidades são \(e_T=f_r(j_r)\) para \(j_r\ge0\),
ou \(e_T=r+f_r(j_r)\) para \(j_r<0\). As duas faixas estão separadas
por \(q/2\). Se algum deslocamento é zero, ambos são zero. Para dois
deslocamentos positivos, igualar os restos obtidos dá
\[
(j_q-j_s)(2\alpha-j_q-j_s-1)=2g j_s.
\]
Para dois negativos, o lado direito é \(2g(j_s+1)\). Em ambos os casos
o módulo do segundo membro é menor que o coeficiente de \(j_q-j_s\)
por (1). Logo \(j_q=j_s\), e daí \(j_s=0\) no primeiro caso ou \(-1\)
no segundo. O caso \(-1\) daria \(e_T=q-\alpha=A\), fora da faixa.

A igualdade \(\rho_s(Y)-\rho_q(Y)=s-q\) sozinha é automática quando
\(Y=T(A)\) e \((s-1)/2\le A<q\). A recíproca de alinhamento exato, quando
\(s<2q\) e \(0\le Y<T(s)\), segue do teorema chinês dos restos. O índice
comum \(n=q-1-\rho_q(Y)=s-1-\rho_s(Y)\) tem \(0\le n<q\), e
\(Y\equiv T(n)\pmod{qs}\) com os dois valores em \([0,qs)\). A faixa (1)
admite índices que ainda não se alinharam e mostra que o excesso verdadeiro
não pode sobreviver nela.

## A faixa uniforme em altura

Para \(B\ge36\cdot10^{12}\), use \(w=\log B>31\) e
\[
M=\lfloor w/2\rfloor,\qquad G_B=B/(64w^2).
\]
Considere todos os primos \(r\) com \(|r-B|\le G_B\). Se \(Y\) é triangular,
todos têm \(j_r=0\). Se \(Y\) não é triangular, há **no máximo um** desses
primos com \(\rho_r(Y)\) definido e \(|j_r|\le M\).

Para verificar as constantes, escreva \(h=B-A\) e \(J=B+A+1\). Temos
\(hJ=2U+2(e_C-e_T)\). Das cotas de Axler para \(P(B)\) obtém-se
\(w-.52<T(B)/U<w\). Isso dá \(h>0\), pois \(2U>2B\), e
\[
h>(B+1)/(2w)-1>B/(3w).
\]
Usar primeiro \(J>B\) dá \(h<(B+1)/(w-.52)+2<B/30\). Portanto
\(J>59B/30\) e, usando \(w/(w-.52)<1.02\) e \(B/w>100\),
\[
h<\frac{30}{59}\left(\frac{B+1}{w-.52}+2\right)<0.55B/w.
\]
[Axler, Teoremas 1.1 e 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf) ·
[Recíprocos explícitos das somas primas](PrimitiveCofactor.md)

Para quaisquer dois primos \(q<s\) da faixa segue
\(q>.99B\), \(\alpha>B/(4w)\), \(\alpha+g<.56B/w\) e
\(g\le B/(32w^2)\). A primeira desigualdade de (1) segue de
\(M(M+1)<.01B\), usando \(e^w>w^4/24\). Para a segunda, tanto
\(g(M+1)\) como \(M+1/2\) são menores que \(B/(32w)\), pela mesma cota.
A faixa dos primos está contida em \((A,2A+1)\), condição que dá \(j_r=0\)
quando \(e_T=0\).

Em particular, o último primo \(q<B\) e o primeiro \(s>B\) estão nessa
faixa. De Bertrand, \(q>B/2\), e a estimativa explícita da próxima lacuna
dá \(s-q\le.087q/(\log q)^3<.1B/w^3<G_B\). Há assim pelo menos dois
primos genuínos para aplicar o critério. [Axler, Teorema 4](https://math.colgate.edu/~integers/s52/s52.pdf)

Uma consequência direta, independente da existência de mínimos pequenos,
é que um primo \(r\) dessa faixa nunca pode dividir \(8Y+1\) num acerto.
De fato \(r<2A+1<2r\) para os índices da faixa alta. Analogamente,
\(r<2B+1<3r\) e a paridade ímpar exclui o múltiplo \(2r\) do segundo
discriminante quadrado. Portanto um resíduo zero é uma obstrução mesmo
que o primo seja coprimo a \(YU\) e zero tenha passado no teste de quadratura.

## Os dois restos do corte inferior

Agora tome primos consecutivos \(q<B<s\) e suponha \(B\le3q/2\). Defina
\(\ell=B-q\ge1\), \(u=s-1-B\ge0\), \(g=s-q\), logo \(\ell+u=g-1\).
Escreva \(j_-=\rho_q(Z)-\ell\), \(j_+=\rho_s(Z)-u\), quando existem os
dois mínimos. Considere as correções
\[
X=T(\ell)-T(\ell+j_-),\qquad W=T(u)-T(u+j_+).
\]
Se \(|X|,|W|<q/2\), a condição \(|j_-+j_+|\le2\) força **\(e_C=0\)**.
Além disso, para \(e_C>0\), o valor \(k=|j_-+j_+|\) nunca é
\(2\bmod4\), e \(k=3\) implica \(3\mid g\). Na faixa alta anterior,
\(|j_-|,|j_+|\le M\) garante \(|X|,|W|<q/2\), pois os dois centros
inferiores são menores que \(g\) e vale (1).

Para provar, \(e_C\equiv X\bmod q\), \(e_C\equiv W\bmod s\). Se \(W\ge0\),
então \(e_C=W=X\), pois \(W<q/2\) e nenhum outro representante de \(X\)
cabe nessa faixa. Se \(e_C>0\), os deslocamentos são \((-a,-b)\),
com \(a,b\ge1\). Da igualdade das correções e \(\ell+u=g-1\) segue
\[
2bg=(a+b)(2\ell-a+b+1).\tag{2}
\]
Se \(W<0\), então \(e_C=s+W>q/2\). O próprio excesso é menor que
\(B\le3q/2\), portanto é \(q+X\). A condição \(X\ge0\) implica
\(X<\ell\), e a menor correção estritamente positiva seria \(\ell\).
Logo nessa exceção \(X=0\), \(j_-=0\) e \(e_C=q\). Em qualquer caso os
deslocamentos no ramo \(W<0\) são \((a,b)\), com \(a\ge0\), \(b\ge1\),
e \(X-W=g\) dá
\[
2(b-1)g=(a+b)(2\ell-b+a+1).\tag{3}
\]
A igualdade (3) exclui \(b=1\), pois \(\ell\ge1\). Em ambos os ramos,
ponha \(k=a+b\ge2\). Se \(k\) é par, o fator que multiplica \(k\) no
segundo membro é ímpar, e o primeiro membro é múltiplo de quatro porque
\(g\) é par. Isso exige \(4\mid k\). Para \(k=3\), os coeficientes
\(b\) em (2) e \(b-1\) em (3) são 1 ou 2, logo \(3\mid g\).

## Acoplamento com um único primo

Seja \(s>B\) primo ímpar, \(\kappa=s-1-B\), \(\beta=s-A=h+\kappa+1\) e
\(\Delta=C(B)-T(A)=e_C-e_T\). No mesmo módulo \(s\), escreva
\(j=s-1-\rho_s(Y)-A\), \(k=\rho_s(Z)-\kappa\). Para \(|j|,|k|\le M\), sejam
\[
F_0=M\beta+T(M),\qquad H_0=M\kappa+T(M).
\]
Se \(F_0+H_0+|\Delta|<s\) e
\(H_0+|\Delta|<\beta-(M+1)/2\), então \(e_T=0\) e \(e_C=\Delta\ge0\).
Em particular, \(\Delta<0\) impede a dupla proximidade, e com
\(\Delta=0\) ela certifica simultaneamente os dois acertos.

De fato \(f(j)=\beta j-T(j)\) e \(H(k)=T(\kappa)-T(\kappa+k)\) representam
\(e_T,e_C\bmod s\), respectivamente. A diferença é \(-\Delta\bmod s\).
Pela primeira desigualdade, \(f(j)=H(k)-\Delta\) como inteiros. Se
\(j\ne0\), então \(|f(j)|\ge\beta-(M+1)/2>H_0+|\Delta|\), contradição.
Segue \(j=0\), e \(0\le e_T<A\le B<s\) dá \(e_T=0\).

Para \(B\ge36\cdot10^{12}\), tome \(M=\lfloor w/2\rfloor\) e qualquer
primo \(s\) com \(B<s\le B+G_B\). As duas desigualdades valem sempre que
\(|\Delta|\le h/2\). Com efeito, \(F_0<.29B\), \(H_0<.03B/w\),
\(h<.55B/w\) e \((M+1)/2<B/(64w)\). Para a cota de \(H_0\), use
\(M\kappa\le B/(128w)\) e \(T(M)<B/(48w)\), a última decorrente de
\(e^w>w^5/120\). Como \(h>B/(3w)\), tem-se
\(H_0+(M+1)/2<h/2\), o que dá a segunda desigualdade. A primeira
vem de \(.29B+.03B/w+.275B/w<s\).

## Casos verificados

O crivo independente sobre \(p\le300\,000\) recompôs os prefixos reais,
resolveu os testes modulares e, para os controles, conferiu os mínimos
por enumeração direta de todos os índices até \((r-1)/2\).

| \(p\) | \(A,B\) | \(q,s\) | \((e_T,e_C)\) | Controle |
| ---: | --- | --- | --- | --- |
| 11 | 7, 9 | 7, 11 | 0, 0 | A faixa superior de dois primos exige \(A<q\), que falha aqui. O acoplamento em um único primo \(s=11\) vale com \(M=1\). |
| 263 | 115, 129 | 127, 131 | 69, 64 | Os quatro resíduos são quadrados não nulos e \(\gcd(qs,YU)=1\). Deslocamentos superiores \((-16,-48)\). |
| 271 | 120, 134 | 131, 137 | 119, 53 | \(137\mid8Y+1\), embora \(\gcd(qs,YU)=1\). |
| 313 | 136, 153 | 151, 157 | 110, 148 | Deslocamentos inferiores \((1,2)\), com correções \((-3,-9)\). A distância agregada 3 é possível com os prefixos reais. |
| 487 | 203, 225 | 223, 227 | 160, 218 | Os quatro resíduos são quadrados não nulos e \(\gcd(qs,YU)=1\). Com \(M=3\), só o primeiro deslocamento superior \((-3,-73)\) está na faixa. |
| 1327 | 516, 564 | 563, 569 | 0, 144 | Os dois mínimos superiores dão o índice certo, enquanto o inferior em \(q=563\) não existe. |

Há também controles com soma superior construída nos cortes reais entre
23 e 29, inclusive o ramo \(e_C=q\). Eles são registrados junto com os
dados genuínos. As somas nos principais exemplos reais foram também
recompostas por Deléglise–Rivat e LMO. [Verificador](strip234_checks.py) ·
[Resultados](strip234_checks.json)

As congruências e desigualdades excluem falsos candidatos dentro das
faixas. Um acerto genuíno produziria exatamente os índices centrais.
Ainda falta uma propriedade aritmética da soma real \(P(p)\) que force
um dos testes a falhar quando \(P(p)=C(B)=T(A)\) e as coprimalidades valem.
