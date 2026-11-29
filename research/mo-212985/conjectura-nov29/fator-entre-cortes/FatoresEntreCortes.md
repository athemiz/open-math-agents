# Fatores das duas somas no ramo de Lucas

Em um encontro triplo genuíno \(Y=T(t)=C(b)=P(p)\), ponha \(U=P(b)\), \(S=P(p)-P(b)\), \(h=b-t\), \(J=b+t+1\), \(g=\gcd(h,J)\) e \(A_0=(g^2-1)/8\). A hipótese deste resultado é \(U\mid Y-A_0\). Ela vale para um eventual segundo encontro se houver um representante \(Y=kU+A\) com \(|A|\le 5\,000\) ou \(2|A|\le k\), pelos resultados anteriores de descida que forçam \(A=A_0\). Também vale se \(2|A-A_0|\le g^2 k\), pelo resultado aplicado às coordenadas primitivas. O resultado abaixo aceita \(g\) arbitrário e dispensa esses limites sobre o representante quando \(U\mid Y-A_0\) já é conhecido. [Descida para o resto limitado](../../excesso-zero-nov29/restos-finitos/RestosAteMil.md) · [Descida para o resto relativo e lacuna primitiva](../../excesso-zero-nov29/saltos-vieta/SignedRemainders.md)

**Em todo eventual segundo encontro nesse ramo, cada fator primo de \(U\), \(P(p)-A_0\) e \(S-A_0\) é no máximo \(h=b-t\).** Logo nenhum primo genuíno de \((t,b]\) ou de \((b,p]\) divide essas três quantidades. Para os valores normalizados

\[
 U/g^2,\qquad (P(p)-A_0)/g^2,\qquad (S-A_0)/g^2,
\]

a afirmação vale também para cada potência prima completa \(q^{v_q(\cdot)}\). Em particular, se \(P(b)\mid P(p)\), então \(g=1\) e **uma potência prima completa maior que \(h\) em qualquer uma das três somas genuínas \(P(b),P(p),S\) exclui o encontro**. Isto inclui a presença de qualquer divisor primo de \(S\) nos dois intervalos. A prova vale para encontros isolados.

Reciprocamente, em qualquer eventual segundo encontro, se um primo \(q>h\) divide \(U(P(p)-A_0)(S-A_0)\), a lacuna primitiva anterior impõe \(|A-A_0|\ge g^2(\lfloor k/2\rfloor+1)\) para todo representante \(Y=kU+A\) com \(k\ge0\). O divisor grande exclui \(U\mid Y-A_0\), que é a única situação em que esse representante poderia ter \(A=A_0\).

## Cota diretamente nos fatores

Suponha \(U\mid Y-A_0\) e defina \(k=(Y-A_0)/U\), \(n=4k+2\) e \(w=\log b\). Pela cobertura contínua, \(b>36\,200\,000\,000\,000\) em um eventual segundo encontro. As cotas explícitas para a soma de primos dão \(w>31.2\) e \(w-0.52<T(b)/U<w-0.50\). Como \(2U=hJ\), \(g\) é ímpar, \(g^2\mid U\) e \(0\le A_0/U<1/8\). Assim \(k\ge30\), \(n\ge122\), \(n<4w\), e as mesmas cotas dão

\[
 \frac b{2w}<h<\frac{b+1}{30},\qquad k<w,\qquad h<t<b<p.
\]

De fato \(b<J\le2b\) e \(h=b(b+1)/[(T(b)/U)J]\), enquanto \(Y/U>1\) implica \(p>b\). [Axler, teoremas 1.1 e 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf) · [Cotas recíprocas](../../excesso-zero-nov29/divisores-entre-somas/SharedPrimeFactors.md) · [Cobertura mais recente](../../conjectura-nov29/novo-fronte/README.md)

Escreva \(F_0=0\), \(F_1=1\), \(F_{i+1}=nF_i-F_{i-1}\). A identidade \(8Y+1=(J-h)^2\), dividida por \(g^2\), produz

\[
 (h/g)^2+(J/g)^2-1=n(h/g)(J/g).
\]

Se \(1<x<y\) resolve \(x^2+y^2-1=nxy\), o inteiro \(nx-y=(x^2-1)/y\) está estritamente entre zero e \(x\). A descida por \((x,y)\mapsto(nx-y,x)\) termina em \((1,n)\). Portanto \((h,J)=g(F_m,F_{m+1})\) para algum \(m\ge1\), e \(U/g^2=F_m F_{m+1}/2\).

Ponha \(L_0=2\), \(L_1=n\), \(L_{i+1}=nL_i-L_{i-1}\). Para índice ímpar tem-se a decomposição

\[
 F_{2r+1}=(F_{r+1}-F_r)(F_{r+1}+F_r).
\]

A identidade segue da diferença de quadrados usando \(F_i=(\alpha^i-\alpha^{-i})/(\alpha-\alpha^{-1})\), onde \(\alpha+\alpha^{-1}=n\), \(\alpha>1\). Os dois fatores são ímpares e coprimos porque os \(F_i\) consecutivos são de paridades opostas e coprimos. A razão do maior para o menor é no máximo \(n/(n-2)\), pois \(F_{r+1}>(n-1)F_r\). Assim toda potência prima completa em \(F_{2r+1}\) é no máximo \(\sqrt{nF_{2r+1}/(n-2)}\).

Para índice par, as identidades são

\[
 F_{2r}=F_r L_r,\qquad L_r^2-(n^2-4)F_r^2=4,\qquad L_r\equiv 2\pmod4.
\]

A última segue da recorrência e de \(n\equiv2\pmod4\). Portanto \(F_r\) e \(L_r/2\) são coprimos, inclusive em 2, e \(n-1<L_r/F_r\le n\). Cada potência prima completa em \(F_{2r}/2\) fica em um desses dois fatores e é no máximo \(\tfrac12\sqrt{nF_{2r}}\), que limita tanto \(L_r/2\) quanto \(F_r\). Como \(F_m,F_{m+1}\) são coprimos e \(n/(n-2)<n/4\), segue que toda potência prima completa em \(U/g^2\) é no máximo

\[
 \frac12\sqrt{\frac{nJ}{g}}<\sqrt{\frac{2bw}{g}}. \tag{1}
\]

Se \(J/g=F_{m+1}\) tem índice ímpar, a cota melhora para \(\sqrt{nJ/((n-2)g)}\le\sqrt{61b/(30g)}\). O termo anterior é par e contribui no máximo \(\tfrac12\sqrt{nJ/((n-1)g)}\), pela razão entre termos consecutivos.

## Aplicação às duas somas genuínas

Os dois valores ajustados são \((P(p)-A_0)/g^2=k(U/g^2)\) e \((S-A_0)/g^2=(k-1)(U/g^2)\). Para cada primo \(q\), a potência \(q^{v_q(k)+v_q(U/g^2)}\) pode combinar fatores dos dois multiplicandos. Como \(q^{v_q(k)}\le k\), a potência combinada é no máximo \(k\sqrt{2bw/g}<w\sqrt{2bw}\). Para \(k-1\) vale a mesma cota. Como \(e^w>w^{12}/12!>8w^5\) para \(w>31\), temos \(w\sqrt{2bw}<b/(2w)<h\). O fator \(g^2\) removido pode recolocar primos no máximo \(g\le h\). Isso demonstra a afirmação para as três somas sem normalização. Também \(8A_0=(g-1)(g+1)\) e ambos os fatores são pares. Se \(A_0>0\), todo primo de \(A_0\) é no máximo \(g\le h\).

Na classe \(Y=kU\), \(g^2\mid8Y+1\) e \(g^2\mid U\) implicam \(g^2\mid1\). Assim (1) limita cada potência prima completa de \(P(b)\) por \(\sqrt{2b\log b}\). Para \(P(p)\) e \(S\), cada potência prima completa fica abaixo de \(h\). No encontro conhecido \(Y=28\), \(U=17\) e \(S=11\). O primo terminal 11 divide \(S\), e \(17\nmid28\).

A conclusão para potências completas nas somas sem normalização se estende a todo o ramo com \(8g^3w^5\le b\). De fato, recolocar \(g^2\) dá a cota \(g^2 k\sqrt{2bw/g}<\sqrt{2bg^3w^3}\le b/(2w)\). A condição vale em todo o caso \(2|A|\le k\), pois \(g^2\le4k+1<n<4w\) e \(e^w>w^{21}/21!>64w^{13/2}\) para \(w>31\). A última desigualdade se reduz à comparação inteira \(31^{29}>(64\cdot21!)^2\). Também vale para \(|A|\le 5\,000\) quando \(w\ge40\), pois \(g\le199\), \(e^{40}>8\cdot199^3\cdot40^5\) e \(e^w/w^5\) cresce nessa faixa.

## Índice par com parte ímpar maior que um

Suponha \(J/g=F_j\), com \(j\) par e distinto de uma potência de 2. Escreva \(j/2=as\) com \(a\) potência de 2 e \(s\ge3\) ímpar. O polinômio que exprime \(L_{as}\) em função de \(L_a\) tem grau \(s\) e é ímpar. Isso segue da recorrência \(M_{i+1}(X)=XM_i(X)-M_{i-1}(X)\), com \(M_0=2\), \(M_1=X\). Logo \(L_a\mid L_{as}\). Pela monotonicidade de \(L_i=\alpha^i+\alpha^{-i}\),

\[
 L_{as}\ge L_{3a}=L_a^3-3L_a\ge n L_a.
\]

Temos ainda \(L_a\ge n\). Portanto \(L_a\) e \(L_{as}/L_a\) são no máximo \(L_{as}/n\), e todo primo de \(L_{as}\) fica nesse limite. Usando \(F_j=F_{as}L_{as}\) e \(n-1<L_{as}/F_{as}\le n\), obtemos \(P^+(F_j)\le\sqrt{F_j/(n-1)}\), onde \(P^+(N)\) é o maior primo de \(N>1\). O termo vizinho \(F_{j-1}\) é ímpar e \(F_{j-1}<F_j/(n-1)\). As duas cotas dão

\[
 P^+(U/g^2)\le \sqrt{\frac{nJ}{(n-1)(n-2)g}}. \tag{2}
\]

A cota vale para \(P^+((P(p)-A_0)/g^2)\) e \(P^+((S-A_0)/g^2)\) após tomar o máximo com \(k\). A conclusão refinada (2) trata dos primos. Como \(L_a\) e \(L_{as}/L_a\) podem compartilhar um divisor primo, usa-se (1) para potências completas.

O teste exclui um segundo encontro isolado quando ele satisfaz a hipótese de Lucas e alguma das somas viola as cotas. A existência de um fator excepcional em toda altura candidata, ou de um argumento que imponha \(U\mid Y-A_0\) fora das classes assinadas demonstradas, permanece em aberto. [Verificação inteira de identidades e controles](check_lucas_factors.js)

O verificador testou 112 pares da recorrência, incluindo 31 com a cota refinada e 127 ocorrências de primos compartilhados na multiplicação por \(k\) ou \(k-1\). Entre os 20 encontros inferiores positivos com \(b>1\) do catálogo até \(36\cdot10^{12}\), nenhum tem \(U\mid T(t)-A_0\). Os pares da recorrência servem para verificar as identidades. O controle genuíno verifica separadamente o encontro em 28. [Catálogo inferior](../../cobertura_36t.json)
