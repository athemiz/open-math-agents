# Só um primo ímpar na soma prima inferior

Seja $Y=T(t)=P(p)=C(B)>0$ um encontro genuíno e ponha $U=P(B)$. Suponha que $U$ tenha no máximo um divisor primo ímpar, sem limite para sua base ou seu expoente. Então **os dois produtos dos discriminantes nos vizinhos primos imediatos são não quadrados**. Especificamente, para $H(S)=(8S+1)(8(S+U)+1)$, o resultado vale para $S=P(p)-p$ e $S=P(p)+p_+$, onde $p_+$ é o primeiro primo após $p$. Assim uma igualdade de partes livres de quadrados em qualquer um desses vizinhos exclui um encontro isolado com esse suporte de $U$. O argumento vale mesmo quando o primo ímpar divide os dois fatores de $2U$. [Identidade do produto e estimativas no passo primo](../divisores-no-salto/DivisoresDoProduto.md)

## Redução ao divisor transferido em um salto primo

Nesta nota $h=B-t$ e $J=B+t+1$ são os fatores sem normalização. Eles têm paridades opostas e $hJ=2U$. Na faixa $B>36.2$ trilhões, suponha por contradição que o produto de um dos vizinhos seja quadrado. Seja $r$ o primo do salto, e sejam $h^2\pm e$ e o fator complementar os dois divisores inteiros positivos de produto $(hJ)^2$ fornecidos pelo produto quadrado. O sinal positivo em $h^2+e$ corresponde ao vizinho anterior, e o negativo ao posterior. Sabemos $8<e<h$ e $e<r$. Escreva

\[
 c=\gcd(e,h^2),\qquad s=e/c,\qquad R=h^2/c.
\]

A igualdade dos produtos em ambos os lados dá

\[
 sJ^2=(8r+e)(R\pm s),\qquad s\mid8,\qquad R\pm s\mid J^2. \tag{1}
\]

Com efeito, $\gcd(s,R\pm s)=1$, de modo que $s$ divide $8r+e$ e $8r$, e $R\pm s$ divide $J^2$. Como $s\le e<r$ e $r$ é primo, segue $s\mid8$. Além disso $R-s=(h^2-e)/c\ge(h^2-e)/e>h-1>1$. Se $h$ é ímpar, $s$ só pode ser $1$ ou $8$. Se $s$ fosse par, o divisor ímpar $h^2\pm e$ teria de ser $1\pmod 8$, de onde $8\mid e$ e, como $c$ é ímpar, $s=8$. Se $h$ e $e$ são pares, a valuação diádica de $h^2\pm e$ deve ser a de $h^2$, portanto $v_2(e)>2v_2(h)$. [Estimativas explícitas para $e$ e paridade do divisor](../divisores-no-salto/DivisoresDoProduto.md)

## Quando o fator menor é ímpar

Escreva $h=\ell^a$ e $J=2^b\ell^d$ com $\ell$ primo ímpar. Aqui $a,b\ge1$ porque $h>e>8$ e $J$ é par. Como $c=\ell^j\le e<h$, temos $R=\ell^n$ com $n=2a-j\ge a+1\ge2$. A potência de dois $s$ é coprima a $\ell$, de modo que $R\pm s$, divisor de $J^2$ por (1), é uma potência de dois maior que $1$. A escolha $s=8$ é impossível, pois $R\pm8$ é ímpar.

Se $s=1$ e o vizinho é o anterior, então $\ell^n+1$ é uma potência de dois maior que $2$. Para $n$ par, ela é $2\pmod8$, impossível. Para $n$ ímpar, a fatoração por $\ell+1$ tem cofator ímpar maior que $1$. No vizinho posterior teríamos $\ell^n-1$ potência de dois. Se $n$ é ímpar, a fatoração por $\ell-1$ tem cofator ímpar maior que $1$. Se $n$ é par, os fatores $\ell^{n/2}-1,\ell^{n/2}+1$ são potências de dois que distam $2$, logo são $2$ e $4$. Isso exige $\ell=3,n=2$, $a=1,j=0$ e $e=c=1$, o que contradiz $e>8$.

## Quando o fator menor é par

Escreva $h=2^b\ell^a$, $J=\ell^d$, com $b,d\ge1$ e $a\ge0$. Se $e$ é par, temos $c=2^{2b}\ell^j$ pela valuação diádica acima. Assim $R$ é uma potência positiva de $\ell$ maior que $1$, pois $R\ge h^2/e>h$. Então $R\pm s$ é coprimo a $\ell$, contrapondo-se ao fato de ser um divisor maior que $1$ de $J^2$.

Se $e$ é ímpar, então $s=1$ e $c=e=\ell^j$. Agora $R=2^{2b}\ell^{2a-j}$. O divisor $R\pm1$ é uma potência positiva de $\ell$, então $j=2a$. Temos $e=\ell^{2a}$, com $a\ge1$ por $e>8$, e $e<h$ dá $\ell^a<2^b$.

No vizinho anterior, $2^{2b}+1=\ell^n$. Se $n$ é par, dois quadrados positivos diferem por $1$, impossível. Se $n\ge3$ é ímpar, $\ell^n-1$ teria um cofator ímpar maior que $1$ ao ser dividido por $\ell-1$. Logo $n=1$ e $\ell=2^{2b}+1>2^b$, contradizendo $\ell^a<2^b$. No vizinho posterior, $2^{2b}-1=\ell^n$. Os fatores $2^b-1$ e $2^b+1$ são ímpares e coprimos, então o menor é $1$. Isso dá $b=1$, $\ell=3$, novamente contradizendo $\ell^a<2^b$.

O caso em que $U$ é potência de dois já é incompatível com $hJ=2U$ e $1<h<J$ na faixa aberta, pois um dos fatores é ímpar. Abaixo da faixa consta só 28, que tem $U=17$ e os dois produtos vizinhos $137\cdot273$ e $329\cdot465$ não quadrados. [Cobertura contínua](../../ContinuousCoverage36200.md)

O verificador recalcula a condição de potência para 1.228 escolhas de $e$ em 635 fatorações de modelos com $U<10^4$ e esse suporte primo. Os modelos servem para conferir os passos inteiros, com a massa imposta pela fatoração. Execute `node check_support.js` nesta pasta. [Verificador](check_support.js)
