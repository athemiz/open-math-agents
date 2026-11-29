# Um primo comum às duas partes livres de quadrados

Seja $C(B)=T(t)>0$ um encontro inferior genuíno com $B>36{,}200{,}000{,}000{,}000$. Escreva $w=\log B$, $D_B=\operatorname{sf}(T(B))$ e $D_t=\operatorname{sf}(T(t))$. Denote por $n,m$ os índices das duas soluções nas respectivas famílias de Pell $u^2-8D v^2=1$ com $u=2B+1,2t+1$. Se $q$ é um primo de $\gcd(D_B,D_t)$, então

* $q>1+\sqrt{4B+2}/(8w)$ implica $\gcd(n,m)=1$.
* $q>(1+\sqrt{B+1})/2$ implica $n=m=1$.

As conclusões aplicam-se em particular quando $T(t)=P(p)$. Um $q$ desse tipo divide as duas somas primas genuínas, pois divide também $P(B)=T(B)-T(t)$. As desigualdades excluem as combinações indicadas em um encontro individual. Os casos com índices coprimos permanecem possíveis na demonstração. [Espaçamento anterior em uma mesma dupla de classes](../inventario-classes/RepeatSpacing.md)

## Redução por um divisor comum dos índices

Seja $e\ge2$ um divisor de $\gcd(n,m)$. As soluções de índices $n/e,m/e$ produzem inteiros positivos $B_e,t_e$ de mesmas partes livres de quadrados que $B,t$. Defina

\[
 x=\operatorname{arcosh}(2B+1),\quad y=\operatorname{arcosh}(2t+1),
 \quad h_e=B_e-t_e=\tfrac12(\cosh(x/e)-\cosh(y/e)).
\]

As cotas recíprocas para a soma prima genuína dão $w-.52<T(B)/P(B)<w-.50$ e $B/(2w)<h=B-t<(B+1)/30$. Logo $t>9B/10$. Integrando a derivada de $\operatorname{arcosh}$ entre $2t+1$ e $2B+1$,

\[
 \frac1{3w}<\frac{2h}{2B+1}<x-y<\frac ht<\frac1w.
\]

Para a última desigualdade, use $h=B(B+1)/(z(B+t+1))$, $z=T(B)/P(B)>.98w$ e $B+t+1>1.9B$. Como $\sinh(x/e)<\tfrac12\exp(x/e)$ e $x<\log(4B+2)$,

\[
 1\le h_e<\frac{(4B+2)^{1/e}}{4ew}. \tag{1}
\]

Se $h_e\ge2$, os resíduos de $B_e,t_e$ módulo $q$ pertencem a $\{0,-1\}$, pois $q\mid T(B_e),T(t_e)$. Portanto $q$ divide um dos três inteiros positivos $h_e,h_e-1,h_e+1$ e $q\le h_e+1$. Em particular,

\[
 q<1+\frac{(4B+2)^{1/e}}{4ew}\le1+\frac{\sqrt{4B+2}}{8w}. \tag{2}
\]

De forma análoga, $2\gcd(D_B,D_t)$ divide $h_e(h_e-1)(h_e+1)$ quando $h_e\ge2$, pela distribuição das potências primas nos pares de fatores consecutivos. [Cotas recíprocas e produto dos três fatores](../../excesso-zero-nov29/divisores-entre-somas/SharedPrimeFactors.md)

Se $h_e=1$, use $q\mid T(B_e)-T(t_e)=B_e$. Integrar a derivada da mesma função entre os novos índices dá $(x-y)/e<1/t_e$. Portanto $q\le t_e+1<3ew+1$. Temos $e\le n<x<w+2$ porque o logaritmo da menor unidade Pell é maior que $1$: o traço inteiro ímpar é no mínimo 3. Assim $q<4w^2<\sqrt{4B+2}/(8w)$ para $w>31$. Basta para esta comparação que $e^{w/2}>16w^3$, cujo quociente à direita cresce com $w>6$ e que vale em $31$ por $(5/2)^{15}>16\cdot31^3$. Isso completa a prova da primeira afirmação, inclusive com índices reduzidos consecutivos.

Para $e$ fixado e $B\to\infty$, a expansão $P(B)\sim B^2/(2w)$ dá $x-y\sim1/(2w)$ e $h_e\sim(4B)^{1/e}/(8ew)$. Portanto para cada $e\ge2$ fixado a condição $e\mid\gcd(n,m)$ impõe $q\le1+(1+o(1))(4B)^{1/e}/(8ew)$.

## Exclusão de um índice repetido

Seja $B_1$ o primeiro inteiro positivo com $\operatorname{sf}(T(B_1))=D_B$. Se $n\ge2$ então $B\ge4B_1(B_1+1)$, pois a segunda coordenada de corte, de traço $2(2B_1+1)^2-1$, é $4B_1(B_1+1)$. Como $q\mid D_B$, o primo divide $B_1(B_1+1)$. Isso dá

\[
 q\le B_1+1\le \frac{1+\sqrt{B+1}}2.
\]

O mesmo argumento vale para $m\ge2$ com $t$ no lugar de $B$. Como $t<B$, a segunda afirmação segue. O argumento também mostra $D_B\le T(B_1)\le B/8$ quando $n\ge2$ e $D_t\le t/8$ quando $m\ge2$. Em particular $\gcd(D_B,D_t)>B/8$ implica $n=m=1$ sem depender da existência de um primo individual grande.
