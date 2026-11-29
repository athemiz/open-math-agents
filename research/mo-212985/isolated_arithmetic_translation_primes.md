# Primos excepcionais para uma translação comum

Se \(T(B)-T(t)=P(B)>0\), ponha \(h=B-t\), \(J=B+t+1\) e suponha
\(4h\le B\). Para um primo \(q>B\), existe um par diferente
\((t',B')\) de índices não negativos com
\[
T(B')-T(t')=P(B),\qquad T(t')\equiv T(t)\pmod q,
\]
exatamente quando \(q=J-u\) ou \(q=J+u\), para um divisor próprio positivo
\(u\mid h\) com \(h/u\) ímpar. O par é único quando existe. Em particular,
os primos excepcionais estão todos no intervalo aberto \((2t+1,2B+1)\).

Ponha \(h'=B'-t'\), \(J'=B'+t'+1\). Então \(h'J'=hJ\) e \(h',J'\) têm
paridades opostas. Ademais, \(0<h'<\sqrt{hJ}\le B/\sqrt2\). As duas
congruências de quadrados dos índices ímpares dão
\[
(h',J')\equiv (h,J),\ (-h,-J),\ (J,h),\ (-J,-h)\pmod q.
\]
A primeira devolve \(h'=h\), portanto o mesmo par. A segunda nada dá,
pois \(h+h'<q\). Como \(B<J\le2B<2q\), as outras deixam
\(h'=|J-q|\) ou \(h'=2q-J\) com \(q<J\). Se \(J=q\) as duas últimas
congruências teriam \(h'=0\bmod q\), impossível.

No primeiro caso, \(u=|J-q|\) é coprimo a \(J\) pela primalidade de \(q\),
portanto \(u\mid h\). O caso \(u=h\) devolve o mesmo par. Agora
\(J'=(h/u)J\); como \(q\) é ímpar, \(u\) e \(J\) têm paridades opostas.
Logo \(h/u\) deve ser ímpar, condição automática quando \(J\) é par.
A recíproca usa \((h',J')=(u,(h/u)J)\), que tem paridades opostas e a
congruência exigida em ambos os sinais de \(q=J\pm u\).

No outro caso, \(h'=2q-J>h\) e \(\gcd(h',J)=\gcd(2,J)\). Se \(J\) é ímpar,
então \(h'\mid h\), impossível. Se \(J\) é par, \(h'/2\mid h\) e
\(h'/2>h/2\), logo \(h'=2h\) e \(J'=J/2=q-h\). Como \(h\) e \(q\) são
ímpares, \(J'\) é par, violando a paridade oposta. Isso esgota os casos.

Para um par excepcional, escreva \(v=h/u\). A translação positiva vale
\[
8\big(T(t')-T(t)\big)=(v^2-1)(J-u)(J+u).
\]
Se esse inteiro tem dois fatores primos maiores que \(B\), eles são
exatamente os dois primos \(J\pm u\) e ambos têm valoração um. De fato,
os fatores de \(v^2-1\) são compostos de primos no máximo \(v+1\le h+1\le B\),
e \(J\pm u<2B+1\). O primeiro primo \(r>B\) não é excepcional quando
\(r\le2t+1\), em particular na faixa de um eventual segundo acerto pela
cota explícita da lacuna. O resultado amplia a faixa \(q>2B\) da rigidez
anterior e dá a lista exata de falhas dentro do bloco real. Ele pode ser
aplicado mesmo quando a soma prima superior ultrapassa \(T(t)\).
[Rigidez anterior](RigidityOfTranslatedTriangularPairs.md) ·
[Axler, Teorema 4](https://math.colgate.edu/~integers/s52/s52.pdf)

Nos 20 cortes inferiores exatos elegíveis, a enumeração conferiu 1.708
pares alternativos e 33 ocorrências de primos excepcionais. Em nenhum
deles o primeiro primo acima de \(B\) era excepcional. No acerto 28,
\((t,B)=(7,9)\), \(h=2,J=17\) e o único divisor próprio 1 tem quociente
par, portanto a lista é vazia. Um controle com falha de rigidez é
\((t,B)=(911,989)\), \(P(B)=74139\), \(q=J+6=1907\) e
\((t',B')=(12353,12359)\). A translação vale \(75889065=39795q\).
A tabela inferior principal certifica \(C(989)=415416\); o prefixo
superior que o alcança ultrapassa-o em 446. [Verificador](isolated_arithmetic_checks.py) ·
[Registro](isolated_arithmetic_checks.json)
