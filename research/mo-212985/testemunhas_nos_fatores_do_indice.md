# Testemunhas nos fatores do índice de um cruzamento inteiro

Considere um cruzamento inteiro \(s_*=T(t)=C(B)\), com \(B\) canônico,
e o único primo \(p\) com \(P(p-1)<s_*\le P(p)\). Escreva
\[
n=P(p)-s_*,\quad U=P(B),\quad
S=P(p)-P(B),\quad h=B-t,\quad M=t(t+1).
\]
Assim \(0\le n<p\) e o acerto triplo equivale a \(n=0\).
O número \(S\) é a soma dos primos no intervalo \((B,p]\) se \(p>B\).
De \(U=T(B)-T(t)\) resulta a identidade inteira
\[
1-8S+8n=(2B+1)^2-8M.
\tag{1}
\]

Para cada primo ímpar \(\ell\) e potência \(\ell^e\mid M\), exatamente
um dos índices \(t,t+1\) é divisível por \(\ell\). Pondo
\(\varepsilon=0\) quando \(\ell^e\mid t\) e \(\varepsilon=1\) quando
\(\ell^e\mid t+1\), o resto da raiz canônica em (1) é
\[
1-8S+8n\equiv(2h+1-2\varepsilon)^2\pmod{\ell^e}.
\tag{2}
\]
A classe fica excluída inteira se algum \(\ell\mid t(t+1)\) torna
\(1-8S\) um não resíduo. O teste usa a diferença dos prefixos
módulo \(\ell\) e dispensa avaliar o erro \(n\) ou saber a raiz
prescrita \(2B+1\bmod\ell\). Como \(\ell\le t+1\le B\) em todo
cruzamento com \(s_*\ge2\), os primos no bloco superior são todos
unidades. Quando \(p>B\), basta calcular a soma ponderada das
contagens nas classes não nulas.

O teste vale também nas potências. Se \(v_\ell(1-8S)<e\), esse expoente
precisa ser par e a unidade restante precisa ser quadrada módulo
\(\ell\). Se \(v_\ell(1-8S)\ge e\), a raiz zero é permitida. Para
expoente par e unidade quadrada, o levantamento usa que uma raiz
unitária tem derivada \(2r\) invertível em \(\ell\) e depois multiplica
a raiz por \(\ell^{v_\ell(1-8S)/2}\). Sem a raiz prescrita, a quadratura
é a condição local exata para que *algum* \(h\bmod\ell^e\) resolva
(2) com \(n=0\).

## Controles exatos

Em \(t=29,B=34\), temos \(C(34)=T(29)=435\) e o bracket é
\(P(58)=381<435<P(59)=440\). Como \(3\mid30\), basta somar as
classes módulo \(3\) dos primos \(37,41,43,47,53,59\).
Há dois na classe \(1\) e quatro na classe \(2\), logo \(S\equiv1\)
e \(1-8S\equiv2\pmod3\). Toda a família de cruzamentos inteiros com
\(3\mid t(t+1)\) e esse mesmo resto da soma do bloco fica excluída.

Em \(t=1457,B=1575,p=4091\), vale \(3^6\mid t+1\) e \(S=887051\).
O discriminante vale zero módulo \(3\), porém vale \(3\) módulo \(9\).
Assim o primo \(3\) só testemunha a partir do primeiro levantamento.

Também se pode testar as duas extremidades reais do bracket com a
mesma testemunha, usando \(S\) e \(S-p\) em (1). Em \(t=911,B=989\),
o valor é \(415416\) e \(p=2467\). Para \(19\mid912\), as duas somas
do bloco valem \(8\) e \(11\) módulo \(19\), respectivamente.
Os discriminantes correspondentes valem \(13\) e \(8\), ambos não
resíduos módulo \(19\).

O controle em \(28\) dá \(t=7,B=9,p=11,S=11\) e
\(1-8S\equiv4\pmod7\), o quadrado do resto da raiz canônica.

## Os 19 cruzamentos não triviais conhecidos

Nos 19 registros \(T(t)=C(B)>28\) da cobertura já auditada, existe
uma testemunha módulo um primo ímpar de \(t\) ou \(t+1\) em todos
os casos. A tabela de valores exatos, com uma testemunha por linha,
está em [testemunhas_dos_indices.log](testemunhas_dos_indices.log).
[Registros da cobertura](cobertura_36t.json)

O programa [conferir_testemunhas_dos_indices.py](conferir_testemunhas_dos_indices.py)
lê esses registros, fatora os dois índices e certifica os símbolos
por exponenciação modular. Recalcula os prefixos dos três exemplos
pequenos e de \(28\) por Eratóstenes. Para as demais linhas, usa
os prefixos já auditados e os brackets do registro. Para reproduzir,
execute na pasta que contém os dois arquivos.

    python conferir_testemunhas_dos_indices.py

## Limite da informação local

Mesmo a quadratura em todas as potências de \(t(t+1)\) admite
erros positivos compatíveis com a largura do salto. Para
\(1\le k\le\min(B,\lfloor(p-1)/B\rfloor)\), defina
\[
n_k=T(B)-T(B-k),\qquad S_k=T(t)+n_k-P(B).
\]
Os \(n_k\) são distintos e satisfazem \(0<n_k<p\). Temos exatamente
\[
1-8S_k=(2(B-k)+1)^2-8t(t+1).
\]
Logo todos os testes de quadratura nos fatores dos índices aceitam
esses erros hipotéticos. Como \(p/B\sim\sqrt{\log p}\) para um
cruzamento no salto, a quantidade desses erros cresce na mesma
ordem. A construção diz respeito aos restos admissíveis e não
afirma que um \(S_k\) seja uma soma real de primos. O passo ainda
aberto é obrigar uma testemunha para algum fator em cada cruzamento
inteiro futuro, ou excluir pelo comportamento do prefixo real os
restos que ficam admissíveis.
