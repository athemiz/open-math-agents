# Controle combinatório dos dois extremos primos

No nível inteiro \(r\), seja \(S(v,r)\) a soma dos números de 2 até \(v\)
que são primos ou cujo menor fator primo é pelo menos \(r\). Para um primo
\(r\) e \(r^2\le v\), os únicos termos retirados na passagem a \(r+1\)
são os produtos \(rm\) cujo menor fator primo é \(r\), com \(m\ge r\).
Dividir por \(r\) dá uma bijeção com os termos de \(S(\lfloor v/r\rfloor,r)\)
de índice pelo menos \(r\). Assim
\[
S(v,r+1)=S(v,r)-r\bigl(S(\lfloor v/r\rfloor,r)-S(r-1,r)\bigr).
\]
Essa forma conserva todos os primos em cada nível. A formulação ponderada
de crivo parcial aparece em [Orlov, §2](https://arxiv.org/pdf/2111.15545).

O módulo Lean certifica a recorrência, a base \(S(v,2)=T(v)-1\) para
\(v\ge1\), a ausência de atualização em níveis compostos e em \(v<r^2\),
o teste \(S(r,r)-S(r-1,r)\) que identifica níveis primos e a identificação
da soma terminal com `Nat.primesLE`. Também prova o tamanho máximo de
\(2k\) chaves e o fechamento sob os quocientes positivos, para a tabela
com as chaves \(1,\ldots,k\) e \(\lfloor n/d\rfloor\) para \(1\le d\le k\)
quando \(n<(k+1)^2\). [Núcleo Lean](SomaCrivoLegendre.lean)

O controle em Python usou \(k=\lfloor\sqrt n\rfloor\) e percorreu as
chaves em ordem decrescente em cada nível primo. Como a chave lida por
uma atualização é \(\lfloor v/r\rfloor<v\), seu valor ainda é o do nível
anterior. A recorrência também foi executada com peso 1 para conferir a
contagem. Um teste por divisão experimental concordou com todas as somas
e contagens até 256 e confirmou os dois primos extremos.

| \(p\) | \(\pi(p)\) | \(P(p-1)\) | \(P(p)\) | Chaves em \(p\) |
| ---: | ---: | ---: | ---: | ---: |
| 173297087 | 9677066 | 813577554245256 | 813577727542343 | 26327 |
| 245648639 | 13454251 | 1604393249513685 | 1604393495162324 | 31345 |

As somas inferiores são \(P(41577291)=50757958012908\) e
\(P(58350828)=98016240145425\). Os quatro valores superiores e os dois
inferiores foram recomputados separadamente. Os seis cálculos levaram
2,13 s nesta execução. Verificaram-se \(C(B)=T(t)\) e, nos dois pares,
\(P(p-1)<T(t)<P(p)\) com os excessos do registro anterior.
[Verificador](legendre235_check.py) · [Registro](legendre235_check.json)

A auditoria do módulo retornou `propext`, `Classical.choice` e `Quot.sound`.
As igualdades numéricas acima foram verificadas pelo programa Python.
Para certificar esses seis resultados diretamente pela recorrência de
Legendre, é preciso formalizar também o laço que atualiza a tabela.
