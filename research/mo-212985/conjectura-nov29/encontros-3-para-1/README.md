# Encontros entre somas iniciais de primos e não primos

Sejam \(p_i\) o \(i\)-ésimo primo e \(b_j\) o \(j\)-ésimo inteiro positivo não primo, contando 1. Ponha \(P_i=\sum_{k\le i}p_k\) e \(C_j=\sum_{k\le j}b_k\). A condição de triangularidade fica fora da busca.

Há **quatro** igualdades positivas \(P_i=C_j\) com \(j/i\le3\), **nove** com \(j/i\le4\) e **dez** com \(j/i\le327155751/76098848\). A tabela lista as dez em ordem crescente de valor. O limite para cada linha é decidido por multiplicação inteira.

| \(i\) | \(j\) | \(p_i\) | \(b_j\) | \(P_i=C_j\) | \(j/i\le3\) | \(j/i\le4\) |
|---:|---:|---:|---:|---:|:---:|:---:|
| 2 | 2 | 3 | 4 | 5 | sim | sim |
| 5 | 5 | 11 | 9 | 28 | sim | sim |
| 163 | 334 | 967 | 414 | 71 208 | sim | sim |
| 166 | 341 | 983 | 423 | 74 139 | sim | sim |
| 40 207 | 129 288 | 482 593 | 142 511 | 9 260 197 734 | | sim |
| 46 175 | 149 567 | 561 199 | 164 637 | 12 374 540 078 | | sim |
| 1 006 552 | 3 746 556 | 15 592 813 | 4 031 808 | 7 574 780 746 329 | | sim |
| 1 210 521 | 4 538 059 | 18 991 039 | 4 878 612 | 11 101 148 723 618 | | sim |
| 3 547 299 | 13 835 181 | 59 735 051 | 14 793 444 | 102 581 905 748 236 | | sim |
| 19 169 178 | 79 074 711 | 357 198 967 | 83 961 758 | 3 325 997 869 054 417 | | |

## Fronteira da busca

A redução em Lean para \(j\le3i\) dá \(i\le109051917\) e \(j\le327155751\). O programa cruza todos os índices desse retângulo avançando a sequência com a menor soma, após registrar cada igualdade. As somas são estritamente crescentes, portanto o avanço descarta somente comparações impossíveis. O processo termina quando a sequência a avançar alcança seu último índice admissível.

O primeiro limite atingido foi o não primo \(J=327155751\), com \(b_J=345742820\) e \(C_J=56647645005873632\). O primeiro primo que supera essa soma tem índice \(I=76098848\) e valor \(p_I=1529010341\). Os valores exatos são

\[
P_{I-1}=56647644836578110<C_J<P_I=56647646365588451.
\]

## Extensão por monotonicidade

Em um encontro posterior a \(C_J\), temos \(j>J\) e \(i\ge I\) pela desigualdade acima. Defina \(U_i=\sqrt{8P_i+1}/i\) e \(V_j=\sqrt{8C_j+1}/j\). \(U_i\) é crescente para \(i\ge4\) e \(V_j\) é decrescente para \(j\ge2\). [Prova das monotonicidades](../ranks/RankMonotonicity.md)

Como em qualquer encontro vale \(U_i/V_j=j/i\), a fronteira certifica

\[
\frac ji\ge\frac{U_I}{V_J}
=\frac JI\sqrt{\frac{8P_I+1}{8C_J+1}} > \frac JI
=\frac{327155751}{76098848}\approx4.299089403.
\]

Isso torna a varredura completa para a última razão da desigualdade e, em particular, para 4. As dez linhas satisfazem \(jI\le iJ\), conforme teste exato do verificador.

## Reprodução

Em PowerShell, a partir da pasta deste arquivo, com Go 1.21 ou posterior:

```powershell
go build -trimpath -o merge.exe merge.go
go build -trimpath -o verify.exe verify.go
Measure-Command { .\merge.exe | Set-Content -Encoding ascii results.json }
Measure-Command { .\verify.exe results.json | Out-Host }
```

O gerador usa um crivo segmentado de ímpares e dois fluxos de somas. O verificador usa um único crivo de Eratóstenes em vetor de bits, percorre os não primos e calcula \(C_j=b_j(b_j+1)/2-\sum_{p\le b_j}p\). Ele confere os limites, os totais, a soma prima anterior e cada uma das dez linhas. No Windows amd64 com Go 1.26.2, uma execução levou cerca de cinco segundos para a junção e nove para a conferência, sem contar a compilação. O crivo do verificador ocupa aproximadamente 96 MB. [Resultado completo](results.json)
