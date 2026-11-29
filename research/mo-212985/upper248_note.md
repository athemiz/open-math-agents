# Janelas de somas primas sem triangulares em cortes decimais

Lean verifica um critério que exclui a triangularidade de todos os prefixos primos numa janela a partir de uma soma conhecida. O critério limita o número de termos por uma roda de resíduos e verifica um único intervalo estrito entre dois múltiplos consecutivos. Nenhuma instância requer a lista de primos da janela ou a soma dos não primos. A maior instância cobre **484.984.500 cortes**, de `100000000000000000000000000` a `100000000000000000484984499`, inclusive, sob a hipótese do valor publicado de `P(10^26)`. [Somas publicadas no README do primesum](https://github.com/kimwalisch/primesum#a046731-world-records)

## Critério certificado

Denote a soma de âncora por `Y = P(A)`, escreva `Y = T(t₀) + δ` com `δ ≥ 0`, e ponha `L = 2t₀+1`. Para `A ≤ x < A+W`, sejam `k` o número de primos em `(A,x]` e `e` a soma de seus deslocamentos em relação a `A`. Então `P(x) = Y + Ak + e` e `0 ≤ e ≤ Wk`. Se `W = cM`, `M ≤ A` e `M > 0`, a injeção de cada primo `q` no par `((q−A)/M, q mod M)` dá `k ≤ c φ(M)`. O segundo componente é um resíduo coprimo com `M`, pois `q` é um primo maior que `M`. A divisão no primeiro componente é inteira.

Se `P(x) = T(t₀+h)`, então `h ≥ 0` e

```text
Lh + h² = 2δ + 2Ak + 2e.
```

Para um limite de rank `K ≥ c φ(M)`, a desigualdade `2δ + 2K(A+W) ≤ LH` garante `h ≤ H`. Escolha inteiros `m,d` com `d ≥ 0` e escreva `E = 2dA−mL`. O encontro exigiria

```text
L(dh−mk) = 2dδ + kE + 2de − dh².
```

O lado direito está no intervalo fechado `[2dδ + min(0, KE) − dH², 2dδ + max(0, KE) + 2dWK]`. Se esse intervalo está estritamente dentro de `(jL,(j+1)L)` para algum inteiro `j`, a igualdade é impossível. `upper248_RankWindow` verifica essa dedução e a aplica a `Progress.primes` e `integerSums`.

## Intervalos verificados

Para `A = 10^n`, cada linha dá a contagem de cortes cobertos, incluindo o próprio `A`. O limite inclusivo é `A+W−1`. Cada teorema tem a igualdade numérica de `P(A)` como hipótese explícita. A busca por frações contínuas testa possíveis inclinações `m/d` e bissecta o número de ciclos da roda para o critério uniforme. Os comprimentos são os melhores certificados encontrados na busca, e as janelas são disjuntas. [Tabela das âncoras até 10²⁰](https://github.com/kimwalisch/primesum#benchmark), [Tabela das âncoras de 10²¹ a 10²⁶](https://github.com/kimwalisch/primesum#a046731-world-records)

| n | M | W |
| ---: | ---: | ---: |
| 15 | 2.310 | 122.430 |
| 16 | 2.310 | 129.360 |
| 17 | 2.310 | 249.480 |
| 18 | 2.310 | 272.580 |
| 19 | 30.030 | 15.315.300 |
| 20 | 510.510 | 5.105.100 |
| 21 | 510.510 | 5.105.100 |
| 22 | 510.510 | 9.699.690 |
| 23 | 510.510 | 29.099.070 |
| 24 | 510.510 | 118.948.830 |
| 25 | 9.699.690 | 164.894.730 |
| 26 | 9.699.690 | 484.984.500 |

Na última linha, `φ(M) = 1.658.880`, o número de ciclos é 50 e o limite incondicional de rank é 82.944.000. A checagem aritmética escolhe `m = 197.271.373`, `d = 25.603.917`, `H = 639.061.468` e `j = 10.372.098`. O totiente é provado a partir dos oito fatores primos do módulo.

O módulo geral compilou em 45,325 s e as doze instâncias em 52,397 s. As 17 consultas de axiomas encontraram `propext`, `Classical.choice` e `Quot.sound`. Uma execução local de Deléglise–Rivat também confirmou o valor publicado de `P(10^15)`. As janelas certificadas ficam além do intervalo contínuo anterior. A unicidade irrestrita permanece em aberto.

## Reprodução

Use Lean 4.33.1 com `PotenciasPrimasNaJanela` e as dependências anteriores compiladas. A entrada `pivot_sieve244_decimal_oeis_bfile.txt` tem SHA-256 `b592a22dbd89ee205681d5eaca3c5cdf9646d5352bb250b62923f7d199ee4527`. Os numerais no arquivo Lean reproduzem os valores da tabela publicada e os certificados do arquivo JSON. [Registro oficial da sequência A046731](https://github.com/oeis/oeisdata/blob/main/files/A046/b046731.txt)

```powershell
uv --no-cache run --offline python work/upper248_search.py work/pivot_sieve244_decimal_oeis_bfile.txt work/upper248_rank_windows.json
uv --no-cache run --offline python work/upper248_write_lean.py work/upper248_rank_windows.json work/upper248_DecimalWindows.lean
& work/rodar_lean_pesquisa.ps1 -Source work/upper248_RankWindow.lean -Jobs 1 -Object
& work/rodar_lean_pesquisa.ps1 -Source work/upper248_DecimalWindows.lean -Jobs 1 -Object
```
