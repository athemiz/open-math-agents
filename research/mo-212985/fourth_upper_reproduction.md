# Certificado superior do quarto encontro inferior

Seja `P(n)` a soma dos primos até o corte inteiro `n`. O quarto encontro entre triangulares e somas de não primos acima de 10¹⁴ tem valor `Y = 44.000.970.048.906.445`, triangular de índice 296.651.209. A exclusão de `Y` de `primeSums` usa estes cortes adjacentes.

| Corte | `P(n)` |
| ---: | ---: |
| 1.343.338.848 | 44.000.969.985.220.857 |
| 1.343.338.849 | 44.000.971.328.559.706 |

`FourthMeissel.meissel` prova a identidade `S(n,r+1) = P(n) + semiprimeSum n r` para `n < (r+1)^3`. Cada composto sobrevivente tem uma única escrita `p*q` com primos `r < p ≤ q`. Sua contribuição é computada como `p * (P(n/p) - P(p-1))`, para `r < p ≤ √n`. No corte `n = 1343338849` e raio `r = 1103`, `FourthSemiprimeNumerics` prova

```lean
OMA.S_mo_212985.FourthMeissel.semiprimes_target :
  semiprimeSum 1343338849 1103 = 28397779524081127
```

A consulta de prefixos usa cinco máscaras de Eratóstenes verificadas, cada uma com um prefixo armazenado a cada 128 posições. O Lean confere as somas armazenadas em sequência, a partir do cálculo certificado `P(1103) = 94056`. O índice máximo consultado pela correção é 1.216.792 e as máscaras cobrem até 1.216.847. A avaliação percorre 139 fatias de no máximo 256 posições de `p`, de 1.104 a 36.651 inclusive. `FourthPrimeOracle.read_correct` acrescenta uma máscara curta certificada para expor uma única função exata em todo o intervalo `0 ≤ x ≤ 1216847`.

O pacote contíguo em `work/fourth-boundary` calcula `S(1343338849,1104)` por descida de Legendre. Em `SaltoDoQuartoPorMeissel`, `prime_value_of_meissel` recebe essa igualdade e `semiprimes_target` para obter o valor no corte maior. `FourthPrimeGap` verifica que 1.343.338.849 é primo com uma máscara de uma posição de raio 36.700. Seus teoremas `bracket_of_endpoint` e `skipped_of_endpoint` recebem a soma no corte maior e produzem, respectivamente, os dois valores da tabela e a exclusão de `Y`. A compilação desta parte cobre a correção e a passagem do valor no corte à lacuna. O enunciado global de MO-212985 permanece em aberto.

## Reprodução

Use Lean 4.33.1, Mathlib na revisão `0df444a360eaa60ab8c11dca51a86af692955474`, Python 3.10 ou superior e PowerShell 7. Execute da raiz do espaço de trabalho. `fourth_lean.ps1` aceita `-Plan`, `-Lean`, `-Mathlib` e `-ModulePath` para apontar para outro diretório de artefatos, outro executável, outra árvore Mathlib compilada e diretórios adicionais de objetos Lean. A execução registrada usou a árvore Mathlib compilada em `work/mathlib` e o executável em `work/lean-4.33.1-windows/bin/lean.exe`.

Os objetos das dependências anteriores devem estar no caminho de módulos. O núcleo de crivo usa `CrivoPorBits`, `SegmentosDaMascara` e `SomaDaMascaraPrima`. `FourthMeissel` também usa `PotenciasPrimasNaJanela` para a identidade entre o prefixo natural e `Progress.primes`, e `SomaCrivoLegendre` para `S`. As fontes correspondentes estão em `outputs` e `work`. Para o prefixo inicial da tabela, compile, em ordem, `SomaCrivoLegendre`, `CrivoExecutavelDosQuocientes`, `legendre244_correct`, `legendre244_eval` e `legendre244_anchors`, todos em `work`, com as mesmas dependências oficiais e o módulo `OMAStatements.S_mo_212985` já compilados. Para `FourthPrimeGap`, use também `ContinuarDepoisDoEncontro` do pacote inferior anterior. Seus objetos precedentes ficam em `work/lean-after-first`, `work/lean-lower-factors` e `work/lean-ate-2a26`. As instruções anteriores para o certificado de cem trilhões e os cortes agregados estão em `outputs/HundredTrillion.md` e `outputs/aggregate240_note.md`.

O gerador de linhas reutiliza `TabelaParaSomasAgregadas.lean` e `make_aggregate_rows.py`. Os geradores da tabela e dos semiprimos reutilizam `aggregate234_generate.py` e `aggregate234_manifest.py`. As fontes Lean manuscritas `FourthMeissel`, `FourthPrefixTable`, `FourthSemiprimeEval`, `FourthComputeSemiprimes`, `FourthPrimeGap`, `FourthTinyPrefix` e `FourthPrimeOracle` já devem estar no diretório indicado por `-Plan`.

```powershell
$plan = 'work/lean-after-fourth'
python work/fourth_prepare_basis.py $plan --cube
python work/fourth_prepare_basis.py $plan --full
python work/fourth_prepare_small.py $plan
python work/fourth_prepare_semiprimes.py $plan

& work/fourth_lean.ps1 -Modules FourthCubeRows,FourthFullRows,FourthMeissel,FourthPrefixTable -Workers 4
$bands = @('FourthSmallBand001', 'FourthSmallBand002', 'FourthSmallBand003', 'FourthSmallBand004', 'FourthSmallBand005')
& work/fourth_lean.ps1 -Modules $bands -Workers 4
& work/fourth_lean.ps1 -Modules FourthSmallPrefix,FourthSemiprimeEval,FourthPrimeGap,FourthTinyPrefix -Workers 4
& work/fourth_lean.ps1 -Modules FourthComputeSemiprimes,FourthPrimeOracle -Workers 2
& work/fourth_lean.ps1 -Modules FourthSemiprimePart1,FourthSemiprimePart2,FourthSemiprimePart3,FourthSemiprimePart4 -Workers 4
& work/fourth_lean.ps1 -Modules FourthSemiprimeNumerics

python work/fourth_upper_audit.py --plan $plan --primesum work/primesum-1.8/primesum.exe
```

A opção `--primesum` confere os dois cortes com Deléglise–Rivat e Lagarias–Miller–Odlyzko. O último comando pode ser executado sem essa opção. As verificações Lean usam conversão no kernel (`Eq.refl`) para validar as máscaras e os valores inteiros. O teste de primalidade do corte maior e o transporte a `primeSums` também são verificados no kernel.

`fourth_upper_manifest.json` registra os SHA-256 das fontes, dos objetos Lean e das dependências diretas selecionadas. A auditoria regenerou 13 fontes Lean e `small_manifest.json` com igualdade byte a byte em um diretório temporário. Os 20 módulos compilados têm consultas de axiomas aprovadas, com dependências restritas a `propext`, `Classical.choice` e `Quot.sound`. O SHA-256 do manifesto desta execução é `af275dccf3d8259b791df995d4acd5ba06db052d60ed339824f587871b7f37d2`. Os tempos e os hashes dos objetos compilados descrevem a execução registrada.

| Fase | Tempo por módulo com importações |
| --- | ---: |
| Máscaras e prefixos locais, cinco bandas | 57,317–69,886 s |
| Somatórios parciais dos semiprimos, quatro módulos | 67,176–76,769 s |
| Agregador do valor exato dos semiprimos | 59,530 s |
| Linhas de crivo para primalidade do corte final | 114,419 s |
| Primalidade e lacuna no corte final | 64,994 s |
