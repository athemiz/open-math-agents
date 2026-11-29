# Crivo ponderado executável por quocientes

`CrivoExecutavelDosQuocientes` implementa a recorrência de `SomaCrivoLegendre` sobre uma árvore binária persistente. Para `r = ⌊√n⌋`, as `2r` posições válidas guardam primeiro `⌊n/d⌋` para `1 ≤ d ≤ r`, em ordem decrescente, e depois `r, …, 1`. A possível repetição de `r` ocupa dois endereços válidos. `address` localiza uma chave com um número fixo de operações aritméticas. A árvore lê ou substitui uma posição em profundidade logarítmica.

`legendre244_correct` verifica a leitura após construção e escrita, a inversão do endereço e a monotonicidade das chaves. Durante cada nível primo a invariante separa as posições atualizadas das restantes. A chave `v/p` é menor que `v`, então seu valor ainda é o do nível anterior. A primeira chave abaixo de `p²` permite encerrar a passada, e a diferença entre as duas posições pequenas `p` e `p−1` identifica o próximo nível primo. O teorema `primeSum_correct` identifica o resultado com `∑ p ∈ n.primesLE, p` para todo `n : ℕ`.

## Cálculos no kernel

`legendre244_eval` usa termos `Eq.refl` verificados pelo núcleo para os quatro cálculos. `legendre244_anchors` transporta os resultados para `Progress.primes`. A prova geral e o transporte usam `propext`, `Classical.choice` e `Quot.sound`. As quatro igualdades de execução são livres de axiomas.

| Corte | Soma certificada | Tempo de redução |
| ---: | ---: | ---: |
| 1.000 | 76.127 | 0,423 s |
| 10.000 | 5.736.396 | 3,084 s |
| 100.000 | 454.396.537 | 18,815 s |
| 1.000.000 | 37.550.402.023 | 146,824 s |

A compilação de `legendre244_correct` levou 14,691 s. A ligação a `Progress.primes` levou 38,621 s. O runtime Lean, Deléglise–Rivat, Lagarias–Miller–Odlyzko e o verificador Python concordaram nos dois cortes maiores.

| Corte | Soma observada na execução | Tempo no runtime Lean |
| ---: | ---: | ---: |
| 372.208.230 | 3.603.538.803.839.620 | 21,709 s |
| 372.208.231 | 3.603.539.176.047.851 | 23,184 s |

Cada corte tem 38.584 chaves e 1.543.504 atualizações em 2.187 níveis primos. Extrapolar o custo por atualização do último cálculo da tabela no núcleo dá cerca de 2,55 horas por corte, assumindo custo unitário constante. O aumento medido desse custo com a profundidade da árvore pode alongar o tempo. A certificação independente das duas somas por máscaras segmentadas levou 692,553 s no mesmo ambiente. [Certificação segmentada](legendre244_segments.md)

## Reprodução

Na raiz do espaço de trabalho, com `SomaCrivoLegendre` e `PotenciasPrimasNaJanela` já compilados, use PowerShell 7 e Lean 4.33.1.

```powershell
$root = (Resolve-Path work).Path
$math = Join-Path $root 'mathlib'
$libs = @((Join-Path $math '.lake/build/lib/lean'))
$libs += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
$env:LEAN_PATH = ($libs + @($root)) -join [IO.Path]::PathSeparator
$lean = Join-Path $root 'lean-4.33.1-windows/bin/lean.exe'
foreach ($module in @('CrivoExecutavelDosQuocientes','legendre244_correct','legendre244_eval','legendre244_anchors')) {
    & $lean -j 1 -s 65536 "--root=$root" -o (Join-Path $root "$module.olean") (Join-Path $root "$module.lean")
    if ($LASTEXITCODE -ne 0) { throw "Falhou: $module" }
}
& $lean -j 1 --run (Join-Path $root 'legendre244_run.lean') 1000000 372208230 372208231
```
