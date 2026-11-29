# Segmentos certificados até o terceiro salto primo

A prova reaproveita `aggregate_second_endpoint`, que fixa `P(245.648.639) = 1.604.393.495.162.324`. A extensão cobre 126.559.592 posições em 483 blocos, com largura nominal 262.144 e raio de crivo 19.300. O contexto completo do último bloco termina antes de 19.301².

O gerador confere todas as fronteiras com Deléglise–Rivat e Lagarias–Miller–Odlyzko, e recompõe cada diferença pelo crivo segmentado de Eratóstenes. Lean verifica as diferenças independentemente com a máscara de compostos de `SomaDaMascaraPrima`. A tabela estendida `Legendre244ThirdRows` usa a mesma prova de divisão por primos pequenos empregada em `TabelaParaSomasAgregadas`. Cada uma das sete partes aceita apenas sua soma inicial como hipótese, e `Legendre244ThirdEndpoint` faz a composição a partir da âncora já provada.

`Legendre244ThirdBracket` certifica que 372.208.231 é primo e recupera a soma anterior pelo salto de uma posição. O bracket desejado é

```text
P(372.208.230) = 3.603.538.803.839.620
P(372.208.231) = 3.603.539.176.047.851
```

`Legendre244ThirdCertifiedInterval` liga o bracket a `certified_to_third_lower`. Sua conclusão é a unicidade de 28 até **3.603.539.176.047.850**, inclusive. A declaração `OMA.S_mo_212985.LowerFactors.Range.AfterThird.third_skipped` exclui 3.603.538.956.517.305 das somas de primos.

## Reprodução

Na raiz do espaço de trabalho, com as dependências anteriores compiladas, execute em PowerShell 7. Os caminhos do compilador e de Mathlib podem ser configurados por `-Lean` e `-Mathlib`.

```powershell
uv --no-cache run --offline python work/legendre244_segments.py work/legendre244_third_endpoint --primesum work/primesum-1.8/primesum.exe
& work/legendre244_compile_segments.ps1 -Workers 3 *>&1 | Tee-Object -FilePath work/legendre244_third_endpoint/build.log
$root = (Resolve-Path work).Path
$plan = Join-Path $root 'legendre244_third_endpoint'
$lean = Join-Path $root 'lean-4.33.1-windows/bin/lean.exe'
$extra = @('lean-lower-factors', 'lean-after-first', 'lean-after-second') | ForEach-Object { Join-Path $root $_ }
$env:LEAN_PATH = (@($extra) + @($env:LEAN_PATH)) -join [IO.Path]::PathSeparator
$timer = [Diagnostics.Stopwatch]::StartNew()
$module = 'Legendre244ThirdCertifiedInterval'
& $lean -j 1 "--root=$plan" -o (Join-Path $plan "$module.olean") (Join-Path $plan "$module.lean") *>&1 |
    Tee-Object -FilePath (Join-Path $plan 'gap.log')
$code = $LASTEXITCODE
"{0} {1:F3} seconds exit {2}" -f $module, $timer.Elapsed.TotalSeconds, $code |
    Tee-Object -FilePath (Join-Path $plan 'gap.log') -Append
if ($code -ne 0) { throw "Falhou: $module" }
uv --no-cache run --offline python work/legendre244_verify_segments.py work/legendre244_third_endpoint
```

O manifesto registra fronteiras e hashes SHA-256 das fontes geradas. O registro da compilação inclui hashes dos objetos, tempos e auditoria dos axiomas declarados. As igualdades que verificam as máscaras passam pela conversão do núcleo.

A execução com três workers levou 613,225 s para a tabela e as sete partes, incluindo 66,409 s para a tabela e 53,726 s para a parte que contém os quatro últimos blocos. A composição e a verificação do bracket levaram 38,423 s e 40,903 s, respectivamente. O tempo total da certificação do bracket foi 692,553 s. A ligação com o intervalo oficial levou mais 38,558 s. A auditoria confirmou 11 módulos compilados e 18 consultas, todas restritas a `propext`, `Classical.choice` e `Quot.sound`.
