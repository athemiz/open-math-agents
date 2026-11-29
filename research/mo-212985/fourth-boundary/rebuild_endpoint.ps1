param([switch] $WithPrerequisites)
$ErrorActionPreference = 'Stop'
$workFolder = Split-Path $PSScriptRoot
$run = Join-Path $PSScriptRoot 'build_named_pieces.ps1'
$fastRun = Join-Path $workFolder 'fourth-fast-oracle/build.ps1'
if ($WithPrerequisites) {
    & $run -Modules DescidaLegendrePorPrimos,PequenaTabelaDePrimos,DadosPequenosDoQuarto
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    foreach ($name in 'FastFourthPage','FastFourthKernel','FastFourthRead') {
        & $fastRun -Module $name
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }
}
& $fastRun -Module FastRoughWheel
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
$setup = @('ListasDoQuarto','AvancarNivelDoQuarto')
$setup += @((0..8) | ForEach-Object { 'NiveisDoQuarto{0:D2}' -f $_ })
$setup += @('IndicesPrimosDoQuarto','PaginasRoteadasDoQuarto','OraculoRoteadoDoQuarto',
            'OraculoCertificadoDoQuarto','QuartoNiveisDiretos','CorrecaoDosNiveisDiretos',
            'PassosNumericosDoQuarto')
& $run -Modules $setup
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
$batches = @((0..7) | ForEach-Object { 'ParcelasDiretasDoQuarto{0:D2}' -f $_ })
& $run -Modules $batches
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
& $run -Modules SomaNumericaDiretaDoQuarto,SomaCrivadaDoQuarto,SaltoDoQuartoPorMeissel,SaltoPrimoDoQuarto,AuditarSaltoDoQuarto
exit $LASTEXITCODE
