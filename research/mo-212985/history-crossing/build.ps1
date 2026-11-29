param([string[]]$Modules = @('HistoryClass','HistoryPrimeGrowth','HistoryPrimeGrowthAudit','PrimeHistoryData',
    'PrimeHistoryCriterion','PrimeHistoryAllLarge','PrimeHistoryReduction','AuditPrimeHistory','SixthHistoryWitnesses'))

$ErrorActionPreference = 'Stop'
$work = Split-Path $PSScriptRoot
$math = Join-Path $work 'mathlib'
$paths = @((Join-Path $math '.lake/build/lib/lean'))
$paths += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
foreach ($name in 'history-crossing','history-class','history-growth','local-prime-masses','upper-sixth','fifth-boundary','lower-fifth','upper-fifth','fourth-boundary','lean-after-fourth','fourth-fast-oracle',
    'lower-fourth','lean-after-third','lean-after-second','lean-after-first','lean-lower-factors','lean-ate-2a26',
    'legendre244_third_endpoint','aggregate234_first_endpoint','aggregate240_second_endpoint') {
    $paths += Join-Path $work $name
}
$env:LEAN_PATH = ($paths + $work) -join [IO.Path]::PathSeparator
$lean = Join-Path $work 'lean-4.33.1-windows/bin/lean.exe'
foreach ($module in $Modules) {
    $study = switch ($module) {
        'HistoryClass' { Join-Path $work 'history-class' }
        'HistoryPrimeGrowth' { Join-Path $work 'history-growth' }
        'HistoryPrimeGrowthAudit' { Join-Path $work 'history-growth' }
        default { $PSScriptRoot }
    }
    $source = Join-Path $study "$module.lean"
    $object = Join-Path $study "$module.olean"
    $log = Join-Path $study "$module.log"
    & $lean -j 1 "--root=$study" -o $object $source *> $log
    $code = $LASTEXITCODE
    Get-Content -LiteralPath $log
    if ($code -ne 0) { exit $code }
}
