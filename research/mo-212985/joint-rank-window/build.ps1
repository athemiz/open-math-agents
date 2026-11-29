param([string[]] $Modules = @(
    'JointRankWindowCore', 'JointRankWindowAtFifth',
    'JointRankWindowAtSixthCore', 'JointRankWindowAtSixth'
))

$ErrorActionPreference = 'Stop'
$study = $PSScriptRoot
$work = Split-Path $study
$math = Join-Path $work 'mathlib'
$libraries = @((Join-Path $math '.lake/build/lib/lean'))
$libraries += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory |
    ForEach-Object FullName)
foreach ($name in 'local-prime-masses', 'lower-sixth-endpoint', 'upper-sixth', 'fifth-boundary',
    'lower-fifth', 'upper-fifth', 'fourth-boundary', 'fourth-fast-oracle', 'lower-fourth',
    'lean-after-fourth', 'lean-after-third', 'lean-after-second', 'lean-after-first',
    'lean-lower-factors', 'lean-ate-2a26', 'legendre244_third_endpoint',
    'aggregate234_first_endpoint', 'aggregate240_second_endpoint') {
    $libraries += Join-Path $work $name
}
$env:LEAN_PATH = ($libraries + $study + $work) -join [IO.Path]::PathSeparator
$lean = Join-Path $work 'lean-4.33.1-windows/bin/lean.exe'
foreach ($module in $Modules) {
    $source = Join-Path $study "$module.lean"
    $object = Join-Path $study "$module.olean"
    $log = Join-Path $study "$module.log"
    $timer = [Diagnostics.Stopwatch]::StartNew()
    & $lean '-j' '1' "--root=$study" '-o' $object $source *> $log
    $code = $LASTEXITCODE
    Get-Content -LiteralPath $log
    Write-Output "$module $([math]::Round($timer.Elapsed.TotalSeconds, 3))s exit $code"
    if ($code -ne 0) { exit $code }
}
