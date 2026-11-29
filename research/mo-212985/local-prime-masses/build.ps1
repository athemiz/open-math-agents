param([string[]] $Modules = @('LocalPrimeMassRows', 'LocalPrimeMasses'))

$ErrorActionPreference = 'Stop'
$study = $PSScriptRoot
$work = Split-Path $study
$math = Join-Path $work 'mathlib'
$libraries = @((Join-Path $math '.lake/build/lib/lean'))
$libraries += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory |
    ForEach-Object FullName)
$paths = @($study)
foreach ($name in 'upper-sixth', 'fifth-boundary', 'upper-fifth', 'lower-fifth', 'fourth-boundary',
    'fourth-fast-oracle', 'lean-after-fourth', 'lower-fourth', 'lean-after-third', 'lean-after-second',
    'lean-after-first', 'lean-lower-factors',
    'lean-ate-2a26', 'legendre244_third_endpoint', 'aggregate234_first_endpoint', 'aggregate240_second_endpoint') {
    $path = Join-Path $work $name
    if (Test-Path -LiteralPath $path) { $paths += $path }
}
$env:LEAN_PATH = ($libraries + $paths + $work) -join [IO.Path]::PathSeparator
$lean = Join-Path $work 'lean-4.33.1-windows/bin/lean.exe'
foreach ($name in $Modules) {
    $source = Join-Path $study "$name.lean"
    $object = Join-Path $study "$name.olean"
    $log = Join-Path $study "$name.log"
    $timer = [Diagnostics.Stopwatch]::StartNew()
    & $lean '-j' '1' "--root=$study" '-o' $object $source *> $log
    $code = $LASTEXITCODE
    Get-Content -LiteralPath $log
    Write-Output "$name $([math]::Round($timer.Elapsed.TotalSeconds, 2))s exit $code"
    if ($code -ne 0) { exit $code }
}
