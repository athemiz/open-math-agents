param(
    [Parameter(Mandatory = $true)][string[]] $Modules
)
$ErrorActionPreference = 'Stop'
$study = $PSScriptRoot
$work = Split-Path $study
$math = Join-Path $work 'mathlib'
$lib = @((Join-Path $math '.lake/build/lib/lean'))
$lib += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
foreach ($name in 'fifth-boundary', 'lower-fifth', 'upper-fifth', 'fourth-boundary', 'fourth-fast-oracle',
    'lower-fourth', 'lean-after-fourth', 'lean-after-third', 'lean-after-second', 'lean-after-first',
    'lean-lower-factors', 'lean-ate-2a26', 'legendre244_third_endpoint',
    'aggregate234_first_endpoint', 'aggregate240_second_endpoint') {
    $lib += Join-Path $work $name
}
$env:LEAN_PATH = ($lib + $work) -join [IO.Path]::PathSeparator
$lean = Join-Path $work 'lean-4.33.1-windows/bin/lean.exe'
foreach ($module in $Modules) {
    $source = Join-Path $study "$module.lean"
    $object = Join-Path $study "$module.olean"
    $log = Join-Path $study "$module.log"
    & $lean '-j' '1' "--root=$study" '-o' $object $source *> $log
    $code = $LASTEXITCODE
    Get-Content -LiteralPath $log
    if ($code -ne 0) { exit $code }
}
