param([string[]]$Modules = @('LogPrimeMass','PrimeJumpScales','LowerPairSpacing','GenuinePairSpacing',
    'PrimeJumpAtLowerPair','GenuineJumpSpacing','LowerPairReduction','SixthUpperTriangles','AuditLowerPairSpacing'))

$ErrorActionPreference = 'Stop'
$work = Split-Path $PSScriptRoot
$math = Join-Path $work 'mathlib'
$paths = @($PSScriptRoot, (Join-Path $math '.lake/build/lib/lean'))
$paths += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
foreach ($dir in 'upper-sixth','lower-sixth-endpoint','fifth-boundary','lower-fifth','upper-fifth','fourth-boundary','fourth-fast-oracle','lower-fourth',
    'lean-after-fourth','lean-after-third','lean-after-second','lean-after-first',
    'lean-lower-factors','lean-ate-2a26','legendre244_third_endpoint','aggregate234_first_endpoint','aggregate240_second_endpoint') {
    $paths += Join-Path $work $dir
}
$env:LEAN_PATH = ($paths + $work) -join [IO.Path]::PathSeparator
$lean = Join-Path $work 'lean-4.33.1-windows/bin/lean.exe'
foreach ($module in $Modules) {
    $source = Join-Path $PSScriptRoot "$module.lean"
    $object = Join-Path $PSScriptRoot "$module.olean"
    $log = Join-Path $PSScriptRoot "$module.log"
    & $lean -j 1 "--root=$PSScriptRoot" -o $object $source *> $log
    $code = $LASTEXITCODE
    Get-Content -LiteralPath $log
    if ($code -ne 0) { exit $code }
}
