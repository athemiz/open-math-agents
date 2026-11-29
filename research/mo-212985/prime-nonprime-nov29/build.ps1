param([string[]]$Modules = @('OneOuterSquare', 'OneOuterSquareAudit', 'OrdinaryFormRatio'))
$ErrorActionPreference = 'Stop'
$work = Split-Path $PSScriptRoot
$math = Join-Path $work 'mathlib'
$paths = @($PSScriptRoot, (Join-Path $math '.lake/build/lib/lean'))
$paths += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
$env:LEAN_PATH = ($paths + $work) -join [IO.Path]::PathSeparator
$lean = Join-Path $work 'lean-4.33.1-windows/bin/lean.exe'
foreach ($module in $Modules) {
    $source = Join-Path $PSScriptRoot "$module.lean"
    $object = Join-Path $PSScriptRoot "$module.olean"
    $log = Join-Path $PSScriptRoot "$module.log"
    & $lean -j 1 "--root=$PSScriptRoot" -o $object $source *> $log
    $status = $LASTEXITCODE
    Get-Content -LiteralPath $log
    if ($status -ne 0) { exit $status }
}
