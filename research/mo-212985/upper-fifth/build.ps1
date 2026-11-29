param([Parameter(Mandatory=$true)][string[]]$Modules)
$ErrorActionPreference = 'Stop'
$work = Split-Path $PSScriptRoot
$math = Join-Path $work 'mathlib'
$paths = @((Join-Path $math '.lake/build/lib/lean'))
$paths += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
$paths += $PSScriptRoot
foreach ($name in 'fourth-boundary','fourth-fast-oracle','lean-after-fourth','lower-fourth',
                 'lean-after-third','lean-after-second','lean-after-first','lean-lower-factors',
                 'lean-ate-2a26','legendre244_third_endpoint','aggregate234_first_endpoint','aggregate240_second_endpoint') {
    $paths += Join-Path $work $name
}
$env:LEAN_PATH = ($paths + $work) -join [IO.Path]::PathSeparator
$lean = Join-Path $work 'lean-4.33.1-windows/bin/lean.exe'
foreach ($name in $Modules) {
    $file = Join-Path $PSScriptRoot "$name.lean"
    $output = Join-Path $PSScriptRoot "$name.olean"
    $log = Join-Path $PSScriptRoot "$name.log"
    $timer = [Diagnostics.Stopwatch]::StartNew()
    & $lean -j 1 "--root=$PSScriptRoot" -o $output $file *> $log
    $status = $LASTEXITCODE
    if ($status -ne 0) {
        Get-Content -LiteralPath $log -Tail 80
        exit $status
    }
    Write-Output "$name $([math]::Round($timer.Elapsed.TotalSeconds,1))s"
}
