param([Parameter(Mandatory=$true)][string]$Module)
$ErrorActionPreference = 'Stop'
$study = $PSScriptRoot
$work = Split-Path $study
$math = Join-Path $work 'mathlib'
$libraries = @((Join-Path $math '.lake/build/lib/lean'),$study)
$libraries += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
foreach ($folder in 'fourth-boundary','lower-fourth','lean-after-fourth',
         'lean-after-third','lean-after-second','lean-after-first','lean-lower-factors',
         'lean-ate-2a26','legendre244_third_endpoint','aggregate234_first_endpoint','aggregate240_second_endpoint') {
    $libraries += Join-Path $work $folder
}
$env:LEAN_PATH = ($libraries + $work) -join [IO.Path]::PathSeparator
$timer = [Diagnostics.Stopwatch]::StartNew()
& (Join-Path $work 'lean-4.33.1-windows/bin/lean.exe') -j 1 -s 65536 "--root=$study" -o (Join-Path $study "$Module.olean") (Join-Path $study "$Module.lean")
$code = $LASTEXITCODE
Write-Output "$Module elapsed $($timer.Elapsed) exit $code"
exit $code
