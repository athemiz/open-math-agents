param([Parameter(Mandatory=$true)][string]$Module)
$ErrorActionPreference = 'Stop'
$study = Join-Path $PSScriptRoot 'fourth-boundary'
$math = Join-Path $PSScriptRoot 'mathlib'
$libraries = @((Join-Path $math '.lake/build/lib/lean'))
$libraries += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
foreach ($folder in 'fourth-boundary','fourth-fast-oracle','lower-fourth','lean-after-fourth',
         'lean-after-third','lean-after-second','lean-after-first','lean-lower-factors',
         'lean-ate-2a26','legendre244_third_endpoint','aggregate234_first_endpoint','aggregate240_second_endpoint') {
    $libraries += Join-Path $PSScriptRoot $folder
}
$env:LEAN_PATH = ($libraries + $PSScriptRoot) -join [IO.Path]::PathSeparator
& (Join-Path $PSScriptRoot 'lean-4.33.1-windows/bin/lean.exe') -j 1 "--root=$study" -o (Join-Path $study "$Module.olean") (Join-Path $study "$Module.lean")
exit $LASTEXITCODE
