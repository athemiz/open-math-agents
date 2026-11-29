param(
    [ValidateSet('FourRanksTheta', 'FourRanksCount', 'FourToOne')]
    [string]$Only,
    [string]$DependencyRoot = (Join-Path $PSScriptRoot '../..'),
    [string]$OutputDirectory = $PSScriptRoot,
    [string]$Lean,
    [string]$Mathlib,
    [string]$RankObjects,
    [string]$CertificateObjects
)

$ErrorActionPreference = 'Stop'
$workRoot = (Resolve-Path -LiteralPath $DependencyRoot).Path
if (!$Lean) {
    if ($env:OS -eq 'Windows_NT') {
        $Lean = Join-Path $workRoot 'lean-4.33.1-windows/bin/lean.exe'
    } else {
        $Lean = 'lean'
    }
}
if (!$Mathlib) { $Mathlib = Join-Path $workRoot 'mathlib' }
if (!$RankObjects) { $RankObjects = Join-Path $workRoot 'objetos-ranks-288' }
if (!$CertificateObjects) { $CertificateObjects = Join-Path $workRoot 'excesso-zero-nov29/lean' }
$Mathlib = (Resolve-Path -LiteralPath $Mathlib).Path
New-Item -ItemType Directory -Force -Path $OutputDirectory | Out-Null
$OutputDirectory = (Resolve-Path -LiteralPath $OutputDirectory).Path

$dependencies = @(
    'sixth-boundary', 'lower-sixth-range', 'lower-block-kernel', 'local-prime-masses',
    'lower-sixth-endpoint', 'upper-sixth', 'fifth-boundary', 'lower-fifth', 'upper-fifth',
    'fourth-boundary', 'fourth-fast-oracle', 'lower-fourth', 'lean-after-fourth',
    'lean-after-third', 'lean-after-second', 'lean-after-first', 'lean-lower-factors',
    'lean-ate-2a26', 'legendre244_third_endpoint', 'aggregate234_first_endpoint',
    'aggregate240_second_endpoint'
)
$libraries = @((Join-Path $Mathlib '.lake/build/lib/lean'))
$libraries += @(Get-ChildItem (Join-Path $Mathlib '.lake/packages/*/.lake/build/lib/lean') -Directory |
    ForEach-Object FullName)
$libraries += @($OutputDirectory, $RankObjects, $CertificateObjects)
$libraries += @($dependencies | ForEach-Object { Join-Path $workRoot $_ })
$libraries += $workRoot
$env:LEAN_PATH = $libraries -join [IO.Path]::PathSeparator

$modules = @('FourRanksTheta', 'FourRanksCount', 'FourToOne')
if ($Only) { $modules = @($Only) }
foreach ($module in $modules) {
    $source = Join-Path $PSScriptRoot "$module.lean"
    $object = Join-Path $OutputDirectory "$module.olean"
    & $Lean -j 2 "--root=$PSScriptRoot" -o $object $source
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
