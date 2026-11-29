param(
    [string]$Mathlib = (Join-Path $PSScriptRoot '../mathlib'),
    [string]$Lean = (Join-Path $PSScriptRoot '../lean-4.33.1-windows/bin/lean.exe')
)

$ErrorActionPreference = 'Stop'
$mathlibRoot = (Resolve-Path -LiteralPath $Mathlib).Path
$leanExe = (Resolve-Path -LiteralPath $Lean).Path
$libraries = @((Join-Path $mathlibRoot '.lake/build/lib/lean'))
$libraries += @(Get-ChildItem -Path (Join-Path $mathlibRoot '.lake/packages/*/.lake/build/lib/lean') -Directory |
    ForEach-Object FullName)
$oldLeanPath = $env:LEAN_PATH
$env:LEAN_PATH = $libraries -join [IO.Path]::PathSeparator
try {
    & $leanExe -j1 "--root=$PSScriptRoot" (Join-Path $PSScriptRoot 'SidonModel.lean') 2>&1 |
        Tee-Object -FilePath (Join-Path $PSScriptRoot 'SidonModel.log')
    exit $LASTEXITCODE
} finally {
    $env:LEAN_PATH = $oldLeanPath
}
