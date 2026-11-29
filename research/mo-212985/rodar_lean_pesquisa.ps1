param([string]$Source, [int]$Jobs=2, [switch]$Object)
$ErrorActionPreference = 'Stop'
$researchRoot = Split-Path $PSScriptRoot
$sourcePath = (Resolve-Path -LiteralPath (Join-Path $researchRoot $Source)).Path
$leanRoot = Split-Path $sourcePath
$mathRoot = Join-Path $PSScriptRoot 'mathlib'
$libraries = @((Resolve-Path (Join-Path $mathRoot '.lake/build/lib/lean')).Path)
$libraries += @(Get-ChildItem (Join-Path $mathRoot '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
$env:LEAN_PATH = ($libraries + @($PSScriptRoot)) -join ';'
$leanArgs = @('-j', $Jobs, "--root=$leanRoot")
if ($Object) {
    $olean = [IO.Path]::GetFileNameWithoutExtension($sourcePath) + '.olean'
    $leanArgs += @('-o', (Join-Path $PSScriptRoot $olean))
}
$timer = [Diagnostics.Stopwatch]::StartNew()
& (Join-Path $PSScriptRoot 'lean-4.33.1-windows/bin/lean.exe') @leanArgs $sourcePath
$code = $LASTEXITCODE
Write-Output ("Lean " + $Source + " elapsed " + $timer.Elapsed + " exit " + $code)
exit $code
