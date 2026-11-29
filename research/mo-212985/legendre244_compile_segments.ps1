param(
    [string]$Plan = (Join-Path $PSScriptRoot 'legendre244_third_endpoint'),
    [ValidateRange(1,3)][int]$Workers = 3,
    [string]$Lean = (Join-Path $PSScriptRoot 'lean-4.33.1-windows/bin/lean.exe'),
    [string]$Mathlib = (Join-Path $PSScriptRoot 'mathlib')
)

$ErrorActionPreference = 'Stop'
$planPath = (Resolve-Path -LiteralPath $Plan).Path
$leanExe = (Resolve-Path -LiteralPath $Lean).Path
$manifest = Get-Content -LiteralPath (Join-Path $planPath 'manifest.json') -Raw | ConvertFrom-Json
$libraries = @((Resolve-Path -LiteralPath (Join-Path $Mathlib '.lake/build/lib/lean')).Path)
$libraries += @(Get-ChildItem (Join-Path $Mathlib '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
$localLibraries = @($planPath, $PSScriptRoot)
$localLibraries += @('lean-ate-2a26','aggregate234_first_endpoint','aggregate240_second_endpoint') | ForEach-Object {
    (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot $_)).Path
}
$env:LEAN_PATH = ($libraries + $localLibraries) -join [IO.Path]::PathSeparator

function Compile-One([string]$Module) {
    $source = Join-Path $planPath ($Module + '.lean')
    $compiled = Join-Path $planPath ($Module + '.olean')
    $timer = [Diagnostics.Stopwatch]::StartNew()
    & $leanExe '-j' '1' "--root=$planPath" '-o' $compiled $source
    $code = $LASTEXITCODE
    Write-Output ("{0} {1:F3} seconds exit {2}" -f $Module, $timer.Elapsed.TotalSeconds, $code)
    if ($code -ne 0) { throw "Compilation failed for $source" }
}

$all = @($manifest.sieve_rows) + @($manifest.independent_parts) + @($manifest.linked_endpoint) + @($manifest.bracket)
foreach ($item in $all) {
    $source = Join-Path $planPath $item.source
    $actual = (Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($actual -ne $item.sha256) { throw "SHA-256 mismatch for $source" }
}

$timer = [Diagnostics.Stopwatch]::StartNew()
Compile-One $manifest.sieve_rows.module
$parts = $manifest.independent_parts | Sort-Object blocks
$results = $parts | ForEach-Object -Parallel {
    $source = Join-Path $using:planPath $_.source
    $compiled = Join-Path $using:planPath ($_.module + '.olean')
    $time = [Diagnostics.Stopwatch]::StartNew()
    & $using:leanExe '-j' '1' "--root=$using:planPath" '-o' $compiled $source | ForEach-Object { Write-Host $_ }
    $code = $LASTEXITCODE
    Write-Host ("{0} {1:F3} seconds exit {2}" -f $_.module, $time.Elapsed.TotalSeconds, $code)
    [pscustomobject]@{ Source=$source; ExitCode=$code }
} -ThrottleLimit $Workers
if (@($results).Count -ne @($parts).Count -or @($results | Where-Object ExitCode -ne 0).Count -ne 0) {
    throw 'One or more independent certificate modules failed to compile.'
}
Write-Output ("Rows and parts {0:F3} wall seconds with {1} workers" -f $timer.Elapsed.TotalSeconds, $Workers)
Compile-One $manifest.linked_endpoint.module
Compile-One $manifest.bracket.module
Write-Output ("Total {0:F3} wall seconds" -f $timer.Elapsed.TotalSeconds)
