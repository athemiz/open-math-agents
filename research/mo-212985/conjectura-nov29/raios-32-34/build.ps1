param(
    [Parameter(Mandatory)][string]$ResearchRoot,
    [Parameter(Mandatory)][string]$PrimeRoot,
    [Parameter(Mandatory)][string]$LeanRoot
)

$ErrorActionPreference = 'Stop'
$research = (Resolve-Path -LiteralPath $ResearchRoot).Path
$prime = (Resolve-Path -LiteralPath $PrimeRoot).Path
$lean = (Resolve-Path -LiteralPath $LeanRoot).Path
$compiler = Join-Path $lean 'bin/clang.exe'
$flags = @('-O3', '-march=native', '-Wall', '-Wextra', '-Wpedantic', '-Werror', '-ffreestanding',
    '-shared', '-nostdlib', '-Wl,--entry,scan_dll_entry', '-isystem', (Join-Path $lean 'include/clang'),
    "-I$prime/include")
$importLibrary = Join-Path $prime 'lib/libprimesieve.dll.a'

& $compiler @flags (Join-Path $PSScriptRoot 'scan_ray.c') $importLibrary -o (Join-Path $PSScriptRoot 'scan_ray.dll')
if ($LASTEXITCODE -ne 0) { throw 'Could not compile the ray scanner.' }
& $compiler @flags (Join-Path $research 'distancias_em_lacunas.c') (Join-Path $PSScriptRoot 'gap_entry.c') `
    $importLibrary -o (Join-Path $PSScriptRoot 'gap_scan.dll')
if ($LASTEXITCODE -ne 0) { throw 'Could not compile the gap scanner.' }
