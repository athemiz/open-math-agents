param(
    [Parameter(Mandatory)][string]$ResearchRoot,
    [Parameter(Mandatory)][string]$PrimeRoot,
    [Parameter(Mandatory)][string]$LeanRoot,
    [string]$OutputDirectory = $PSScriptRoot
)

$ErrorActionPreference = 'Stop'
$research = (Resolve-Path -LiteralPath $ResearchRoot).Path
$prime = (Resolve-Path -LiteralPath $PrimeRoot).Path
$lean = (Resolve-Path -LiteralPath $LeanRoot).Path
$outputDir = (Resolve-Path -LiteralPath $OutputDirectory).Path
$rankBuild = Join-Path $PSScriptRoot '../contraexemplo/build.ps1'

& $rankBuild -ResearchRoot $research -PrimeRoot $prime -LeanRoot $lean -OutputDirectory $outputDir

$compiler = Join-Path $lean 'bin/clang.exe'
$headers = Join-Path $lean 'include/clang'
$importLibrary = Join-Path $prime 'lib/libprimesieve.dll.a'
$entry = Join-Path $PSScriptRoot 'gap_dll_entry.c'
$gapSource = Join-Path $research 'distancias_em_lacunas.c'
$gapLibrary = Join-Path $outputDir 'prime-gaps.dll'

& $compiler -O3 -march=native -Wall -Wextra -Werror -ffreestanding `
    -shared -nostdlib '-Wl,--entry,gap_dll_entry' -isystem $headers `
    "-I$prime/include" $entry $gapSource $importLibrary -o $gapLibrary
if ($LASTEXITCODE -ne 0) { throw 'Could not compile the prime-gap scanner.' }
