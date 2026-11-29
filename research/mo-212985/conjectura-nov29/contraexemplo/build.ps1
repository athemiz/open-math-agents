param(
    [Parameter(Mandatory)][string]$ResearchRoot,
    [Parameter(Mandatory)][string]$PrimeRoot,
    [Parameter(Mandatory)][string]$LeanRoot,
    [string]$OutputDirectory = $PSScriptRoot
)

$ErrorActionPreference = 'Stop'
$research = (Resolve-Path -LiteralPath $ResearchRoot).Path
$lean = (Resolve-Path -LiteralPath $LeanRoot).Path
$prime = (Resolve-Path -LiteralPath $PrimeRoot).Path
$source = Join-Path $PSScriptRoot 'rank_blocks.c'
$output = Join-Path $OutputDirectory 'rank_blocks.dll'
$compiler = Join-Path $lean 'bin/clang.exe'
$headers = Join-Path $lean 'include/clang'
$importLibrary = Join-Path $prime 'lib/libprimesieve.dll.a'

& $compiler -O3 -march=native -Wall -Wextra -Wpedantic -Werror -ffreestanding `
    -shared -nostdlib '-Wl,--entry,rank_dll_entry' -isystem $headers `
    "-I$research" "-I$prime/include" $source $importLibrary -o $output
if ($LASTEXITCODE -ne 0) { throw 'Could not compile the rank scanner.' }
