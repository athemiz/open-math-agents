param([string]$PrimeRoot, [string]$LeanRoot)
$ErrorActionPreference = 'Stop'
$work = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
$native = if ($PrimeRoot) { $PrimeRoot } else { Join-Path $work 'msys-crivo/ucrt64' }
$lean = if ($LeanRoot) { $LeanRoot } else { Join-Path $work 'lean-4.33.1-windows' }
$source = Join-Path $PSScriptRoot 'scan.c'
$destination = Join-Path $PSScriptRoot 'scan.dll'

& "$lean/bin/clang.exe" -O3 -march=native -Wall -Wextra -Wpedantic -Werror -ffreestanding -shared -nostdlib '-Wl,--entry,scan_dll_entry' -isystem "$lean/include/clang" "-I$native/include" $source "$native/lib/libprimesieve.dll.a" -o $destination
if ($LASTEXITCODE -ne 0) {
    throw "Could not build the ray scanner (exit $LASTEXITCODE)."
}
