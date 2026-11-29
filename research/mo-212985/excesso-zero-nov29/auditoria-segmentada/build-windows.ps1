$ErrorActionPreference = 'Stop'
$auditFolder = $PSScriptRoot
$primeRoot = (Resolve-Path (Join-Path $auditFolder '../../msys-crivo/ucrt64')).Path
$bundledCompiler = Join-Path $primeRoot 'bin/cc.exe'
$leanCompiler = Join-Path $auditFolder '../../lean-4.33.1-windows/bin/clang.exe'
$compiler = if (Test-Path -LiteralPath $bundledCompiler) { $bundledCompiler } else { $leanCompiler }
$importLibrary = Join-Path $primeRoot 'lib/libprimesieve.dll.a'
$include = Join-Path $primeRoot 'include'
$output = Join-Path $auditFolder 'scan.dll'
$flags = @('-O3', '-march=native', '-Wall', '-Wextra', '-Wpedantic', '-Werror', '-ffreestanding', '-shared', '-nostdlib', '-Wl,--entry,scan_dll_entry')
if ($compiler -eq $leanCompiler) {
    $flags += '-isystem', (Join-Path $auditFolder '../../lean-4.33.1-windows/include/clang')
}

& $compiler @flags "-I$include" (Join-Path $auditFolder 'scan.c') $importLibrary -o $output
if ($LASTEXITCODE -ne 0) { throw 'Could not compile the segment scanner.' }
