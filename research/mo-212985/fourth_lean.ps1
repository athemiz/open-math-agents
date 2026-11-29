param(
    [Parameter(Mandatory=$true)][string[]]$Modules,
    [ValidateRange(1,6)][int]$Workers = 1,
    [string]$Plan = (Join-Path $PSScriptRoot 'lean-after-fourth'),
    [string]$Lean = (Join-Path $PSScriptRoot 'lean-4.33.1-windows/bin/lean.exe'),
    [string]$Mathlib = (Join-Path $PSScriptRoot 'mathlib'),
    [string[]]$ModulePath = @()
)

$ErrorActionPreference = 'Stop'
$plan = (Resolve-Path -LiteralPath $Plan).Path
$lean = (Get-Command -CommandType Application $Lean -ErrorAction Stop).Source
$mathlib = (Resolve-Path -LiteralPath $Mathlib).Path
$libraries = @((Resolve-Path -LiteralPath (Join-Path $mathlib '.lake/build/lib/lean')).Path)
$libraries += @(Get-ChildItem (Join-Path $mathlib '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
$extra = @(foreach ($directory in $ModulePath) { (Resolve-Path -LiteralPath $directory).Path })
$local = @(foreach ($directory in @('lean-ate-2a26', 'lean-lower-factors', 'lean-after-first')) {
    $path = Join-Path $PSScriptRoot $directory
    if (Test-Path -LiteralPath $path -PathType Container) { (Resolve-Path -LiteralPath $path).Path }
})
$searchPath = ($libraries + @($plan, $PSScriptRoot) + $extra + $local) -join [IO.Path]::PathSeparator

$results = $Modules | ForEach-Object -Parallel {
    $module = $_
    $object = Join-Path $using:plan ($module + '.olean')
    $source = Join-Path $using:plan ($module + '.lean')
    $log = Join-Path $using:plan ($module + '.log')
    $timer = [Diagnostics.Stopwatch]::StartNew()
    $env:LEAN_PATH = $using:searchPath
    & $using:lean '-j' '1' '-s' '65536' "--root=$using:plan" '-o' $object $source *>&1 |
        Tee-Object -FilePath $log | ForEach-Object { Write-Host $_ }
    $code = $LASTEXITCODE
    ("{0} {1:F3} seconds exit {2}" -f $module, $timer.Elapsed.TotalSeconds, $code) |
        Tee-Object -FilePath $log -Append | ForEach-Object { Write-Host $_ }
    [pscustomobject]@{Module=$module; Code=$code}
} -ThrottleLimit $Workers
if (@($results).Count -ne @($Modules).Count -or @($results | Where-Object Code -ne 0).Count -ne 0) {
    throw 'One or more Lean modules failed to compile.'
}
