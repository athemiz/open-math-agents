param([Parameter(Mandatory=$true)][string[]] $Modules)
$ErrorActionPreference = 'Stop'
$builder = Join-Path (Split-Path $PSScriptRoot) 'build_fourth_boundary.ps1'
foreach ($name in $Modules) {
  $log = Join-Path $PSScriptRoot "$name.log"
  $timer = [Diagnostics.Stopwatch]::StartNew()
  & $builder -Module $name *> $log
  $code = $LASTEXITCODE
  if ($code -ne 0) {
    Get-Content -LiteralPath $log -Tail 30
    exit $code
  }
  Write-Output "$name $([math]::Round($timer.Elapsed.TotalSeconds,1))s"
}
