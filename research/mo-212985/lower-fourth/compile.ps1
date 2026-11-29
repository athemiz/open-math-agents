param(
    [string[]]$Modules,
    [ValidateRange(1,7)][int]$Workers = 1,
    [switch]$Resume,
    [switch]$PartsOnly,
    [string]$SkipModuleName,
    [string]$PauseFile
)

$ErrorActionPreference = 'Stop'
$work = Split-Path $PSScriptRoot
$leanExe = (Resolve-Path -LiteralPath (Join-Path $work 'lean-4.33.1-windows/bin/lean.exe')).Path
$mathlib = Join-Path $work 'mathlib'
$libraries = @((Resolve-Path (Join-Path $mathlib '.lake/build/lib/lean')).Path)
$libraries += @(Get-ChildItem (Join-Path $mathlib '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
$libraries += @($PSScriptRoot, $work)
$libraries += @('lean-after-third','legendre244_third_endpoint','lean-after-second',
    'aggregate240_second_endpoint','lean-after-first','aggregate234_first_endpoint',
    'lean-lower-factors','lean-ate-2a26') | ForEach-Object {
    (Resolve-Path -LiteralPath (Join-Path $work $_)).Path
}
$env:LEAN_PATH = $libraries -join [IO.Path]::PathSeparator

function Compile-One([string]$Module, [string]$Root, [string]$Lean, [bool]$SkipDone) {
    $source = Join-Path $Root ($Module + '.lean')
    $object = Join-Path $Root ($Module + '.olean')
    $log = Join-Path $Root ($Module + '.log')
    $stamp = Get-FileHash -LiteralPath $source -Algorithm SHA256
    if ($SkipDone -and (Test-Path -LiteralPath $object) -and (Test-Path -LiteralPath $log) -and
        (Select-String -LiteralPath $log -Pattern ("sha256=" + $stamp.Hash + " exit=0") -SimpleMatch -Quiet)) {
        return $true
    }
    for ($attempt = 1; $attempt -le 2; $attempt++) {
        $timer = [Diagnostics.Stopwatch]::StartNew()
        $attemptLog = if ($attempt -eq 1) { $log } else { Join-Path $Root ($Module + '.retry.log') }
        & $Lean '-j' '1' "--root=$Root" '-o' $object $source 2>&1 |
            Tee-Object -FilePath $attemptLog | Write-Host
        $code = $LASTEXITCODE
        $summary = "{0} attempt={1} elapsed={2:F3}s sha256={3} exit={4}" -f $Module, $attempt, $timer.Elapsed.TotalSeconds, $stamp.Hash, $code
        Add-Content -LiteralPath $attemptLog -Value $summary
        Write-Host $summary
        if ($code -eq 0) {
            if ($attempt -eq 2) { Add-Content -LiteralPath $log -Value $summary }
            return $true
        }
    }
    return $false
}

if ($Modules) {
    foreach ($Module in $Modules) {
        if ($PauseFile -and (Test-Path -LiteralPath $PauseFile)) {
            Write-Host "Paused before starting $Module"
            exit
        }
        if (-not (Compile-One $Module $PSScriptRoot $leanExe ([bool]$Resume))) { throw "Compile failed: $Module" }
    }
    exit
}

$manifest = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'manifest.json') -Raw | ConvertFrom-Json
$rowSource = Join-Path $PSScriptRoot 'TabelaDoQuartoLimiteInferior.lean'
if ((Get-FileHash $rowSource).Hash -ne $manifest.rows_sha256) { throw 'Rows source hash mismatch' }
if (-not (Compile-One 'TabelaDoQuartoLimiteInferior' $PSScriptRoot $leanExe ([bool]$Resume))) {
    throw 'Rows failed'
}

$items = (@($manifest.post.parts) + @($manifest.pre.parts)) |
    Where-Object { $_.module -ne $SkipModuleName }
foreach ($item in $items) {
    $source = Join-Path $PSScriptRoot ($item.module + '.lean')
    if ((Get-FileHash $source).Hash -ne $item.sha256) { throw "Source hash mismatch: $source" }
}
if ($Workers -eq 1) {
    foreach ($item in $items) {
        if (-not (Compile-One $item.module $PSScriptRoot $leanExe ([bool]$Resume))) {
            throw "Compile failed: $($item.module)"
        }
    }
} else {
    $compile = ${function:Compile-One}.ToString()
    $planPath = $PSScriptRoot
    $continueFromLog = [bool]$Resume
    $results = $items | ForEach-Object -Parallel {
        $ErrorActionPreference = 'Stop'
        $func = [scriptblock]::Create($using:compile)
        $success = & $func $_.module $using:planPath $using:leanExe $using:continueFromLog
        [pscustomobject]@{Module=$_.module; Success=$success}
    } -ThrottleLimit $Workers
    if ($results.Count -ne $items.Count -or ($results | Where-Object { -not $_.Success })) {
        $results | Where-Object { -not $_.Success } | Write-Host
        throw 'One or more parts failed'
    }
}
if (-not $PartsOnly) {
    $finalSource = Join-Path $PSScriptRoot 'LimiteInferiorQuartoEncontro.lean'
    if ((Get-FileHash $finalSource).Hash -ne $manifest.final_sha256) { throw 'Final source hash mismatch' }
    foreach ($Module in @('AncorasDoQuartoLimiteInferior','LimiteInferiorQuartoEncontro','AuditarLimiteInferiorQuarto')) {
        if (-not (Compile-One $Module $PSScriptRoot $leanExe ([bool]$Resume))) { throw "Compile failed: $Module" }
    }
}
