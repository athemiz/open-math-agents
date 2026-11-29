param([string[]]$Modules = @('BlockReject','BlockAnchor','BlockWindow','BlockFactorBench'))
$ErrorActionPreference = 'Stop'
$work = Split-Path $PSScriptRoot
$math = Join-Path $work 'mathlib'
$paths = @((Join-Path $math '.lake/build/lib/lean'))
$paths += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
foreach ($dep in 'local-prime-masses','lower-sixth-endpoint','upper-fifth','fourth-boundary','fourth-fast-oracle',
    'lean-after-fourth','lower-fourth','lean-after-third','lean-after-second','lean-after-first','lean-lower-factors',
    'lean-ate-2a26','legendre244_third_endpoint','aggregate234_first_endpoint','aggregate240_second_endpoint') {
    $paths += Join-Path $work $dep
}
$env:LEAN_PATH = ($paths + $PSScriptRoot + $work) -join [IO.Path]::PathSeparator
$lean = Join-Path $work 'lean-4.33.1-windows/bin/lean.exe'
$recordPath = Join-Path $PSScriptRoot 'build_record.json'
$record = if (Test-Path -LiteralPath $recordPath) { Get-Content -Raw -LiteralPath $recordPath | ConvertFrom-Json -AsHashtable }
    else { [ordered]@{workers = 1; lean_version = (& $lean --version); modules = [ordered]@{}} }

foreach ($module in $Modules) {
    $source = Join-Path $PSScriptRoot "$module.lean"
    $object = Join-Path $PSScriptRoot "$module.olean"
    $log = Join-Path $PSScriptRoot "$module.log"
    $watch = [Diagnostics.Stopwatch]::StartNew()
    & $lean -j 1 "--root=$PSScriptRoot" -o $object $source *> $log
    $status = $LASTEXITCODE
    $watch.Stop()
    Get-Content -LiteralPath $log -Tail 80
    if ($status -ne 0) { exit $status }
    $axioms = [ordered]@{}
    $diagnostics = Get-Content -Raw -LiteralPath $log
    if ($diagnostics -match '(?m)^.+:(?:\d+:)+\s*(?:error|warning):') { throw "Unexpected diagnostic in $module." }
    foreach ($match in [regex]::Matches($diagnostics, "'([^']+)' depends on axioms: \[([^]]*)\]")) {
        $axioms[$match.Groups[1].Value] = @($match.Groups[2].Value -split ',\s*')
    }
    if ($axioms.Count -eq 0 -or
        @($axioms.Values | ForEach-Object {$_} | Where-Object {$_ -notin ('propext','Classical.choice','Quot.sound')}).Count -ne 0) {
        throw "Unexpected axiom report in $module."
    }
    $record.modules[$module] = [ordered]@{
        seconds = [math]::Round($watch.Elapsed.TotalSeconds,3)
        source_sha256 = (Get-FileHash -LiteralPath $source).Hash.ToLowerInvariant()
        object_sha256 = (Get-FileHash -LiteralPath $object).Hash.ToLowerInvariant()
        checked_axioms = $axioms
    }
    $record | ConvertTo-Json -Depth 8 | Set-Content -LiteralPath $recordPath -Encoding utf8
    Write-Output "$module $($record.modules[$module].seconds)s"
}
