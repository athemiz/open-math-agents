param([string[]]$Modules,[switch]$RecordExisting)
$ErrorActionPreference = 'Stop'
$work = Split-Path $PSScriptRoot
$math = Join-Path $work 'mathlib'
$paths = @((Join-Path $math '.lake/build/lib/lean'))
$paths += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory | ForEach-Object FullName)
$paths += $PSScriptRoot
foreach ($name in 'upper-fifth','fourth-boundary','fourth-fast-oracle','lean-after-fourth','lower-fourth',
                  'lean-after-third','lean-after-second','lean-after-first','lean-lower-factors',
                  'lean-ate-2a26','legendre244_third_endpoint','aggregate234_first_endpoint',
                  'aggregate240_second_endpoint') {
    $paths += Join-Path $work $name
}
$env:LEAN_PATH = ($paths + $work) -join [IO.Path]::PathSeparator
$lean = Join-Path $work 'lean-4.33.1-windows/bin/lean.exe'
$recordFile = Join-Path $PSScriptRoot 'build_record.json'
if (-not $Modules) {
    $Modules = (Get-Content -Raw (Join-Path $PSScriptRoot 'manifest.json') | ConvertFrom-Json).modules
}
$previous = @{}
if (Test-Path -LiteralPath $recordFile) {
    $previous = Get-Content -Raw $recordFile | ConvertFrom-Json -AsHashtable
}
$sourceDependencies = 'upper-fifth/FifthRoughCore.lean', 'upper-fifth/FifthRoughLevels.lean',
                      'upper-fifth/FifthRoughCorrect.lean', 'upper-fifth/FifthPrimeTable.lean',
                      'upper-fifth/FifthRows.lean', 'lean-after-fourth/FourthPrefixTable.lean',
                      'lean-after-fourth/FourthSemiprimeEval.lean', 'lean-after-fourth/FourthMeissel.lean',
                      'lean-after-first/ContinuarDepoisDoEncontro.lean', 'TabelaParaSomasAgregadas.lean'
$record = [ordered]@{ lean_version = (& $lean --version); workers = 1; dependencies = [ordered]@{}; modules = [ordered]@{} }
foreach ($relative in $sourceDependencies) {
    $record.dependencies[$relative] = (Get-FileHash -LiteralPath (Join-Path $work $relative)).Hash.ToLowerInvariant()
}
if ($previous.modules -and (($previous.dependencies | ConvertTo-Json -Compress) -eq ($record.dependencies | ConvertTo-Json -Compress))) {
    $record.modules = $previous.modules
}
foreach ($name in $Modules) {
    $source = Join-Path $PSScriptRoot "$name.lean"
    $output = Join-Path $PSScriptRoot "$name.olean"
    $log = Join-Path $PSScriptRoot "$name.log"
    if ($RecordExisting) {
        $info = Get-Item -LiteralPath $output
        $logInfo = Get-Item -LiteralPath $log
        if ($logInfo.CreationTimeUtc -lt (Get-Item -LiteralPath $source).LastWriteTimeUtc -or
            $info.LastWriteTimeUtc -lt $logInfo.CreationTimeUtc) {
            throw "The saved Lean object does not match the current run for $name."
        }
        $elapsed = [math]::Round(($info.LastWriteTimeUtc - $logInfo.CreationTimeUtc).TotalSeconds,1)
        $timing = 'Lean log creation to object completion'
    } else {
        $timer = [Diagnostics.Stopwatch]::StartNew()
        & $lean -j 1 "--root=$PSScriptRoot" -o $output $source *> $log
        $status = $LASTEXITCODE
        $timer.Stop()
        if ($status -ne 0) {
            Get-Content -LiteralPath $log -Tail 80
            exit $status
        }
        $elapsed = [math]::Round($timer.Elapsed.TotalSeconds,1)
        $timing = 'Stopwatch'
    }
    $diagnostics = Get-Content -Raw -LiteralPath $log
    if ($diagnostics -match '(?m)^.+:(?:\d+:)+\s*error:') {
        throw "Lean reported an error in $name."
    }
    $warnings = @([regex]::Matches($diagnostics, '(?m)^.+:\d+:\d+: warning: ([^\r\n]+)') |
                  ForEach-Object { $_.Groups[1].Value } | Group-Object -NoElement |
                  ForEach-Object { [ordered]@{text = $_.Name; count = $_.Count} })
    $known = "try 'simp' instead of 'simpa'", 'this tactic is never executed', 'Unused tactic linter: `decide` does nothing'
    if (@($warnings | Where-Object { $name -ne 'SixthRoughNumeric' -or $_.text -notin $known }).Count -ne 0) {
        throw "Lean reported an unexpected warning in $name."
    }
    $axioms = [ordered]@{}
    foreach ($match in [regex]::Matches($diagnostics, "'([^']+)' depends on axioms: \[([^]]*)\]")) {
        $axioms[$match.Groups[1].Value] = @($match.Groups[2].Value -split ',\s*')
    }
    $allowed = 'propext', 'Classical.choice', 'Quot.sound'
    if ($axioms.Count -eq 0 -or ($name -eq 'SixthUpper' -and $axioms.Count -ne 6) -or
        ($name -eq 'SixthRoughNumeric' -and $axioms.Count -ne 8) -or
        @($axioms.Values | ForEach-Object {$_} | Where-Object { $_ -notin $allowed }).Count -ne 0) {
        throw "Unexpected axiom report for $name."
    }
    $record.modules[$name] = [ordered]@{
        seconds = $elapsed
        timing = $timing
        source_sha256 = (Get-FileHash -LiteralPath $source).Hash.ToLowerInvariant()
        object_sha256 = (Get-FileHash -LiteralPath $output).Hash.ToLowerInvariant()
        checked_axioms = $axioms
        warnings = $warnings
    }
    $record.total_module_seconds = [math]::Round(($record.modules.Values | ForEach-Object seconds | Measure-Object -Sum).Sum,1)
    $record | ConvertTo-Json -Depth 8 | Set-Content -LiteralPath $recordFile -Encoding utf8
    Write-Output "$name ${elapsed}s"
}
