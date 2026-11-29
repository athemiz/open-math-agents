$ErrorActionPreference = 'Stop'
$study = $PSScriptRoot
$work = Split-Path $study
$math = Join-Path $work 'mathlib'
$module = 'UpperTriangleLowerCut'
$paths = @((Join-Path $math '.lake/build/lib/lean'))
$paths += @(Get-ChildItem (Join-Path $math '.lake/packages/*/.lake/build/lib/lean') -Directory |
    ForEach-Object FullName)
foreach ($directory in 'upper-fifth', 'fourth-boundary', 'fourth-fast-oracle', 'lean-after-fourth',
    'lower-fourth', 'lean-after-third', 'lean-after-second', 'lean-after-first', 'lean-lower-factors',
    'lean-ate-2a26', 'legendre244_third_endpoint', 'aggregate234_first_endpoint', 'aggregate240_second_endpoint') {
    $paths += Join-Path $work $directory
}
$env:LEAN_PATH = ($paths + $study + $work) -join [IO.Path]::PathSeparator
$lean = Join-Path $work 'lean-4.33.1-windows/bin/lean.exe'
$source = Join-Path $study "$module.lean"
$object = Join-Path $study "$module.olean"
$log = Join-Path $study "$module.log"
$manifest = Join-Path $study 'manifest.json'
$check = Get-Content -Raw -LiteralPath $manifest | ConvertFrom-Json
$actual = (Get-FileHash -LiteralPath $source).Hash.ToLowerInvariant()
if ($actual -ne $check.sha256) { throw 'Generated source and manifest hashes differ.' }

$timer = [Diagnostics.Stopwatch]::StartNew()
& $lean -j 1 "--root=$study" -o $object $source *> $log
$code = $LASTEXITCODE
$timer.Stop()
Get-Content -LiteralPath $log -Tail 80
if ($code -ne 0) { exit $code }

$report = Get-Content -Raw -LiteralPath $log
if ($report -match '(?m)^.+:(?:\d+:)+\s*(?:error|warning):') { throw 'Unexpected Lean diagnostic.' }
$axioms = [ordered]@{}
foreach ($match in [regex]::Matches($report, "'([^']+)' depends on axioms: \[([^]]*)\]")) {
    $axioms[$match.Groups[1].Value] = @($match.Groups[2].Value -split ',\s*')
}
$allowed = 'propext', 'Classical.choice', 'Quot.sound'
$expectedNames = 'prime_sum', 'cutoff_not_prime', 'prime_sum_before', 'lower_bracket',
    'triangular_value', 'strict_bracket', 'interval_disjoint', 'triangular_value_skipped'
if ($axioms.Count -ne $expectedNames.Count -or
    @($expectedNames | Where-Object { -not $axioms.Contains("OMA.S_mo_212985.$module.$_") }).Count -ne 0 -or
    @($axioms.Values | ForEach-Object {$_} | Where-Object {$_ -notin $allowed}).Count -ne 0) {
    throw 'Unexpected Lean axiom report.'
}
$inputs = [ordered]@{}
foreach ($name in 'upper-triangle-lower-cut/generate.py', 'upper-triangle-lower-cut/build.ps1',
    'upper-triangle-lower-cut/manifest.json', 'lower-sixth-endpoint/generate.py',
    'upper-fifth/FifthRoughCorrect.lean', 'upper-fifth/FifthRoughCore.lean',
    'lean-after-fourth/FourthMeissel.lean', 'lean-after-fourth/FourthSemiprimeEval.lean',
    'lean-after-fourth/FourthSmallBand001.lean') {
    $inputs[$name] = (Get-FileHash -LiteralPath (Join-Path $work $name)).Hash.ToLowerInvariant()
}
$record = [ordered]@{
    lean_version = (& $lean --version)
    workers = 1
    module = $module
    seconds = [math]::Round($timer.Elapsed.TotalSeconds,2)
    source_sha256 = $actual
    object_sha256 = (Get-FileHash -LiteralPath $object).Hash.ToLowerInvariant()
    log_sha256 = (Get-FileHash -LiteralPath $log).Hash.ToLowerInvariant()
    checked_axioms = $axioms
    inputs_sha256 = $inputs
}
$record | ConvertTo-Json -Depth 7 | Set-Content -LiteralPath (Join-Path $study 'build_record.json') -Encoding utf8
Write-Output "$($record.module) $($record.seconds)s"
