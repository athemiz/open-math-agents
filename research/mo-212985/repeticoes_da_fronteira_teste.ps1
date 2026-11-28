param([string]$Executable = "$PSScriptRoot/repeticoes_da_fronteira.exe",
      [string]$Dll = "$PSScriptRoot/msys-crivo/ucrt64/bin/libprimesieve.dll")

$ErrorActionPreference = 'Stop'
$dllDirectory = Split-Path -Parent (Resolve-Path -LiteralPath $Dll).Path
$env:PATH = "$dllDirectory;$env:PATH"

function Squarefree-Part([long]$value, [long[]]$factorPrimes) {
    foreach ($d in $factorPrimes) {
        $square = $d * $d
        if ($square -gt $value) { break }
        while ($value % $square -eq 0) {
            $value = [long]($value / $square)
        }
    }
    return $value
}

function Test-Interval($Start, $End, $MaxGap, $SieveBatch, $ProofBlock) {
    # sqrt(8P(End)+1) is at most 2*End+1 because P(End) <= T(End).
    $cap = 2 * $End + 1
    $composite = [bool[]]::new($cap + 1)
    for ($d = 2; $d * $d -le $cap; $d++) {
        if ($composite[$d]) { continue }
        for ($a = $d * $d; $a -le $cap; $a += $d) { $composite[$a] = $true }
    }
    $factorPrimes = [System.Collections.Generic.List[long]]::new()
    for ($p = 2; $p -le $cap; $p++) {
        if (!$composite[$p]) { $factorPrimes.Add($p) }
    }
    $factorArray = $factorPrimes.ToArray()
    $primes = [System.Collections.Generic.List[long]]::new()
    $classes = [System.Collections.Generic.List[long]]::new()
    $sum = 0
    $anchor = 0
    for ($p = 2; $p -le $End; $p++) {
        if ($composite[$p]) { continue }
        $sum += $p
        if ($p -lt $Start) {
            $anchor = $sum
            continue
        }
        $primes.Add($p)
        $classes.Add((Squarefree-Part (8 * $sum + 1) $factorArray))
    }
    $expected = [System.Collections.Generic.HashSet[string]]::new()
    $pairs = 0
    for ($j = 1; $j -lt $classes.Count; $j++) {
        for ($k = 1; $k -le [Math]::Min($MaxGap, $j); $k++) {
            $i = $j - $k
            $pairs++
            if ($classes[$i] -eq $classes[$j]) {
                $null = $expected.Add("$($primes[$i]),$($primes[$j]),$k,$($classes[$i])")
            }
        }
    }
    $raw = & $Executable -dll $Dll -start $Start -end $End -prime-sum $anchor `
        -expected-prime-sum $sum -expected-prime-count $primes.Count -max-distance $MaxGap `
        -batch $SieveBatch -block $ProofBlock
    if ($LASTEXITCODE -ne 0) { throw "scan failed for [$Start,$End]" }
    $actual = $raw | ConvertFrom-Json
    if (!$actual.complete -or $actual.pairs_certified -ne $pairs) { throw 'coverage mismatch' }
    if ($actual.collisions.Count -ne $expected.Count) { throw 'collision count mismatch' }
    foreach ($hit in $actual.collisions) {
        $key = "$($hit.left_prime),$($hit.right_prime),$($hit.distance),$($hit.squarefree_class)"
        if (!$expected.Remove($key)) { throw "unexpected or duplicated collision $key" }
    }
    if ($Start -eq 2 -and $End -eq 25 -and `
        !($actual.collisions | Where-Object { $_.left_prime -eq 5 -and $_.right_prime -eq 11 -and $_.crosses_proof_block })) {
        throw 'the (5,11) collision must cross both kinds of batch boundaries in this test'
    }
    return [pscustomobject]@{
        start = $Start; end = $End; primes = $primes.Count; pairs = $pairs
        proof_blocks = $actual.nonempty_proof_blocks; cross_block_pairs = $actual.pairs_crossing_proof_blocks
        collisions = $actual.collisions
    }
}

$result = @(
    Test-Interval 2 25 5 7 3
    Test-Interval 2 221 7 53 19
    Test-Interval 3 493 14 127 43
    Test-Interval 40000 41600 100 503 173
)
$result | ConvertTo-Json -Depth 5
