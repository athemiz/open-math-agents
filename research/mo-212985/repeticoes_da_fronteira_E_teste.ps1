param([string]$Executable = "$PSScriptRoot/repeticoes_da_fronteira_E.exe",
      [string]$Dll = "$PSScriptRoot/msys-crivo/ucrt64/bin/libprimesieve.dll")

$ErrorActionPreference = 'Stop'
$dllDirectory = Split-Path -Parent (Resolve-Path -LiteralPath $Dll).Path
$env:PATH = "$dllDirectory;$env:PATH"

function Invert-NonprimePrefix([long]$value, [long[]]$prefix) {
    $a = 0
    $b = $prefix.Length - 1
    while ($a -lt $b) {
        $m = [int][math]::Floor(($a + $b) / 2)
        if ($prefix[$m] -lt $value) { $a = $m + 1 } else { $b = $m }
    }
    return $a
}

function Squarefree-Part([long]$value, [long[]]$primes) {
    foreach ($d in $primes) {
        $square = $d * $d
        if ($square -gt $value) { break }
        while ($value % $square -eq 0) { $value = [long]($value / $square) }
    }
    return $value
}

function Test-Interval($Start, $End, $MaxGap, $SieveBatch, $ProofBlock, $LowerBatch) {
    # B <= 2(End+1) by the sum of even nonprimes alone. The highest possible
    # discriminant is 8*T(B)+1, so this also sieves through its square root.
    $lowerCap = 2 * ($End + 1)
    $cap = 2 * $lowerCap + 1
    $composites = [bool[]]::new($cap + 1)
    for ($d = 2; $d * $d -le $cap; $d++) {
        if ($composites[$d]) { continue }
        for ($m = $d * $d; $m -le $cap; $m += $d) { $composites[$m] = $true }
    }
    $pSum = [long[]]::new($lowerCap + 1)
    $cSum = [long[]]::new($lowerCap + 1)
    $pi = [long[]]::new($lowerCap + 1)
    $primes = [System.Collections.Generic.List[long]]::new()
    for ($n = 1; $n -le $cap; $n++) {
        $prime = $n -gt 1 -and !$composites[$n]
        if ($prime) { $primes.Add($n) }
        if ($n -gt $lowerCap) { continue }
        $pSum[$n] = $pSum[$n - 1]
        $cSum[$n] = $cSum[$n - 1]
        $pi[$n] = $pi[$n - 1]
        if ($prime) { $pSum[$n] += $n; $pi[$n]++ } else { $cSum[$n] += $n }
    }
    $primeArray = $primes.ToArray()
    $lowerStart = Invert-NonprimePrefix $pSum[$Start - 1] $cSum
    $records = [System.Collections.Generic.List[object]]::new()
    for ($p = $Start; $p -le $End; $p++) {
        if ($composites[$p]) { continue }
        $b = Invert-NonprimePrefix $pSum[$p] $cSum
        if ($cSum[$b - 1] -ge $pSum[$p] -or $cSum[$b] -lt $pSum[$p]) { throw 'bad reference bracket' }
        $disc = 8 * ($pSum[$p] + $pSum[$b]) + 1
        $records.Add([pscustomobject]@{p = $p; b = $b; d = (Squarefree-Part $disc $primeArray)})
    }
    $expected = [System.Collections.Generic.HashSet[string]]::new()
    $pairs = 0
    for ($j = 1; $j -lt $records.Count; $j++) {
        for ($k = 1; $k -le [Math]::Min($MaxGap, $j); $k++) {
            $pairs++
            $a = $records[$j - $k]
            $b = $records[$j]
            if ($a.d -eq $b.d) {
                $r = $pi[$b.b] - $pi[$a.b]
                $null = $expected.Add("$($a.p),$($b.p),$($a.b),$($b.b),$k,$r,$($a.d)")
            }
        }
    }
    $raw = & $Executable -dll $Dll -start $Start -end $End -prime-sum $pSum[$Start - 1] `
        -expected-prime-sum $pSum[$End] -expected-prime-count $records.Count -max-distance $MaxGap `
        -lower-anchor $lowerStart -lower-prime-sum $pSum[$lowerStart] -lower-prime-count $pi[$lowerStart] `
        -batch $SieveBatch -block $ProofBlock -lower-batch $LowerBatch
    if ($LASTEXITCODE -ne 0) { throw "scan failed for [$Start,$End]" }
    $actual = $raw | ConvertFrom-Json
    $last = $records[$records.Count - 1]
    if (!$actual.complete -or $actual.pairs_certified -ne $pairs -or $actual.first_B -ne $records[0].b -or `
        $actual.last_B -ne $last.b -or $actual.P_last_B -ne $pSum[$last.b] -or `
        $actual.pi_last_B -ne $pi[$last.b] -or $actual.C_last_B_minus_Y -ne ($cSum[$last.b] - $pSum[$End])) {
        throw 'coverage or lower anchor mismatch'
    }
    if ($actual.collisions.Count -ne $expected.Count) { throw 'collision count mismatch' }
    foreach ($hit in $actual.collisions) {
        $key = "$($hit.left_prime),$($hit.right_prime),$($hit.left_B),$($hit.right_B),$($hit.distance),$($hit.lower_primes_between),$($hit.squarefree_class)"
        if (!$expected.Remove($key)) { throw "unexpected or duplicated collision $key" }
    }
    if ($Start -eq 2 -and $End -eq 25 -and `
        !($actual.collisions | Where-Object { $_.left_prime -eq 3 -and $_.right_prime -eq 11 -and $_.crosses_proof_block })) {
        throw 'the (3,11) collision must cross both kinds of upper boundaries in this test'
    }
    return [pscustomobject]@{
        start = $Start; end = $End; primes = $records.Count; pairs = $pairs
        first_B = $actual.first_B; last_B = $actual.last_B
        added_lower_primes = $actual.lower_primes_added; collisions = $actual.collisions
    }
}

$result = @(
    Test-Interval 2 25 5 7 3 5
    Test-Interval 100 253 28 73 29 31
    Test-Interval 850 1150 12 83 31 37
    Test-Interval 40000 41600 100 503 173 151
)
$result | ConvertTo-Json -Depth 5
