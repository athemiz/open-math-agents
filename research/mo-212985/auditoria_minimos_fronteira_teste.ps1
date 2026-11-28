param([string]$Executable = "$PSScriptRoot/auditoria_minimos_fronteira.exe",
      [string]$Dll = "$PSScriptRoot/msys-crivo/ucrt64/bin/libprimesieve.dll")

$ErrorActionPreference = 'Stop'
$env:PATH = "$(Split-Path -Parent (Resolve-Path -LiteralPath $Dll).Path);$env:PATH"

function Direct-Prime([int]$n) {
    if ($n -lt 2) { return $false }
    for ($d = 2; $d * $d -le $n; $d++) {
        if ($n % $d -eq 0) { return $false }
    }
    return $true
}

function Direct-Interval([int]$Start, [int]$End, [int]$Batch, [int]$LowerBatch) {
    $limit = 2 * ($End + 1)
    $upper = [System.Collections.Generic.List[object]]::new()
    $candidates = [System.Collections.Generic.List[object]]::new()
    $ts = [long[]]::new($limit + 1)
    $cs = [long[]]::new($limit + 1)
    $ps = [long[]]::new($limit + 1)
    $pi = [int[]]::new($limit + 1)
    $candidates.Add([pscustomobject]@{b = 0; s = 0})
    for ($n = 1; $n -le $limit; $n++) {
        $ts[$n] = $ts[$n-1] + $n
        $ps[$n] = $ps[$n-1]
        $pi[$n] = $pi[$n-1]
        $prime = Direct-Prime $n
        if ($prime) { $ps[$n] += $n; $pi[$n]++ }
        $cs[$n] = $ts[$n] - $ps[$n]
        if (!$prime) { $candidates.Add([pscustomobject]@{b = $n; s = $cs[$n]}) }
        if ($n -ge $Start -and $n -le $End -and $prime) {
            $upper.Add([pscustomobject]@{p = $n; y = $ps[$n]; idx = $pi[$n]})
        }
    }

    $distances = foreach ($point in $upper) {
        $dt = [long]::MaxValue
        $dc = [long]::MaxValue
        foreach ($t in $ts) { $dt = [math]::Min($dt, [math]::Abs($point.y - $t)) }
        foreach ($c in $candidates) { $dc = [math]::Min($dc, [math]::Abs($point.y - $c.s)) }
        [pscustomobject]@{p = $point.p; idx = $point.idx; Y = $point.y; T = $dt; C = $dc; J = [math]::Max($dt, $dc)}
    }
    $lowerRight = ($candidates | Where-Object { $_.s -gt $ps[$End] } | Select-Object -First 1).b
    $raw = & $Executable -dll $Dll -start $Start -end $End -batch $Batch -lower-batch $LowerBatch `
        -prime-sum $ps[$Start-1] -prime-count $pi[$Start-1] -expected-prime-sum $ps[$End] `
        -expected-interval-count $upper.Count -lower-anchor 0 -lower-prime-sum 0 -lower-prime-count 0 `
        -expected-lower-right $lowerRight -expected-lower-prime-sum $ps[$lowerRight] `
        -expected-lower-prime-count $pi[$lowerRight]
    if ($LASTEXITCODE -ne 0) { throw "scan failed at [$Start,$End]" }
    $actual = $raw | ConvertFrom-Json
    if (!$actual.complete -or $actual.primes_in_interval -ne $upper.Count) { throw 'coverage mismatch' }
    foreach ($kind in @(@('T','minimum_triangular_distance'), @('C','minimum_nonprime_distance'), @('J','minimum_maximum_distance'))) {
        $key = $kind[0]
        $computed = $actual.($kind[1])
        $minValue = ($distances | Measure-Object -Property $key -Minimum).Minimum
        $winners = @($distances | Where-Object { $_.$key -eq $minValue })
        if ($computed.value -ne $minValue -or $computed.frequency -ne $winners.Length -or
            $computed.witnesses.Count -ne [math]::Min(16, $winners.Length)) { throw "minimum mismatch for $key" }
        for ($i = 0; $i -lt $computed.witnesses.Count; $i++) {
            $a = $computed.witnesses[$i]
            $e = $winners[$i]
            if ($a.prime -ne $e.p -or $a.prime_index -ne $e.idx -or [long]$a.prime_prefix -ne $e.Y -or
                $a.distance_to_T -ne $e.T -or $a.distance_to_C -ne $e.C -or $a.maximum_distance -ne $e.J -or
                $a.Y_minus_T_floor -ne ($e.Y - $ts[$a.T_floor_index]) -or
                $a.T_next_minus_Y -ne ($ts[$a.T_floor_index+1] - $e.Y) -or
                $a.Y_minus_C_floor -ne ($e.Y - $cs[$a.C_floor_index]) -or
                $a.C_next_minus_Y -ne ($cs[$a.C_next_index] - $e.Y)) { throw "witness mismatch for $key" }
        }
    }
    return [pscustomobject]@{
        start = $Start; end = $End; count = $upper.Count
        min_T = $actual.minimum_triangular_distance.value
        min_C = $actual.minimum_nonprime_distance.value
        min_max = $actual.minimum_maximum_distance.value
        joint_primes = @($actual.minimum_maximum_distance.witnesses | ForEach-Object prime)
    }
}

@(
    Direct-Interval 2 25 7 5
    Direct-Interval 11 11 1 1
    Direct-Interval 83 220 31 17
    Direct-Interval 1291 1370 19 43
) | ConvertTo-Json -Depth 5
