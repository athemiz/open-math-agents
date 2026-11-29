param(
    [Parameter(Mandatory)][string]$Primesum,
    [Parameter(Mandatory)][string]$Primesieve,
    [string]$Go = 'go',
    [string]$OutputDirectory = (Join-Path $PSScriptRoot 'reproducao-pell13')
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$Primesum = (Resolve-Path -LiteralPath $Primesum).Path
$Primesieve = (Resolve-Path -LiteralPath $Primesieve).Path
New-Item -ItemType Directory -Path $OutputDirectory -Force | Out-Null
$anchorOutput = Join-Path $OutputDirectory 'anchor.txt'
$certificate = Join-Path $OutputDirectory 'bracket.json'
$cutoffOutput = Join-Path $OutputDirectory 'cutoff.txt'

& $Primesum 3975806887723900000 --deleglise_rivat -t3 --time | Set-Content -Encoding utf8 -LiteralPath $anchorOutput
if ($LASTEXITCODE -ne 0) { throw 'Prime sum at the anchor failed' }

$previousWorkers = $env:GOMAXPROCS
$env:GOMAXPROCS = '1'
try {
    $source = Join-Path $PSScriptRoot 'pell-bracket.go'
    & $Go run -p 1 $source -primesieve $Primesieve -anchor-output $anchorOutput | Set-Content -Encoding utf8 -LiteralPath $certificate
    if ($LASTEXITCODE -ne 0) { throw 'The interval verification failed' }
} finally {
    $env:GOMAXPROCS = $previousWorkers
}
$result = Get-Content -Raw -LiteralPath $certificate | ConvertFrom-Json
if ($result.cutoff -ne 3975806887682051691 -or $result.lower_gap -cne '1039650378515491991' -or $result.upper_gap -cne '2936156509166559700') {
    throw 'The computed bracket disagrees with the recorded result'
}

& $Primesum 3975806887682051691 --deleglise_rivat -t3 -a18 --time | Set-Content -Encoding utf8 -LiteralPath $cutoffOutput
if ($LASTEXITCODE -ne 0) { throw 'Prime sum at the cutoff failed' }
$direct = Get-Content -LiteralPath $cutoffOutput -TotalCount 1
if ($direct -cne $result.prime_sum_at) { throw 'Prime sums at the cutoff disagree' }
Get-Content -LiteralPath $certificate
