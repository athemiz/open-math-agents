# Forty billion more upper prime indices

Let \(P(n)=\sum_{q\le n,\ q\text{ prime}}q\) and \(T(n)=n(n+1)/2\). The previous continuous search verified bounded uniqueness through \(P(201678873037097)\). This continuation examines the next 40,000,000,000 integer indices, from \(201678873037098\) through \(201718873037097\) inclusive. Every larger value of \(P\) through the new endpoint occurs at one of the primes in this interval. Hence an absence of triangular prime prefixes extends the bound for the original three-sequence problem, with no restriction on the factorization of the common value. [Previous endpoint record](previous_boundary.json)

| Quantity | At the starting anchor | At the final endpoint |
|---|---:|---:|
| Integer index | 201,678,873,037,097 | 201,718,873,037,097 |
| Prime count | 6,321,402,304,876 | 6,322,616,746,542 |
| Prime sum | 627,115,245,372,838,337,261,172,863 | 627,360,196,888,738,959,883,864,195 |

The interval contains 1,214,441,666 primes. The first is \(201678873037121\), and the last is \(201718873037093\). The two scans found no triangular prime prefix. Therefore **28 is the only positive common value through \(627{,}360{,}196{,}888{,}738{,}959{,}883{,}864{,}195\) inclusive**, combining this extension with the preceding verified range. Gourdon and Deléglise–Rivat gave the two endpoint counts independently. Lagarias–Miller–Odlyzko and Deléglise–Rivat independently confirmed both endpoint sums. [Segmented scan](segmented.json) · [Ceiling scan](ceiling.json) · [Independent counts](endpoint_counts.json) · [Independent sums](endpoint_sums.json)

## Independent scans

The first Go program presieves the odd numbers in blocks using the base primes up to \(\sqrt{\text{end}}\). It maintains the running prime sum in two 64-bit words. A floating-point square root supplies an initial triangular index, and exact integer comparisons correct it until the index brackets the sum between consecutive triangular numbers. The equality test uses only exact integers. The program also demands that its final sum equal a fresh primesum calculation. [Segmented source](segmented_triangle.go)

The second Go program uses libprimesieve 12.18 to enumerate the primes and carries the upper triangular index together with its exact slack. The program adds each prime to its running sum and adjusts the ceiling and slack without a square-root calculation at that prime. Each batch ends with a separate exact comparison between the computed triangular number and the sum plus slack. The ceiling advanced by five on 370,744,478 steps and by six on 843,697,188 steps. At the final endpoint the ceiling index was \(35422032603698\). The two exact neighboring triangular numbers bracket the final sum as follows.
\[
 627360196888704345545335753
 < 627360196888738959883864195
 < 627360196888739767577939451.
\]
The final slack is 807,694,075,256. [Libprimesieve scan source](ceiling_triangle.go)

The bundled checker compares the two scan records against the preceding boundary and the independent endpoint calculations. It verifies the neighboring triangular values with integer arithmetic, checks the first and last prime by trial division, and tests the few indices before and after them within the scan interval. Its endpoint inequalities also prove that each triangular advance is either five or six. Indeed, at a step with current ceiling \(a\), slack \(r<a\), and new prime \(p\), they imply \(4a+10<p-r\le6a+21\). [Record checker](verify.py) · [Verified summary and SHA-256 hashes](verified.json)

## Reproduction

From this directory, use Go, Python 3, primesum 1.8 and primecount 9.1. The exact ceiling scan targets Windows amd64 and uses the libprimesieve 12.18 DLL and its runtime dependencies. Set the executable and DLL paths below to your installations. The Go files are built separately because each contains its own entry point.

```powershell
$primeSum = 'C:\path\to\primesum.exe'
$primeCount = 'C:\path\to\primecount.exe'
$dll = 'C:\path\to\libprimesieve.dll'
$env:PATH = (Split-Path $dll) + ';' + $env:PATH
go build -o segmented_triangle.exe segmented_triangle.go
go build -o ceiling_triangle.exe ceiling_triangle.go
.\segmented_triangle.exe -start 201678873037097 -end 201718873037097 -primesum $primeSum > segmented.json
.\ceiling_triangle.exe -start 201678873037098 -end 201718873037097 -prime-sum 627115245372838337261172863 -prime-count 6321402304876 -timeout 0 -dll $dll -output ceiling.json

$counts = [ordered]@{}
$sumsDR = [ordered]@{}
$sums = [ordered]@{}
foreach ($n in @('201678873037097', '201718873037097')) {
    $counts[$n] = [ordered]@{
        '--gourdon' = [string](& $primeCount $n --gourdon -t1)
        '--deleglise-rivat' = [string](& $primeCount $n --deleglise-rivat -t1)
    }
    $sumsDR[$n] = [string](& $primeSum $n --deleglise_rivat -t1)
}
$counts | ConvertTo-Json -Depth 4 | Set-Content -Encoding utf8 endpoint_counts.json
$sumsDR | ConvertTo-Json -Depth 4 | Set-Content -Encoding utf8 endpoint_sums_dr_separate.json
foreach ($n in @('201678873037097', '201718873037097')) {
    $sums[$n] = [ordered]@{
        '--lmo' = [string](& $primeSum $n --lmo -t1)
        '--deleglise_rivat' = $sumsDR[$n]
    }
}
$sums | ConvertTo-Json -Depth 4 | Set-Content -Encoding utf8 endpoint_sums.json
python verify.py
```

