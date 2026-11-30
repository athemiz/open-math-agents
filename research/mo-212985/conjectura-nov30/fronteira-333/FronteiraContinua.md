# Verificação contínua até 1.106.092.896.006.675.464.630.259.440

**28 é o único valor positivo comum às três sequências até 1.106.092.896.006.675.464.630.259.440, inclusive.** A extensão cobre todos os prefixos primos no intervalo \((269\,016\,000\,000\,000,\ 269\,032\,000\,000\,000]\). As três varreduras cobriram **481.560.981 prefixos** e encontraram zero somas primas triangulares. O primeiro primo examinado, \(269\,016\,000\,000\,037\), é o sucessor já certificado no corte anterior. [Cota anterior](../fronteira-328/FronteiraContinua.md) · [Certificado da extensão em C](continuation-269032.json) · [Varredura independente em Go](segmented-269032.json)

## Continuidade e métodos

Os dois caminhos em C partem da massa e do posto certificados em \(269\,016\,000\,000\,000\). O primeiro usa o filtro por frações contínuas e descarta em blocos 464.079.532 prefixos. Testa exatamente 344 candidatos e verifica outros 17.481.105 prefixos nos blocos que recorrem ao caminho direto. O segundo testa individualmente o teto triangular em todo prefixo. Os dois usam libprimesieve e concordam na lista de acertos, na contagem, nos primos extremos e na massa e no teto finais. Deléglise–Rivat e Lagarias–Miller–Odlyzko conferem a massa final. Gourdon e Deléglise–Rivat conferem o posto final. [Código e justificativa dos dois caminhos](../../conjectura-nov29/cruzamentos-triangulares-primos/README.md)

O crivo segmentado de Eratóstenes em Go gera os mesmos primos independentemente de libprimesieve. Ele testa cada soma por comparações exatas de inteiros com as triangulares próximas da raiz inicial. `primesum` confere as massas nos dois extremos. A auditoria repete a verificação da cadeia anterior, confirma o primeiro primo da nova extensão e compara o intervalo, as somas, a contagem e a lista de acertos das varreduras. [Crivo em Go](../../upper_prime_40b/segmented_triangle.go) · [Auditoria](auditar_fronteira.py)

## Limite inclusivo para os valores

O último primo examinado é \(269\,031\,999\,999\,979\), de posto \(8\,356\,948\,615\,484\). A soma até esse primo é \(1\,106\,092\,896\,006\,403\,146\,311\,833\,163\). A divisão pelos primos até a raiz quadrada certifica que o próximo primo é \(269\,032\,000\,000\,009\). Seu prefixo vale \(1\,106\,092\,896\,006\,672\,178\,311\,833\,172\), logo esse é o menor valor que um prefixo ainda não examinado pode ter. O primeiro número triangular a partir desse valor é

\[
T(47\,033\,879\,193\,761)=1\,106\,092\,896\,006\,675\,464\,630\,259\,441.
\]

Subtrair um dá o limite inclusivo, que estende a cota anterior em \(129\,551\,461\,359\,807\,678\,155\,538\). A unicidade acima desse limite continua em aberto. [Dados auditados](limite-269032.json)

## Reprodução

Na raiz do projeto, use Python 3.12, Go e os binários de `primesum`, `primecount` e libprimesieve das varreduras anteriores.

```powershell
$scan = 'work/conjectura-nov29/cruzamentos-triangulares-primos'
$out = 'work/conjectura-nov30/fronteira-333'
$prior = 'work/conjectura-nov30/fronteira-328/continuation-269016.json'
$primeSumExe = (Resolve-Path 'work/primesum-1.8/primesum.exe').Path
$env:GOCACHE = Join-Path (Resolve-Path $out).Path '.go-cache'
python -B "$scan/verify.py" --previous "$prior" --end 269032000000000 --workers 1 --output "$out/continuation-269032.json"
if ($LASTEXITCODE -ne 0) { throw 'As varreduras em C falharam.' }
$result = go run 'work/upper_prime_40b/segmented_triangle.go' -start 269016000000000 -end 269032000000000 -primesum "$primeSumExe"
if ($LASTEXITCODE -ne 0) { throw 'A varredura independente falhou.' }
$result | Set-Content -LiteralPath "$out/segmented-269032.json" -Encoding utf8
python -B "$out/auditar_fronteira.py" --output "$out/limite-269032.json"
```
