# Verificação contínua até 1.105.963.344.545.315.656.952.103.902

**28 é o único valor positivo comum às três sequências até 1.105.963.344.545.315.656.952.103.902, inclusive.** A busca contínua estendeu o corte superior de \(269\,000\,000\,000\,000\) para \(269\,016\,000\,000\,000\). Em todo o novo intervalo, três varreduras concordaram em **481.556.370 prefixos primos examinados e zero somas primas triangulares**. A fronteira anterior para os valores era 1.105.833.802.029.174.185.413.100.877. [Certificado anterior](../../conjectura-nov29/cruzamentos-triangulares-primos/continuation-2690.json) · [Resumo anterior](../../conjectura-nov29/cruzamentos-triangulares-primos/summary-2690.json) · [Novo certificado](continuation-269016.json) · [Varredura independente](segmented-269016.json)

## Verificação do intervalo inteiro

Para reproduzir a continuidade a partir do limite publicado em \(268\,400\,000\,000\,000\), o certificado intermediário até \(269\,000\,000\,000\,000\) acompanha este registro. Ele reúne 18.058.954.148 prefixos verificados pelos dois caminhos em C. O controle independente anterior em Go cobre seus últimos quatro bilhões de posições inteiras. Para a nova extensão de dezesseis bilhões de posições, o controle em Go cobre a extensão inteira. [Continuidade intermediária](../../conjectura-nov29/cruzamentos-triangulares-primos/continuation-2690.json) · [Controle intermediário em Go](../../conjectura-nov29/cruzamentos-triangulares-primos/segmented-2690.json).

O programa C percorreu todo o intervalo \((269\,000\,000\,000\,000,\ 269\,016\,000\,000\,000]\) por dois caminhos. Ambos geram os primos com libprimesieve. Um verifica o teto triangular em cada prefixo. O outro usa um filtro por frações contínuas, que descartou 463.955.424 posições em blocos, verificou 364 candidatas e analisou individualmente outras 17.600.582 posições em blocos que recorreram ao teste direto. Os caminhos concordaram também no primeiro primo, no último primo, na massa e no teto triangular final. Lagarias–Miller–Odlyzko e Deléglise–Rivat conferiram a massa final. Gourdon e Deléglise–Rivat conferiram a contagem final. [Implementação e justificativa do filtro](../../conjectura-nov29/cruzamentos-triangulares-primos/README.md)

O terceiro caminho percorre o mesmo intervalo num crivo segmentado de Eratóstenes em Go, com geração independente de libprimesieve. Ele determina a triangularidade de cada prefixo por comparações inteiras com as triangulares em torno de uma raiz inicial aproximada. Confere as duas somas de fronteira com `primesum`. A auditoria final verifica a continuidade com os certificados prévios e compara a contagem, as duas massas e a lista de acertos nas duas implementações. [Crivo e teste em Go](../../upper_prime_40b/segmented_triangle.go) · [Auditoria final](auditar_fronteira.py)

## Do último corte ao limite de valores

O último primo no novo intervalo é \(269\,015\,999\,999\,953\), no posto \(8\,356\,467\,054\,503\). A soma dos primos até esse corte é \(1\,105\,963\,344\,545\,043\,275\,489\,856\,480\). Esse valor fica abaixo de seu teto triangular \(T(47\,031\,124\,684\,512)\).

A divisão exata pelos primos até a raiz quadrada certifica que o próximo primo é \(269\,016\,000\,000\,037\). Portanto, o próximo prefixo primo soma \(1\,105\,963\,344\,545\,312\,291\,489\,856\,517\). Qualquer encontro posterior é ao menos essa soma. O primeiro triangular a partir dela é
\[
T(47\,031\,124\,684\,517)
 =1\,105\,963\,344\,545\,315\,656\,952\,103\,903.
\]
Subtrair um dá a cota inclusiva. O aumento certificado na cota de valores é \(129\,542\,516\,141\,471\,539\,003\,025\). A conjectura continua em aberto acima da nova cota. [Valores auditados](limite-269016.json)

## Reprodução

Na raiz do projeto, use Python 3.12, Go e os binários de `primesum`, `primecount` e libprimesieve das varreduras anteriores. A primeira linha Python executa os dois testes em C. A execução Go recompila o crivo independente.

```powershell
$scan = 'work/conjectura-nov29/cruzamentos-triangulares-primos'
$out = 'work/conjectura-nov30/fronteira-328'
$primeSumExe = (Resolve-Path 'work/primesum-1.8/primesum.exe').Path
$env:GOCACHE = Join-Path (Resolve-Path $out).Path '.go-cache'
python -B "$scan/verify.py" --previous "$scan/continuation-2690.json" --end 269016000000000 --workers 1 --output "$out/continuation-269016.json"
$result = go run 'work/upper_prime_40b/segmented_triangle.go' -start 269000000000000 -end 269016000000000 -primesum "$primeSumExe"
if ($LASTEXITCODE -ne 0) { throw 'A varredura independente falhou.' }
$result | Set-Content -LiteralPath "$out/segmented-269016.json" -Encoding utf8
python -B "$out/auditar_fronteira.py" --output "$out/limite-269016.json"
```
