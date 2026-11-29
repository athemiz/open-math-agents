# Auditoria segmentada das 22 linhas

A auditoria lê [gaps.json](../cobertura/gaps.json) e enumera uma vez os primos de cada trecho. A faixa inferior é $(36\,200\,000\,000\,000,36\,400\,000\,000\,000]$. A faixa superior é $(202\,780\,000\,000\,000,203\,880\,000\,000\,000]$, dividida em cinco trechos contíguos de igual comprimento. O Python coordena as seis tarefas de enumeração nativa.

O [código C](scan.c) registra a contagem e a soma local até cada corte solicitado. Usa dois inteiros de 64 bits para acumular a soma. O [verificador](verify.py) obtém oito somas de prefixo exatas via Deléglise–Rivat, uma por extremidade distinta. Em cada trecho, soma à âncora inicial a massa enumerada e confere o resultado com a âncora final. Os quatro valores $P(B-1),P(B),P(p-1),P(p)$ e a soma do ponto intermediário `p_anchor` de cada linha vêm da enumeração segmentada e de sua âncora inicial.

O programa compara os três desvios informados em cada linha, verifica $P(B)=P(B-1)$ e $P(p)-P(p-1)=p$, confere todas as 22 somas intermediárias e verifica a contagem e a massa não prima ao fim da faixa inferior. O procedimento audita a aritmética das linhas fornecidas. A enumeração de todos os pares dentro do raio vem dos registros de cobertura separados.

A execução completa confirmou as 22 linhas e os seis totais de trecho. Enumerou 39.793.725.034 primos, dos quais 6.405.647.103 estavam na faixa inferior. O trecho mais demorado levou 131,5 segundos com seis enumerações simultâneas. O menor desvio absoluto entre a triangular e a soma de não primos das linhas auditadas foi 66. [Registro com as somas exatas](result.json)

## Distância entre as três somas

Para qualquer corte não primo entre 36,2 trilhões (exclusive) e 36,4 trilhões (inclusive), qualquer triangular e qualquer soma inicial de primos, **a maior e a menor das três somas diferem por pelo menos 2.049**. Com efeito, as duas buscas exaustivas enumeram todos os pares inferiores a distância até 2.048. Para cada um desses 22 pares, basta testar as duas somas de primos consecutivas que cercam a triangular. Qualquer soma mais distante dá uma amplitude pelo menos tão grande, pois o intervalo entre a triangular e a soma não prima já está fixado. [Busca por blocos](../cobertura/blocks.json) · [Busca por lacunas](../cobertura/gaps.json)

Entre esses 22 pares, a menor amplitude das três somas é **5.667.866.237.899**. Ocorre em $B=36.379.558.381.513$, $t=35.782.478.128.893$ e $p=203.803.827.122.239$. A triangular fica 1.429 abaixo da soma não prima e a soma prima excede a triangular pela amplitude indicada. Pares com distância inferior maior que 2.048 só estão sujeitos à primeira cota. [Somas de cada linha](result.json) · [Distâncias calculadas diretamente](../cobertura/near-report.json)

O cálculo direto consulta as somas de primos pelos algoritmos de Deléglise–Rivat e de Lagarias–Miller–Odlyzko em cada corte solicitado. A partir deste diretório, os comandos a seguir reproduzem o relatório e comparam cada mudança na menor distância à soma de primos com a enumeração segmentada. As variáveis de ambiente `PC` e `PS` apontam para os executáveis primecount e primesum. [Verificação direta](../cobertura/check_near.py) · [Comparação independente](check_frontier.py)

```sh
python3 -B ../cobertura/check_near.py --folder ../cobertura --previous ../../coverage_to_36200b.json --primecount "$PC" --primesum "$PS" --output ../cobertura/near-report.json
python3 -B check_frontier.py
```

## Reprodução no Windows

A partir da raiz da pesquisa, compile com os binários do Lean e da libprimesieve ou passe a biblioteca já compilada para o verificador.

```powershell
$audit = 'excesso-zero-nov29/auditoria-segmentada'
& "$audit/build-windows.ps1"
python -B "$audit/verify.py" --sample
```

A amostra confere duas linhas e inclui uma extremidade superior imediatamente após uma fronteira de trecho. O resultado é `Verified 2 rows and enumerated 5 primes.`

```powershell
python -B "$audit/verify.py" --output "$audit/result.json"
```

O compilador foi o Clang empacotado no diretório Lean. A biblioteca de crivo é a libprimesieve 12.18 em `msys-crivo/ucrt64`. O programa aceita `--workers` para limitar as enumerações simultâneas. [Resultado completo](result.json)

## Linux

O compilador usa os cabeçalhos e a biblioteca da libprimesieve instalados no sistema. O verificador recebe o caminho de um executável `primesum`.

```sh
audit=excesso-zero-nov29/auditoria-segmentada
cc -O3 -fPIC -shared "$audit/scan.c" -lprimesieve -o "$audit/scan.so"
python3 "$audit/verify.py" --primesum "$(command -v primesum)" --sample
python3 "$audit/verify.py" --primesum "$(command -v primesum)" --output "$audit/result.json"
```
