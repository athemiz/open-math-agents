# Margem inteira na faixa de 910.815.110 primos

Para cada primo \(p\) entre \(201\,648\,873\,037\,097\) e \(201\,678\,873\,037\,097\), inclusive, seja \(Y=P(p)\), com \(P(x)=\sum_{q\le x,\,q\text{ primo}}q\). Escreva \(T(a)=a(a+1)/2\) e \(C(b)=T(b)-P(b)\). Sejam \(t\) e \(B\) os menores índices tais que \(T(t)\ge Y\) e \(C(B)\ge Y\). As distâncias \(d_T\) e \(d_C\) são medidas nos valores inteiros dos prefixos.

| Quantidade minimizada | Mínimo | Primo \(p\) | \(Y=P(p)\) | \(t\) | \(B\) |
|---|---:|---:|---:|---:|---:|
| \(d_T\) | 16.695 | 201.669.179.174.993 | 627055890117659754969442960 | 35.413.440.672.085 | 36.004.567.442.832 |
| \(d_C\) | 9.885 | 201.668.069.645.293 | 627049096557327330865394879 | 35.413.248.835.918 | 36.004.372.513.201 |
| \(\max(d_T,d_C)\) | **355.448.157** | 201.675.410.559.013 | 627094044632643045721191634 | 35.414.518.057.786 | 36.005.662.212.078 |

Cada mínimo tem uma única testemunha. No mínimo conjunto, os valores mais próximos são \(T(t)=Y+355\,448\,157\) e \(C(B-1)=Y-312\,874\,821\). Para todo primo da faixa, ao menos uma das duas distâncias é de 355.448.157 ou mais. O JSON inclui os valores de \(T(t-1),T(t),C(B-1),C(B)\) e os dois desvios de cada testemunha. [Resultado completo](margem_inteira_da_fronteira.json)

## Cobertura e verificação

O programa soma cada primo superior da faixa e atualiza os dois extremos em ordem crescente. Antes do primeiro alvo, parte de \(P(\text{início}-1)\) e de uma âncora \(b_0\) tal que \(P(\text{início}-1)\le C(b_0)<P(\text{primeiro primo})\). Para cada alvo seguinte, subtrai a nova parcela prima da folga do extremo anterior. Se a parcela ultrapassar a folga, avança no fluxo inferior até o primeiro salto que cobre a diferença. Os saltos para \(T\) têm o valor de seus índices positivos. Para \(C\), o segundo fluxo de primos identifica os índices a pular. Por indução, obtêm-se \(T(t-1)<Y\le T(t)\) e \(C(B-1)<Y\le C(B)\) em cada iteração. Como \(B\) é um índice de salto, \(C(B-1)=C(B)-B\), assim como \(T(t-1)=T(t)-t\). Logo, para cada fluxo, basta tomar o menor dos desvios aos dois vizinhos. A aritmética da varredura usa inteiros, e o registro conserva todos os empates. [Fonte Go](margem_inteira_da_fronteira.go)

A execução em uma thread levou 40,05 segundos. A contagem de primos, a soma superior final e os estados inferiores nas pontas concordam com a varredura anterior. O controle direto gera as listas de prefixos por Eratóstenes e as inverte separadamente. As cinco faixas pequenas reproduziram todos os mínimos e empates, inclusive \(Y=28\), o único zero simultâneo de \([2,25]\). [Controle pequeno](margem_inteira_da_fronteira_teste.json), [Varredura anterior](repeticoes_da_fronteira_E.json)

Uma segunda implementação percorreu a faixa integral e obteve os mesmos três mínimos únicos, com os mesmos índices, vizinhos e desvios. Ela usa a mesma biblioteca de crivo e as mesmas âncoras, guardando os valores exatos dos dois vizinhos enquanto o primeiro programa guarda a folga ao extremo superior. [Fonte da auditoria independente](auditoria_minimos_fronteira.go), [Resultado da auditoria independente](auditoria_minimos_fronteira.json) · [Controle por enumeração direta](auditoria_minimos_fronteira_teste.ps1) · [Resultados do controle](auditoria_minimos_fronteira_teste.json)

Para cada uma das três testemunhas, `primesum` 1.8 recalculou \(P(p)\) e \(P(B)\) pelos algoritmos Deléglise–Rivat e Lagarias–Miller–Odlyzko, e \(P(B-1)\) por Deléglise–Rivat. Esses resultados reproduziram os quatro vizinhos e os desvios em todos os pontos. [Verificação das testemunhas](margem_inteira_da_fronteira_verificado.json)

## Reprodução

No Windows amd64, compile com `go build -o margem_inteira_da_fronteira.exe margem_inteira_da_fronteira.go`. Execute `margem_inteira_da_fronteira.exe -dll CAMINHO_DLL -output margem_inteira_da_fronteira.json` com o diretório da DLL no `PATH`. Use `python verificar_margem_inteira_da_fronteira.py small --dll CAMINHO_DLL` para o controle pequeno e `python verificar_margem_inteira_da_fronteira.py frontier --primesum CAMINHO_PRIMESUM` para os minimizadores da fronteira. Os arquivos são procurados ao lado do verificador, com opções `--artifacts-dir`, `--scanner`, `--go-source` e `--comparison` para outras localizações. [Verificador Python](verificar_margem_inteira_da_fronteira.py)
