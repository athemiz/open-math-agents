# Somas primas exatas nas quatro direções restantes

O certificado [primitive_50m.json](../primitive_50m.json) fornece quatro direções primitivas restantes com massa complementar primitiva até \(50\,000\,000\). Para uma linha \((d,h,s)\), escreva \(c=d+2h\). Qualquer encontro dessa linha precisa satisfazer
\[
 2t+1=d g,\qquad 2B+1=c g,\qquad 2p+1=s g
\]
com \(g\) positivo e ímpar. Do encontro inferior \(C(B)=T(t)\) segue
\[
 P(B)=\frac{c^2-d^2}{8}g^2=\frac{h(d+h)}2 g^2 .
\]
O cálculo comparou essa massa necessária com a soma prima real nos **2.452.715 valores ímpares de \(g\)** permitidos. As quatro direções falham na igualdade inferior em todos os pontos.

| \(d,h,s\) | \(g\) ímpares testados | Menor diferença absoluta da soma necessária |
| --- | ---: | ---: |
| \(2573,21,14807\) | 347.275 | 24.911.272.614.192.801.184 |
| \(2491,19,14799\) | 1.103.771 | 863.477.493.398.480.520.440 |
| \(2933,23,17199\) | 585.569 | 223.068.817.957.485.520.417 |
| \(3135,25,18239\) | 416.100 | 94.091.596.960.319.216.180 |

## Janela inteira

Os limites de \(\log B\) e \(\log p\) são certificados separadamente a partir de \(2P(B)/(B+1/2)^2=1-d^2/c^2\) e \((2P(p)+1/4)/(p+1/2)^2=d^2/s^2\). O verificador usa as funções `lower_log` e `endpoint_log`, que aplicam os limites analíticos às funções das somas centradas. Os intervalos de \(g\) resultam da intersecção das duas janelas para \((2B+1)/c\) e \((2p+1)/s\). Para exponenciar cada extremo, usamos uma grade inteira com passo \(10^{-45}\), uma série com 45 termos no argumento dividido por 256 e oito quadraturas com arredondamento dirigido. O resto no argumento reduzido é menor que \(2/46!\). Assim os arredondamentos incluem todos os candidatos ímpares. [Limites analíticos das duas somas](../three_centers.py) · [Conversão inteira](check_real_rays.py)

## Crivo e controle independente

Sejam \(B_{\min},B_{\max}\) os extremos inteiros gerados pelos \(g\) ímpares. Deléglise–Rivat calcula \(P(B_{\min}-1)\) para a âncora. O crivo segmentado percorre os primos entre \(B_{\min}\) e \(B_{\max}\), acumula suas somas em 128 bits e compara cada posição da progressão com \(h(d+h)g^2/2\) por aritmética inteira. O comprimento máximo de uma janela é cerca de 2,8 bilhões de posições. Deléglise–Rivat também recalcula \(P(B_{\max})\) e a massa no ponto de menor discrepância de cada linha para comparação com as somas acumuladas. Lagarias–Miller–Odlyzko concordou na âncora, na ponta final e no ponto de menor discrepância da linha \(d=2573\), além de um controle imediatamente antes dessa janela. O certificado identifica quais massas foram verificadas por cada método. O teste inclui três progressões pequenas, com as massas e a contagem de sinais também obtidas por divisão direta. [Crivo segmentado](scan_rays.c) · [Certificado das quatro direções](real_50m.json)

## Reprodução

Para Windows, com as instalações de Lean, libprimesieve 12.18 e primesum 1.8 já disponíveis no diretório de pesquisa, use as raízes locais de Lean e libprimesieve nas variáveis `$LeanRoot` e `$PrimeRoot`. Execute deste diretório. Em Linux, compile com `cc -O3 -fPIC -shared scan_rays.c -lprimesieve -o scan_rays.so` e informe a biblioteca e o executável com `--library` e `--primesum`. Acrescente `--audit-lmo 2573` para repetir a auditoria de Lagarias–Miller–Odlyzko.

```powershell
& "$LeanRoot/bin/clang.exe" -O3 -march=native -Wall -Wextra -Werror -ffreestanding -shared `
    '-Wl,--entry,scan_entry' -isystem "$LeanRoot/include/clang" "-I$PrimeRoot/include" `
    scan_rays.c "$PrimeRoot/lib/libprimesieve.dll.a" -o scan_rays.dll
python -B check_real_rays.py
```
