# Segundo salto da soma prima e extensão da unicidade

Denote por `T(t)`, `C(B)` e `P(p)` as somas até os cortes `t`, `B` e `p` dos inteiros positivos, dos inteiros positivos não primos e dos primos, respectivamente. O encontro de `C` e `T` no corte 58.350.828 é

```text
C(58.350.828) = T(56.646.153) = 1.604.393.353.172.781
```

`Aggregate240SecondBracket` prova que 245.648.639 é primo e verifica os dois cortes adjacentes que cercam o valor.

| Corte | P |
| ---: | ---: |
| 245.648.638 | 1.604.393.249.513.685 |
| 245.648.639 | 1.604.393.495.162.324 |

`AfterSecond.second_skipped` aplica `AfterFirst.strict_prime_gap` e exclui o valor do conjunto oficial `primeSums`. `AfterSecond.certified_through_prime_jump` usa a mesma lacuna para estender a unicidade de 28 até **1.604.393.495.162.323**, inclusive.

`AfterSecond.no_new_lower_pair` verifica quatro cortes compostos consecutivos a partir de 58.350.829. Os três primeiros prefixos caem em três intervalos entre triangulares consecutivos, e o quarto fornece a barreira superior pela monotonicidade de `C`.

| Corte B | C(B) | Triangulares que cercam C(B) |
| ---: | ---: | :--- |
| 58.350.829 | 1.604.393.411.523.610 | `T(56.646.154)`, `T(56.646.155)` |
| 58.350.830 | 1.604.393.469.874.440 | `T(56.646.155)`, `T(56.646.156)` |
| 58.350.831 | 1.604.393.528.225.271 | `T(56.646.156)`, `T(56.646.157)` |
| 58.350.832 | 1.604.393.586.576.103 | Barreira superior |

Com isso, `AfterSecond.certified_interval` prova que **28 é o único valor comum até 1.604.393.586.576.102**, inclusive. O enunciado irrestrito permanece em aberto.

## Âncoras e reprodução

O certificado estende o teorema `aggregate_first_endpoint` de `Aggregate234FirstEndpoint`, com `P(173.297.087) = 813.577.727.542.343`, através de 276 blocos. A mesma tabela de crivo de raio 16.384 vale para todos os blocos. O último bloco tem 261.952 posições e seu contexto completo de 262.144 posições termina abaixo de 16.385². O gerador segmenta o crivo de Eratóstenes e confere cada extremidade com `primesum` 1.8, usando Deléglise–Rivat e Lagarias–Miller–Odlyzko independentemente. As somas conferidas, incluindo `P(245.648.638)`, estão no manifesto.

O núcleo do Lean verifica as diferenças de cada bloco com `SomaDaMascaraPrima` e `TabelaParaSomasAgregadas`. Cada módulo independente aceita a soma inicial como hipótese. `Aggregate240SecondEndpoint` liga as seis implicações à âncora provada, descarregando todas as hipóteses. `Aggregate240SecondBracket` prova o passo final de um primo, obtendo o prefixo anterior a partir da diferença. `Aggregate240CertifiedInterval` importa o intervalo oficial anterior de `CertificadoDepoisDoEncontro` e verifica a aplicação da lacuna e os quatro cortes compostos.

Na raiz do espaço de trabalho, use estes comandos com PowerShell 7. São necessários Lean 4.33.1, seus módulos Mathlib já compilados e as dependências Lean existentes em `work`, `work/lean-ate-2a26`, `work/aggregate234_first_endpoint`, `work/lean-lower-factors` e `work/lean-after-first`. Os caminhos dos executáveis e Mathlib são configuráveis por `--primesum` no gerador, `-Lean` e `-Mathlib` no compilador, e `--lean` e `--mathlib` na auditoria. O Python 3.12 executa os scripts diretamente ou pelo `uv` mostrado aqui.

```powershell
uv --no-cache run --offline python work/aggregate240_manifest.py work/aggregate240_second_endpoint --primesum work/primesum-1.8/primesum.exe --parts 6
& work/aggregate240_compile.ps1 -Workers 3 -PartsOnly *>&1 | Tee-Object -FilePath work/aggregate240_second_endpoint/parts_build.log
& work/aggregate240_compile.ps1 -FinalOnly *>&1 | Tee-Object -FilePath work/aggregate240_second_endpoint/final_build.log
uv --no-cache run --offline python work/aggregate240_build_record.py work/aggregate240_second_endpoint
```

`manifest.json` contém os hashes SHA-256 das seis partes geradas e do módulo de ligação. `build_record.json` registra a versão do Lean, a revisão Mathlib, os tempos, os hashes das fontes e dos objetos desta prova e das dependências diretas selecionadas, e a auditoria de axiomas. Cada worker executa o Lean com uma thread. A auditoria aceita apenas `propext`, `Classical.choice` e `Quot.sound`.

A execução registrada usou 257,399 segundos de parede para as seis partes, com três workers. A ligação, a lacuna prima e o intervalo levaram 39,823, 41,575 e 41,443 segundos, respectivamente. As 21 consultas de axiomas foram aprovadas nos nove módulos compilados.
