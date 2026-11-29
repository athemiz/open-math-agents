# Cobertura contínua após o sexto bloco

O Lean certifica que 28 é o único valor comum até **210306232365867099**, inclusive. O novo certificado cobre os cortes inteiros no intervalo $(663471690,665568842]$. A cadeia parte da unicidade até 208981195057696006 e usa o estado já verificado com âncora 663438922. [Cadeia anterior](../../SingletonThroughSixth.md) · [Auditoria final](AuditBeyondSixthRounded.log)

| Corte | Soma dos primos | Soma dos não primos |
|---:|---:|---:|
| 663471690 | 11116146989767888 | 208981195057696007 |
| 664520266 | 11150417087012508 | 209643175207603003 |
| 665568842 | 11184710123205133 | 210306231930189770 |

As duas peças geradas têm 1048576 posições cada. A tabela contém os primos até 25798, o raio que basta para os oito blocos do crivo. Entre dois primos, com soma $P$ fixa, um valor triangular exige $h(2B+1-h)=2P$ com $h=B-t$. O kernel verifica as máscaras dos blocos, o vínculo entre as máscaras e as lacunas primas, e todos os fatores necessários. No total são 103177 novas parcelas primas e 49708 candidatos a fator. [Manifesto](manifest.json)

A transferência usa `FifthBoundary.extend_over_clear_cutoffs` e importa `AuditAfterSixthBlock`. O ponto inicial do novo estado preserva os cortes já excluídos no piloto anterior, fechando a junção em valor. Pela monotonicidade da soma não prima, a prova alcança o inteiro imediatamente anterior a $C(665568842)$, ou 210306231930189769. A importação também enuncia o limite de 210000000000000000. [Transferência](BeyondSixthCoverage.lean) · [Auditoria](AuditBeyondSixthCoverage.lean)

Para o arredondamento final, $T(648546423)=210306231717320676$ e $T(648546424)=210306232365867100$. O limite obtido pelo crivo cai estritamente entre esses valores. A aplicação de `PrimePrefixWindows.pad_window` e `extend_singleton` às definições oficiais estende a unicidade até **210306232365867099**, um ganho de 435677330 inteiros. [Módulo de arredondamento](AuditBeyondSixthRounded.lean) · [Manifesto de arredondamento](rounding_manifest.json)

Uma conferência separada usou `primesieve` para os primos locais e testou diretamente o discriminante $8C(B)+1$ em 1993975 cortes não primos. Nenhum foi triangular. Deléglise–Rivat e Lagarias–Miller–Odlyzko concordaram nas duas pontas. Essas conferências usam métodos numéricos diferentes do teste dos fatores do kernel. [Conferência independente](cross_check.json)

Com os objetos Lean da cadeia anterior disponíveis, execute da raiz da pesquisa.

```powershell
python -B excesso-zero-nov29/lean/generate.py
python -B excesso-zero-nov29/lean/build.py --resume
python -B excesso-zero-nov29/lean/build.py --rounding-only --resume
python -B excesso-zero-nov29/lean/cross_check.py --primesum /caminho/para/primesum --primesieve /caminho/para/primesieve
```

O gerador reutiliza o codificador da faixa inferior do sexto encontro. O build limita a execução a dois processos Lean com um trabalhador cada e registra as somas SHA-256 dos objetos. As importações de auditoria listam apenas `propext`, `Classical.choice` e `Quot.sound`. [Build da extensão](build_record.json) · [Build do arredondamento](rounding_build_record.json)
