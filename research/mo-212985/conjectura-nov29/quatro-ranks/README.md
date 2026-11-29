# Unicidade com até quatro não primos por primo

Sejam $i$ e $j$ os números de termos dos prefixos de primos e de não primos positivos, incluindo 1 entre os não primos. Entre os valores das três somas do enunciado, o único com $j\le 4i$ é **28**, em qualquer altura. O teorema em Lean é `OMA.S_mo_212985.FourRanks.official_four_to_one`. [Teorema](FourToOne.lean)

## Cota da contagem prima

A estimativa formal anterior para $\psi$ parte de uma combinação de cinco logaritmos de fatoriais. Ela permite obter $\theta(x)\le 1.11x+5000$ para todo $x\in\mathbb{N}$. Com $\log 2>0.693147180$, segue a cota

$$
\theta(x)\le (1.602x+7214)\log 2.
$$

Se $\pi(x)$ conta os primos até $x$, cada primo acima de $2^m$ contribui pelo menos $m\log 2$ para $\theta(x)$. Logo

$$
1000m\,\pi(x)\le 1602x+7214000+1000m\,\pi(2^m).
$$

Para $1\le k\le29$, a tabela usa a cota trivial $2^k+1$ ou aplica essa desigualdade com $1\le m<k$. A soma das 29 cotas $U_k$ para $\pi(2^k)$ é $77\,876\,337$. Cada entrada é certificada por aritmética inteira.

Para cada primo $p$, a diferença $29\log 2-\log p$ é no máximo $\log 2$ vezes o número de inteiros $1\le k\le29$ tais que $p\le2^k$. Somando sobre os primos até $x$, obtemos

$$
29\,\pi(x)\le 1.602x+7214+\sum_{k=1}^{29} U_k .
$$

Multiplicando por $18/29$ vem $18\,\pi(x)\le x+18\cdot 2\,690\,000$. A mesma cota vale quando se contam apenas os primos estritamente menores que $x$. [Estimativa para $\psi$](FourRanksTheta.lean) · [Contagem](FourRanksCount.lean)

O trecho de Lean para a estimativa de $\psi$ adapta a contribuição de @caa1982 para o problema 399 de Erdős. O projeto de origem publica os arquivos Lean sob Apache-2.0. O arquivo adaptado conserva o crédito e o aviso de copyright e descreve as alterações. [Prova de origem](https://github.com/lefttosolve2/open-math-agents/blob/219894edccabea9beaf1f240b66099629a7d2308/proofs/Erdos399.erdos_399.variants.sum_two_squares.lean#L81-L507) · [Licença](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE) · [Aviso](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE)

## Da contagem aos prefixos

Escreva $P_i$ e $C_j$ para as somas dos primeiros $i$ primos e $j$ não primos positivos. Aplicando a cota de contagem abaixo de cada termo e somando os resultados, quando $P_i=C_j$ obtemos

$$
17i^2-j^2\le 5\,380\,001(17i+j).
$$

Se $j\le4i$ e $i>0$, resulta $i\le112\,980\,021$, $j\le451\,920\,084$ e

$$
C_j\le j(j+1)\le 204\,231\,762\,774\,487\,140 .
$$

O certificado Lean anterior cobre os valores comuns às três somas até $210\,306\,232\,365\,867\,099$. [Cotas de ranks](FourToOne.lean) · [Certificado anterior](../../excesso-zero-nov29/lean/AuditBeyondSixthRounded.lean)

## Reprodução

Primeiro prepare os objetos do certificado conforme sua reprodução e os quatro módulos de ranks com `replay_rank_proof.py`. No layout de trabalho, execute `./replay.ps1` nesta pasta. O script compila os três módulos com Lean 4.33.1 e imprime os axiomas da cota de contagem e dos teoremas de ranks. [Reprodução do certificado](../../excesso-zero-nov29/lean/Reproduction.md) · [Reprodução dos ranks](../ranks/ThreeToOne.md#reproduction)

Em um checkout com os objetos em outras pastas, os mesmos parâmetros funcionam no PowerShell para Windows e no `pwsh` para Linux.

```powershell
./replay.ps1 -DependencyRoot /caminho/para/objetos-da-cadeia -OutputDirectory /caminho/para/saida `
  -Lean /caminho/para/lean -Mathlib /caminho/para/mathlib `
  -RankObjects /caminho/para/objetos-ranks -CertificateObjects /caminho/para/objetos-certificado
```

`-DependencyRoot` deve conter as bibliotecas da cadeia anterior nas subpastas esperadas pelo certificado. `-RankObjects` aponta para a saída de `replay_rank_proof.py` e `-CertificateObjects` para os objetos do certificado de arredondamento. Use `-Only FourRanksCount` ou `-Only FourToOne` quando os módulos anteriores já estiverem compilados no diretório de saída.

O objeto `OMAStatements/S_mo_212985.olean` usado por `BaseDaProva.lean` vem do enunciado aceito. No layout de trabalho, o objeto fica em `.lake/build/lib/lean` da Mathlib. [Enunciado aceito](https://github.com/lefttosolve2/open-math-agents/pull/12158)
