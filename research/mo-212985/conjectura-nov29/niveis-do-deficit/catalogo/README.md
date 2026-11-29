# O teste de divisibilidade nos encontros inferiores do catálogo

Dos 20 encontros inferiores catalogados com valor maior que 1, **apenas 28 passa no teste módulo $p$**. Os outros 19 têm excesso positivo e produto de resto não nulo. A linha $T(1)=C(1)=1$ fica fora da amostra, pois é menor que a primeira soma prima positiva. O resultado diz respeito aos cortes do catálogo. [Catálogo dos encontros inferiores](../../../cobertura_36t.json) · [Critério geral](../IntegerLevels.md)

Para cada par $(B,t)$, o primo $p$ termina o primeiro prefixo primo de massa $Y\ge T(t)$. Com $E=Y-T(t)$, o termo conjugado do nível tem índice $2B-1-t$. A diferença entre sua triangular e $T(t)$ é $B(2B-1-2t)$, e o produto testado é

$$
 E\left(E-B(2B-1-2t)\right)\bmod p.
$$

Um crivo de Eratóstenes fornece os divisores de teste até a raiz quadrada do maior corte. A verificação confirma que cada $B$ é composto e cada $p$ é primo. As rotinas Deléglise–Rivat e Lagarias–Miller–Odlyzko calculam separadamente cada uma das 40 somas primas nos cortes $B$ e $p$. As duas rotinas devolvem os mesmos inteiros. Para cada linha, o verificador demonstra $T(B)-P(B)=T(t)$, verifica $P(p)-p<T(t)\le P(p)$ e só depois calcula o produto. Como $0\le E<p$, um falso sobrevivente teria $E>0$ e o fator conjugado nulo módulo $p$. O relatório registra os dois fatores e o resto em cada linha. [Verificador](check_catalog.py) · [Relatório inteiro](catalog.json)

Execute na pasta deste relatório, com `primesum` 1.8 disponível. Se necessário, informe o caminho com `--primesum` e a localização do catálogo com `--catalog`.

```sh
python -B check_catalog.py
```
