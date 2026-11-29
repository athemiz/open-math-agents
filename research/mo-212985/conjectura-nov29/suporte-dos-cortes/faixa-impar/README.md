# Faixa finita para produto primitivo ímpar

Seja $Y=T(t)=P(p)=C(B)>0$ um encontro genuíno e $G=\gcd(2B+1,2t+1,2p+1)$. Divida $B-t,B+t+1,p-t,p+t+1$ por $G$ e escreva $(h,J,D,E)$ para os quatro fatores. Para $h\in\{1,2\}$ e $Q=P(B)C(p)/G^4=hJDE/4$ ímpar, a varredura exclui todo encontro com no máximo dois divisores primos de $Q$ e $116h<J\le2^{28}$. Nenhuma direção sobreviveu às condições necessárias sobre os próprios fatores. [Resultado até $2^{28}$](odd-2p28.json) · [Resultado até $2^{26}$](odd-2p26.json)

## Por que a enumeração cobre as direções

Os pares $h,J$ e $D,E$ têm paridades opostas. Como $Q$ é ímpar, cada membro par tem valuação diádica um. Logo $J\equiv2\pmod4$ para $h=1$ e $J$ é ímpar para $h=2$. A identidade $h+E=J+D$, junto da primitividade, impede qualquer primo de dividir três fatores. Como a parte ímpar de $J$ é maior que $1$, os fatores superiores não podem ambos ter as duas bases. Assim um deles tem forma $L=q^i$ ou $2q^i$, com $q$ primo ímpar. Podemos sempre escolher esse fator com $q\mid J(J-h)$. Se $q\mid J$, isso já vale. Se $q\nmid J$ mas divide ambos os fatores superiores, ele divide $E-D=J-h$. No outro caso, o fator superior restante usa apenas a outra base ímpar, que deve dividir $J$. Como os fatores superiores são maiores que $2J$, suas partes ímpares são maiores que $1$.

O programa obtém os primos candidatos por menores fatores primos de $J$ e, quando a parte ímpar de $J$ tem só uma base, de $J-h$. Para cada potência e coeficiente escolhe $W=L\pm(J-h)$. Ordena $L,W$ como $D<E$ e verifica

\[
 2J<D<E<J\sqrt{J/h},\qquad 2E<3D,\qquad
 1<F:=16hDE/J^3\le 1+3\log(J/h)/(J/h).
\]

São condições das somas genuínas. Em particular $F>1$ decorre de $Y/P(B)\ge (R-2)/4$ e $C(p)/Y-Y/P(B)>3/2$ com $R=J/h$. O teste inteiro relaxa o limite superior usando $\log R<.7\lceil\log_2 R\rceil$. Antes da verificação do suporte final, aplica-se $0<10(16hDE-J^3)\le21hJ^2\lceil\log_2 R\rceil$ e $hE^2<J^3$. Os produtos do crivo são exatos em 128 bits. Por fim são conferidos a valuação diádica restante, o máximo divisor comum e o suporte de $W$. [Estimativas do produto de somas verdadeiras](../TwoOddPrimes.md) · [Geometria dos fatores](../TresPrimosNoProduto.md)

## Contagens e reprodução

| Limite de $J$ | $h$ | $J$ examinados | $J$ com até duas bases ímpares | Tentativas dentro da faixa de $F$ | Direções com suporte exigido |
|---:|---:|---:|---:|---:|---:|
| $2^{26}$ | 1 | 16.777.187 | 7.810.110 | 120 | 0 |
| $2^{26}$ | 2 | 33.554.316 | 15.149.040 | 344 | 0 |
| $2^{28}$ | 1 | 67.108.835 | 29.417.219 | 125 | 0 |
| $2^{28}$ | 2 | 134.217.612 | 57.183.128 | 379 | 0 |

Um controle em Python até 8.192 enumera diretamente todos os inteiros $D$ na faixa necessária de $D(D+J-h)$, com raízes inteiras. Ele testa o suporte de $D$ e $E$ sem usar a existência de um fator que é potência de uma só base. Inspecionou 156.819 pares no caso $h=1$ e 386.796 no caso $h=2$, também sem sobreviventes. [Controle independente](audit_small.py) · [Resultado](audit-8192.json)

Os comandos abaixo reproduzem os certificados a partir desta pasta. O primeiro usa Go 1.21+ e o último usa Python 3.

```sh
go run scan_odd.go -limit 67108864 -out odd-2p26.json
go run scan_odd.go -limit 268435456 -out odd-2p28.json
python -B audit_small.py --out audit-8192.json
```

[Crivo exato em Go](scan_odd.go)
