# MO-212985 e o 13º caso da família X = 28a²

A seção 125 de `resultado-parcial.txt` excluía os índices 2 a 12 da família com os dados de `quadrados_de_28.json`. Seu primeiro candidato em aberto era o índice 13 da recorrência de Pell $(15+\sqrt{224})^n=u_n+a_n\sqrt{224}$, com $t_n=(u_n-1)/2$ e $X_n=T(t_n)=28a_n^2$. Para $n=13$, obtém-se $a_{13}=524975073320681101$, $t_{13}=3928553721925035847$ e $X_{13}=7716767173025525941682359207080021628$.

Sejam $P(b)=\sum_{p\le b}p$ e $C(b)=b(b+1)/2-P(b)$, incluindo 1 na soma dos não primos. Para $B=3975806887682051691=3\cdot1325268962560683897$, o certificado dá

```text
P(B)    =  186753031044495252469780899192424258
C(B−1)  = 7716767173025525940642708828564529637
X₁₃     = 7716767173025525941682359207080021628
C(B)    = 7716767173025525944618515716246581328
```

Como $C$ é não decrescente, a desigualdade estrita $C(B-1)<X_{13}<C(B)$ exclui o índice 13. Assim, qualquer segunda solução da família teria $n\ge14$, $t\ge117725514040791821024$ e $X\ge6929648328084336097937255424247420114800$.

## Reprodução

O primeiro cálculo de Deleglise–Rivat obteve $P(A)=186753031048382335250977880608293342$ para $A=3975806887723900000$. Em $(B,A]$, o `primesieve` e um pré-crivo seguido por Miller–Rabin determinístico contaram separadamente 977684 primos e somaram 3887082781196981415869084. A diferença fornece $P(B)$. O cálculo direto em $B$ confirmou o mesmo inteiro em 353,389 s. Ele usa a mesma implementação de Deleglise–Rivat com `-a18`, uma partição distinta da padrão usada em $A$. [Primesum](https://github.com/kimwalisch/primesum) · [Limite de Sorenson e Webster](https://doi.org/10.1090/mcom/3134)

Deixe `reproduzir-pell13.ps1` e `pell-bracket.go` na mesma pasta e execute no PowerShell 7 com Go, `primesum` e `primesieve` instalados.

```powershell
./reproduzir-pell13.ps1 -Primesum (Get-Command primesum).Source -Primesieve (Get-Command primesieve).Source
```

O registro dos dois crivos contém as somas e as contagens exatas. O Lean verifica a transição do índice 12 para os índices 13 e 14, o fator de \(B\) e a exclusão supondo o valor calculado de \(P(B)\). A tabela de Pell e a auditoria conjunta cobrem os índices anteriores. [Dois crivos](pell13-bracket.json) · [Soma direta no corte](pell13-cutoff-a18.stdout.txt) · [Dedução em Lean](Pell13.lean) · [Auditoria da família](../pell-values-nov29/PellPrefixValues.md)
