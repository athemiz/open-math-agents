# Exclusão do denominador reduzido 31

Se \(B>36\,200\,000\,000\,000\) é o último termo de um prefixo de não primos com \(C(B)=T(t)\), então

\[
\frac{B}{\gcd(B,2t+1)}\ne31.
\]

Junto com a cobertura anterior e a cota inferior 31 para o denominador reduzido, a exclusão força denominador pelo menos 32 em um eventual segundo encontro triplo. O cálculo usa somente o corte inferior. [Cobertura anterior](../../ContinuousCoverage36200.md) · [Cota para o denominador](../raio/RayConstraints.md) · [Desigualdades explícitas para a razão](../../excesso-zero-nov29/sinal-exato/PotenciaPrimaInferior.md)

## Localização certificada

Escreva \(g=\gcd(B,2t+1)\). Se \(B=31g\), então \(g\) é ímpar e \(2t+1=(62-k)g\), com \(1\le k\le61\), pois \(0\le t<B\). A identidade do encontro inferior dá

\[
8P(B)=(2B+1)^2-(2t+1)^2=k(124-k)g^2+124g+1 .
\]

Logo, com \(v=k(124-k)/3844<1\), tem-se

\[
\frac{T(B)}{P(B)}=\frac{B^2+B}{vB^2+B+1/4}<\frac1v .
\]

Se \(k\ge2\), essa razão é menor que \(3844/244<16\), enquanto a cota de Axler dá \(T(B)/P(B)>\log B-0.52>30\). Assim \(k=1\), e o candidato tem \(B\equiv31\pmod {62}\) e

\[
P(B)=Q(B),\qquad Q(x)=\frac{c x^2}{2}+\frac{x}{2}+\frac18,\qquad
c=\frac{123}{3844}.
\]

Para essa expressão,

\[
0<\frac1c-\frac{T(B)}{Q(B)}
=\frac{(1-c)B+1/4}{c(cB^2+B+1/4)}
<\frac{2}{c^2B}<10^{-4}.
\]

As cotas \(\log B-0.52<T(B)/P(B)<\log B-0.50\) agora implicam

\[
\frac1c+\frac12-10^{-4}<\log B<\frac1c+\frac{13}{25}.
\]

Os limites racionais de logaritmo em [verify.py](verify.py) verificam que isso implica \(61\cdot10^{12}<B<63\cdot10^{12}\). O cálculo usa a série de \(2\operatorname{atanh}((x-1)/(x+1))\), com \(x\) reduzido a \([1,2]\), e majora a cauda por uma série geométrica. [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

Fixe \(a=62\,133\,500\,000\,000\). Os dois algoritmos de soma de primos de Deléglise–Rivat e Lagarias–Miller–Odlyzko dão \(P(a)=61\,765\,119\,245\,371\,927\,617\,577\,737\). O verificador confirma exatamente \(|P(a)-Q(a)|<13\cdot10^{18}\).

Ponha \(w(x)=x/\log x\), \(E(x)=\theta(x)-x\), onde \(\theta(x)=\sum_{p\le x}\log p\). Para \(u<v\) no intervalo \([61\cdot10^{12},63\cdot10^{12}]\), somação parcial dá

\[
P(v)-P(u)-\int_u^v w(s)\,ds
=w(v)E(v)-w(u)E(u)-\int_u^v w'(s)E(s)\,ds.
\]

Pelo Teorema 2 de Büthe, \(-1.95\sqrt{63\cdot10^{12}}\le E(x)\le0\) em todo esse intervalo. Como \(w'>0\) e \(w(u)+\int_u^v w'=w(v)\), os termos à direita formam a diferença entre dois valores no mesmo intervalo de comprimento \(1.95\sqrt{63\cdot10^{12}}\,w(v)\). Com \(\sqrt{63\cdot10^{12}}<8\cdot10^6\) e \(\log v>31\), esse comprimento é menor que \(32\cdot10^{18}\). [Büthe, Teorema 2, (1.6) e (1.7)](https://arxiv.org/pdf/1511.02032#page=2)

Assim, para \(G(x)=P(a)+\int_a^x w(s)\,ds-Q(x)\), vale \(|G(x)-(P(x)-Q(x))|<32\cdot10^{18}\). O verificador comprova \(\log(61\cdot10^{12})>31.74\) e \(61\cdot10^{12}(c-1/31.74)>30\cdot10^9\), logo \(G'(x)=w(x)-cx-1/2<-30\cdot10^9\). Em um zero de \(P(B)-Q(B)\), segue que \(|G(B)-G(a)|<45\cdot10^{18}\), portanto \(|B-a|<1\,500\,000\,000\). O intervalo fechado que cobre todos os candidatos é

\[
\boxed{[62\,132\,000\,000\,000,\ 62\,135\,000\,000\,000]}.
\]

## Enumeração exata

No intervalo certificado, [scan.c](scan.c) percorre os primos com libprimesieve. Para todo \(B\equiv31\bmod62\) compara \(8P(B)\) com \(123g^2+124g+1\), em inteiros de 128 bits. Foram testados **48.387.097 cortes** e enumerados **94.453.851 primos**, sem igualdade. A enumeração em duas metades reproduziu as somas e contagens de todos os três pontos de controle calculadas com `primesum` e `primecount`. O menor desvio em valor absoluto de \(8P(B)-(123g^2+124g+1)\) foi \(661\,985\,737\,568\), em \(B=62\,133\,099\,051\,893\). Uma nova consulta direta de `primesum` confirmou esse desvio. [Registro numérico](report.json)

O [segundo crivo](audit.go) usa Eratóstenes segmentado em Go, sem libprimesieve. Ele verifica separadamente a cobertura dos cortes, as somas, as contagens, os sinais e os menores desvios. [Saída da verificação independente](audit.log)

## Reprodução

No Windows, aponte `$ray` para a pasta desta nota. As variáveis `$PrimeRoot` e `$LeanRoot` indicam a instalação UCRT64 de libprimesieve e a instalação de Lean com clang. Use os caminhos dos executáveis locais em `$PrimeSum` e `$PrimeCount`.

```powershell
& "$ray/build-windows.ps1" -PrimeRoot $PrimeRoot -LeanRoot $LeanRoot
python -B "$ray/verify.py" --primesum $PrimeSum --primecount $PrimeCount --primesieve-dir "$PrimeRoot/bin" --out "$ray/report.json"
go run "$ray/audit.go" -record "$ray/report.json"
```

Em Linux com libprimesieve, compile com `cc -O3 -shared -fPIC scan.c -lprimesieve -o scan.so` na pasta da nota e passe `--dll ./scan.so` ao verificador Python. Cada consulta externa tem limite de 60 segundos. A opção `--audit-lmo` recalcula também as duas somas nos extremos do intervalo final por Lagarias–Miller–Odlyzko.
