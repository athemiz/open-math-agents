# Defeito quadrático no produto dos prefixos

Escreva \(T(n)=n(n+1)/2\), \(P(x)=\sum_{q\le x,\ q\,\mathrm{primo}}q\) e \(C(x)=T(x)-P(x)\). Suponha que \(Y=P(p)=C(B)>0\), com \(p\) primo e \(B\ge4\) não primo. Ponha \(V=T(B)=P(B)+P(p)\) e calcule os inteiros

\[
A=\left\lceil\sqrt{16VY}\right\rceil,
\qquad D=2(V+Y)-A=\left\lfloor 2(\sqrt V-\sqrt Y)^2\right\rfloor.
\]

**Se \(Y\) é triangular, \(D\) é um quadrado positivo. Se \(D=h^2>0\), o único candidato triangular é \(T(B-h)\)** e o déficit obedece

\[
0\le T(B-h)-Y<\frac{B-h+1}{2h}.
\]

Assim, depois do teste quadrático, uma única congruência \(Y\equiv T(B-h)\pmod M\) com \(M\ge (B-h+1)/(2h)\) decide a igualdade exata. Em cortes genuínos grandes, \(h\sim B/(2\log B)\), e basta \(M=O(\log B)\). Há também um teste exato direto, \(A\equiv B\pmod{2B+1}\), que dispensa calcular a raiz de \(D\).

O teste com \(D\) exclui 11 das 12 sobreposições não triangulares conhecidas. A exceção \(Y=5\) fica uma unidade abaixo de \(T(3)=6\), portanto a congruência módulo 2 a elimina. A condição testa as próprias somas dos dois prefixos. Não há uma demonstração de que toda sobreposição desconhecida viole o teste. [Catálogo e limites da busca](../intersecoes-distantes/README.md)

## Identidades e arredondamento

Ponha \(m=\lfloor B/2\rfloor\). O 1 e os pares \(4,6,\ldots,2m\) já dão \(C(B)\ge m(m+1)-1\ge T(m)\). Como \(P(B)>0\), temos \(T(m)\le Y<V\). A aritmética que segue vale para qualquer inteiro nessa faixa, mesmo sem a sobreposição genuína.

Para \(m\le t<B\) defina \(Y_0=T(t)\), \(h=B-t\) e \(A_0=(2B+1)t+B\). A multiplicação dos dois fatores \(A_0-h=2t(B+1)\) e \(A_0+h=2B(t+1)\) dá a primeira identidade. A segunda vem da expansão.

\[
A_0^2-16VY_0=h^2,\qquad 2(V+Y_0)-A_0=h^2.
\]

Temos \(0<h\le t+1\le 2t\) e \(h^2\le 4t^2\le4Bt<2A_0-1\). Portanto \((A_0-1)^2<16VY_0<A_0^2\). O arredondamento é para cima, com \(A(Y_0)=A_0\), e \(D(Y_0)=h^2\). Em particular, \(P(p)(P(p)+P(B))\) tem parte livre de quadrados diferente de 1 em todo encontro triplo. O afastamento da raiz até o inteiro seguinte é exatamente

\[
A_0-4\sqrt{VY_0}=\frac{h^2}{A_0+4\sqrt{VY_0}}.
\]

Pelo teorema dos números primos e somação parcial, \(P(B)\sim B^2/(2\log B)\). No encontro verdadeiro, \(Y_0=V-P(B)\sim V\) e \(2P(B)=h(B+t+1)\), de modo que o afastamento é \((1+o(1))/(16(\log B)^2)\).

O teste direto segue porque \(A(Y)\) aumenta estritamente nos inteiros \(1\le Y\le V\). De fato, para \(Y<V\), o incremento da raiz antes do teto é \(4\sqrt V/(\sqrt{Y+1}+\sqrt Y)>2\). O intervalo de \(A(T(m))\) a \(A(V)=4V\) contém, na classe de \(B\) módulo \(2B+1\), precisamente os centros \(A(T(t))=(2B+1)t+B\) de \(m\le t\le B\). A igualdade do centro implica a igualdade da massa, pela injetividade. [Identidades inteiras em Lean](CoupledSquareDefect.lean)

## O déficit depois de passar no teste quadrático

Escreva \(G(y)=2(\sqrt V-\sqrt y)^2\). Se \(D(Y)=h^2>0\), então \(h\le \sqrt{G(Y)}<B+1/2-m\). Logo \(t=B-h\) está entre \(m\) e \(B-1\). A igualdade \(D(Y)=D(T(t))\) também implica \(Y\le T(t)\). Para ver o sentido dessa desigualdade, considere qualquer inteiro \(e\) com \(1\le e\le V-Y_0\). A variação a partir da identidade do produto é

\[
16V(Y_0+e)-(A_0+2e)^2=-h^2+4eh(2B+1)-4e^2>0.
\]

De fato \(2e\le h(B+t+1)<h(2B+1)\) e \(2(2B+1)>h\). Portanto \(A(Y_0+e)>A_0+2e\), e \(D(Y_0+e)\le h^2-1\). Isso dá a desigualdade desejada.

Agora, para \(r=Y_0-Y>0\), a racionalização dá

\[
G(Y)-G(Y_0)=\left(\frac{4\sqrt V}{\sqrt{Y_0}+\sqrt Y}-2\right)r
\ge 2\left(\sqrt{V/Y_0}-1\right)r
> \frac{2h}{t+1}r.
\]

A última desigualdade usa \(\sqrt{B(B+1)/(t(t+1))}>(B+1)/(t+1)\). Como \(G(Y)<h^2+1\) e \(G(Y_0)>h^2\), segue \(r<(t+1)/(2h)\). Para \(r=0\) o limite é imediato. Em sobreposições genuínas, \(\sqrt{G(Y)}=2P(B)/(\sqrt{2V}+\sqrt{2Y})\sim B/(2\log B)\), e \(0\le\sqrt{G(Y)}-h<1\) quando o teste passa. Isso justifica o tamanho logarítmico do módulo sem supor triangularidade.

## Aplicação ao primeiro salto de um alvo inferior

Comece agora com \(Y_0=C(B)=T(t)\) e tome \(W=P(p)\) no primeiro primo que alcança \(Y_0\). Use \(V=T(B)\) e compute \(D(W)\) com esse \(V\), mesmo quando \(V\ne P(B)+W\). Se \(Y_0\le W\le V\), temos

\[
D(W)=(B-t)^2\quad\Longleftrightarrow\quad W=Y_0.
\]

Quando \(W>V\), a desigualdade \(Y_0<V\) já exclui a igualdade desejada. O teste \(D(W)=(B-t)^2\) sozinho pode então passar, pois \(G\) volta a crescer além de \(V\). Por exemplo, os dados artificiais \(B=9\), \(t=7\), \(W=66\) dão \(V=45\) e \(D(W)=4\). O caso \(W=V\) dá \(D(W)=0\) e está incluído na equivalência. Esta forma usa a igualdade inferior para fixar \(h\) e garante que qualquer excesso inteiro positivo reduz o defeito por pelo menos uma unidade enquanto \(W\le V\).

## Auditoria inteira

O cálculo usa \(A=1+\operatorname{isqrt}(16VY-1)\) e uma segunda implementação por busca binária, que compara o candidato \(a\) com \(\lceil16VY/a\rceil\). As 13 sobreposições recebem as duas avaliações. O caso \(Y=71\,208\) tinha passado no teste quadrático módulo \(2B(B+1)\). Aqui \(B=414\), \(D=1377\) e \(37^2<1377<38^2\). No encontro \(Y=28\), \(B=9\) e \(D=4\). A tabela completa é produzida pelo programa. [Teste modular anterior](../../cross248_adjacent_moduli.md) · [Entrada com as 13 sobreposições](../../auditoria_normas_a154587.json) · [Verificador](check_coupled_defect.py)

O programa recupera as 19 somas superiores dos encontros inferiores conhecidos com excesso positivo a partir dos prefixos vizinhos e dos intervalos assinados. Nos 19 casos verifica primeiro \(P(p)-p<Y_0<P(p)\le V\), depois a queda estrita de \(D\). Os controles artificiais percorrem 244.117 massas para o teste quadrático e 46.992 casos para o excesso. Também incluem cortes de 91 algarismos, incrementos de 1 e o extremo \(W=V\). A execução com `--primesum` refez as duas somas em cada uma das 13 sobreposições com Deléglise–Rivat e Lagarias–Miller–Odlyzko, em 52 avaliações diretas. [Âncoras da verificação inferior](../testemunhas-de-um-prefixo/certificate.json) · [Saída da auditoria](audit.json)

```text
python -B check_coupled_defect.py --primesum /path/to/primesum
```

Compile o módulo `CoupledSquareDefect.lean` com Lean 4.33.1 e a biblioteca compilada de Mathlib no caminho de busca. A formalização cobre as duas identidades inteiras e a identidade do excesso. Os passos de arredondamento e as desigualdades são demonstrados acima e conferidos em aritmética inteira pelos controles finitos.
