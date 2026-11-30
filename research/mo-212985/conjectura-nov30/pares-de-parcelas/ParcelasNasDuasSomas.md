# Uma proporção positiva de parcelas denuncia toda diagonal falsa em altura grande

Suponha \(S=P(p)=C(B)\), onde \(P\) soma os primos, \(C(B)=B(B+1)/2-P(B)\), e escreva \(U=P(B)\), \(X=8S+1\) e \(V=X+8U=(2B+1)^2\). Um encontro triplo exige que \(X\) seja quadrado. Há um teste uniforme que usa primos presentes nas duas somas originais.

**Teorema.** Existem constantes absolutas \(B_0,c>0\). Para \(B\ge B_0\), ponha \(H=64\,\log_3 B\,\log_4 B\), usando logaritmos naturais iterados, e tome os primos \(d\equiv1\bmod4\) em \((H,2H]\). Se \(S\) for triangular, cada par desses \(d\) com um primo \(B<R\le2B\) fornece a representação inteira
\[
             V+dXR^2=(2B+1)^2+d\big((2t+1)R\big)^2,\qquad S=T(t).
\]
Se \(S\) não for triangular, **pelo menos uma fração \(c\) dos primos \(d\)** tem a seguinte propriedade: para cada um desses \(d\), **pelo menos uma fração \(c\) dos primos \(R\)** produz um inteiro \(V+dXR^2\) de valoração exatamente 1 em algum primo \(\ell\) com \((-d/\ell)=-1\). Esse inteiro não é sequer norma de um elemento de \(\mathbb Q(\sqrt{-d})\). O limiar e as frações são uniformes em \(X,U\), inclusive no tamanho da parte livre de quadrados de \(X\). Vale \(2H<B\) e \(2B<p\) nas alturas consideradas. Assim \(d\) é uma parcela efetiva de \(P(B)\) e \(R\) uma parcela efetiva de \(P(p)-P(B)\). [Estimativas para os cortes](../divisores-nos-centros/DoisDivisoresNaTravessia.md).

Também há um teste com **uma única parcela superior**. Para uma fração positiva dos primos \(B<R\le 2B\) em qualquer diagonal falsa suficientemente grande, o inteiro
\[
              R\big[X+(V-X)R\big]
\]
tem valoração 1 em algum primo inerte de \(\mathbb Q(\sqrt{R(R-1)})\). Em um encontro verdadeiro ele é sempre a norma explícita \((R\sqrt V)^2-R(R-1)(\sqrt X)^2\). Neste teste o corpo varia com \(R\).

Em qualquer dos dois testes, a obstrução local usa apenas o seguinte fato. Se \((D/\ell)=-1\), a valoração de \(a^2-Db^2\) para \(a,b\) racionais, com norma não nula, é \(2\min(v_\ell(a),v_\ell(b))\). Ao dividir pela menor potência quadrada de \(\ell\), os resíduos não se cancelam.

## Não resíduos que continuam disponíveis após excluir divisores das massas

A prova vale para qualquer \(1<X\ll B^2,\ X\equiv1\bmod8\) não quadrado, com \(V=(2B+1)^2\), \(0<V-X\ll B^2\). Escreva \(X=s^2m\), com \(m>1\) livre de quadrados. Então \(m\equiv1\bmod8\). O caráter primitivo \(\chi=(m/\cdot)\) tem condutor ímpar livre de quadrados \(m\ll B^2\). Ponha \(Q=2XV(V-X)\) multiplicado por todos os primos até uma constante absoluta fixada adiante. Assim \(m\mid Q\) e \(Q\le B^{O(1)}\). Tome \(x=B^{51/100}\) e \(y=B^{2/5}\).

Uniformemente nesses parâmetros, Burgess dá
\[
      \sum_{n\le x,\ (n,Q)=1}\chi(n)=o\big(x\varphi(Q)/Q\big).
\]
De fato, por Möbius, some sobre \(e\mid Q\) com peso \(\mu(e)\chi(e)\) a soma não mascarada até \(x/e\). Se \(e>B^{1/200}\), o valor absoluto total é \(\le x\,\tau(Q)B^{-1/200}\). Nos demais termos o comprimento \(N\ge B^{101/200}\) excede a escala \(m^{1/4}\) por uma potência fixa de \(B\). A forma de Burgess \(N^{1-1/k}m^{(k+1)/(4k^2)+\epsilon}\), válida para condutor livre de cubos, poupa \(B^{-\eta}\) sobre \(N\) com algum \(\eta>0\): escolha \(k>200\) fixo, depois \(\epsilon>0\) suficientemente pequeno. Use \(\tau(Q)=B^{o(1)}\) e \(\varphi(Q)/Q\gg1/\log\log B\). O mesmo argumento cobre condutor pequeno. Portanto metade, a menos de \(o(1)\) da fração, dos inteiros coprimos a \(Q\) até \(x\) tem caráter negativo. [Estimativas de Burgess e condutores, Pollack, §2](https://arxiv.org/pdf/1508.05035).

Dos inteiros coprimos, a fração com algum fator primo maior que \(y\) é no máximo \(11/40+o(1)\). Escreva \(n=kq\), \(q>y\). Contando primeiro os possíveis \(q\) pelo teorema dos números primos, a cota superior é
\[
 \frac{(1+o(1))x}{\log y}
       \sum_{k\le x/y,\ (k,Q)=1}\frac1k .
\]
Para \(Y=x/y=B^{11/100}\), inclusão e exclusão na soma harmônica dá
\[
 \sum_{k\le Y,\ (k,Q)=1}\frac1k
 =\frac{\varphi(Q)}Q\left(\log Y+\gamma+
             \sum_{q\mid Q,\ q\ {\rm primo}}\frac{\log q}{q-1}\right)
        +O(\tau(Q)\log(2QY)/Y).
\]
Isso segue de \(\sum_{e\mid Q}\mu(e)H_{\lfloor Y/e\rfloor}/e\), estendendo os termos principais também aos divisores \(e>Y\). A soma de correção é \(o(\log B)\): separe os primos em \(\log B\), use a soma harmônica de \(\log n/n\) abaixo e \(\log Q\) acima. Segue a fração enunciada pois \(\log(x/y)/\log y=11/40\).

Restam pelo menos \((9/40-o(1))x\varphi(Q)/Q\) inteiros negativos coprimos contendo um fator primo \(\ell\le y\) com \(\chi(\ell)=-1\). Para cada \(\ell\nmid Q\), a quantidade de múltiplos coprimos é \(x\varphi(Q)/(\ell Q)+O(\tau(Q))\); o erro somado até \(y\) é desprezível. Em particular
\[
          \sum_{\substack{\ell\le y,\ \ell\nmid Q\\(X/\ell)=-1}}\frac1\ell
                  \ \ge\ 9/40-o(1).                                      \tag{1}
\]
Esta cota, que é uma soma de recíprocos e não apenas existência de um primo, permite remover os módulos ruins da distribuição de \(R\).

## Passagem a primos verdadeiros no intervalo superior

Pelo teorema de Bombieri–Vinogradov, os primos \(\ell\le y\) para os quais **alguma** classe reduzida contém menos de \(B/(2(\ell-1)\log B)\) primos de \((B,2B]\) têm soma dos recíprocos \(o(1)\). De fato, tal módulo tem erro máximo \(\gg B/(\ell\log B)\) frente à integral logarítmica no intervalo. O somatório desses erros até \(B^{2/5}\) é \(O_A(B/(\log B)^A)\) para todo \(A\) fixo. [Bombieri, *On the large sieve*](https://doi.org/10.1112/S0025579300005313).

Pelo [lema dos pequenos campos](CamposPequenos.md), também se podem eliminar módulos de massa recíproca \(o(1)\) para que em cada \(\ell\) restante ao menos um quarto dos pequenos \(d\) tenha \((-d/\ell)=-1\). Escolha por (1) um subconjunto finito dos módulos restantes com soma de recíprocos entre \(1/10\) e \(1/5\), aumentando a constante de primos excluídos em \(Q\) se necessário. Por média, uma fração absoluta dos \(d\) tem massa recíproca \(\gg1\) nos módulos inertes desse subconjunto.

Fixe tal \(d\). Para cada módulo inerte ali, \(V+dXR^2=0\bmod\ell\) tem duas raízes simples não nulas, pois \((-d/\ell)=(X/\ell)=-1\), \(\ell\nmid V\) e \(V\) é quadrado. Escolha uma raiz; entre suas elevações módulo \(\ell^2\) uma única mantém a igualdade. Brun–Titchmarsh dá \(O(B/(\ell^2\log B))\) primos nessa elevação pois \(\ell^2\le B^{4/5}\). Retirando essa classe e usando a exclusão dos primos pequenos na definição de \(Q\), restam \(\gg B/(\ell\log B)\) primos de valoração 1. [Montgomery e Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708).

Se \(J(R)\) conta os módulos que certificam \(R\), então \(\sum_R J(R)\gg B/\log B\). Para dois módulos distintos a interseção das classes escolhidas é uma única classe reduzida módulo \(\ell_1\ell_2\le B^{4/5}\). Brun–Titchmarsh dá \(O(B/(\ell_1\ell_2\log B))\) primos. A cota análoga para cada classe simples e a soma limitada dos recíprocos dão \(\sum_R J(R)^2\ll B/\log B\). Cauchy–Schwarz fornece \(\#\{R:J(R)>0\}\gg B/\log B\), uniformemente no \(d\) escolhido.

Para o teste de uma única parcela, use os mesmos módulos bons de (1) sem a filtragem em \(d\). Tome a classe \(R=-X/(V-X)\bmod\ell\); ela evita 0 e 1. Nessa classe \(R(R-1)=XV/(V-X)^2\bmod\ell\), um não resíduo. Como \(X+(V-X)R\) é linear de inclinação invertível, também há uma única elevação que anula módulo \(\ell^2\). Valem os mesmos momentos e a mesma proporção de \(R\). Como \(R\) é unidade em \(\ell\), a multiplicação por \(R\) preserva a valoração.

Assim, em altura grande um novo encontro teria de passar em todos esses testes, enquanto qualquer falha de triangularidade aparece numa proporção uniforme de parcelas efetivas. Ainda é necessário provar que em toda diagonal genuína depois de 28 pelo menos um dos testes falha. A demonstração da proporção acima supõe \(X\) não quadrado para acionar (1).

A demonstração formaliza em Lean a implicação usada nos certificados. Nos onze encontros arquivados acima de 28, o primo inferior 5 basta. Um critério separado usa os fatores de \(2B+1\) para detectar a obstrução diretamente. [Certificados dos onze cortes](Controles.md) · [Identidades e obstrução em Lean](NormasDasParcelas.lean) · [Critério dos divisores do corte](DivisorDoCorte.md)
