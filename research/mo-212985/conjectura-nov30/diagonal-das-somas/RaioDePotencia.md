# Afastamento racional e janela de tamanho potência nos reflexos

Seja \(Y=P(p)=C(B)\) uma diagonal genuína, com \(B\) o último não primo, \(L=\log B\). Na notação dos [postos refletidos](PostosDosPrefixosRefletidos.md), um deslocamento \(j\ne0\) dá uma igualdade entre um bloco superior com \(h=|j|\) primos e um inferior com \(k=|\pi(r_j)-\pi(B)|\) primos. Os blocos partem de \(p,B\) em sentidos opostos. Valem duas restrições adicionais.

## O erro quando a razão dos comprimentos é prescrita

Se os blocos só têm primos ímpares e \(B\) é composto, então
\[
 hp-kB\ \ge h(h-1)+k^2\quad (j<0),\qquad
 kB-hp\ \ge h(h+1)+k^2\quad (j>0).
\]
Com \(j<0\), a soma superior é no máximo \(hp-2(0+1+\cdots+(h-1))\); a inferior é pelo menos \(kB+1+3+\cdots+(2k-1)\). Para \(j>0\), a superior é pelo menos \(hp+2(1+\cdots+h)\) e a inferior é no máximo \(kB-1-3-\cdots-(2k-1)\). A diferença estrita do primo inferior para \(B\) nos dois sentidos usa que \(B\) é composto.

Em particular, com \(a/b=k/h\) reduzida, \(h=mb,\ k=ma\). Toda realização exige
\[
                  |bp-aB|\ge m(a^2+b^2)-b.
\]
Isso permite excluir até o primeiro reflexo em certas diagonais. Tome uma fração positiva reduzida \(a/b\) e \(1\le J\le L^{5/4}\), para \(L>31.4\). Se
\[
  |p/B-a/b|+2.37L^{-5/2}<1/(bJ),\qquad |bp-aB|<a^2+b^2-b,
\]
então nenhum posto \(0<|j|\le J\) tem reflexo primo. De fato, pela primeira desigualdade e pela estimativa dos postos refletidos, a separação de frações de denominadores \(h,b\) obriga \(k/h=a/b\). A segunda desigualdade impede essa razão. O critério usa os próprios \(B,p\), independentemente da quadratura de \(8P(p)+1\).

Há um reforço conforme a paridade de \(a,b\). Como \(k\equiv h\bmod2\), se \(a,b\) são ambos ímpares, \(bk-ah\) é par e a primeira desigualdade pode usar \(2/(bJ)\). Se têm paridades distintas, a igualdade de razões exige \(m\) par. Nesse caso a segunda desigualdade pode usar \(2(a^2+b^2)-b\).

## Uma janela assintótica maior

Suponha que para algum \(1/2<\theta<1\), em todo \(x\) suficientemente grande haja \(\gg x^\theta/\log x\) primos entre \(x-x^\theta\) e \(x\). Existe uma constante \(c_\theta>0\) tal que, para toda diagonal com \(B\) suficientemente grande, há no máximo um reflexo não central na janela
\[
                |j|\le c_\theta B^{(1-\theta)/2}L^{-1/4}.
\]
Isso dá, em particular, a janela \(|j|\le B^{6/25-\varepsilon}\) para todo \(0<\varepsilon<6/25\) e \(B\) suficientemente grande em função de \(\varepsilon\). Aplica-se o teorema 2 de Runbo Li com o expoente de comprimento \(\theta=0.52+\delta\), onde \(0<\delta<2\varepsilon\) é suficientemente pequeno. A estimativa clássica de Baker, Harman e Pintz fornece também o expoente \(19/80-\varepsilon\). A janela explícita anterior não exige uma constante de altura implícita. [Li, teorema 2](https://arxiv.org/html/2308.04458#S1) · [Baker, Harman e Pintz, conclusão da demonstração](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31).

Para a prova, considere \(J=c_\theta B^{(1-\theta)/2}L^{-1/4}\). Em cada lado de um centro grande \(x\), o intervalo de raio \(2x^\theta+2\) contém \(\gg x^\theta/\log x\) primos. À direita basta aplicar a hipótese em \(\lfloor x+2x^\theta\rfloor\), à esquerda em \(\lfloor x\rfloor\); descartar um extremo perde no máximo um primo. Como \(p\asymp B\sqrt L\), os \(J\) primos nos dois sentidos a partir de \(p\) estão em \(p+O(p^\theta)\). Cada bloco superior tem massa \(O(Jp)\). Os primos no intervalo de raio \(2B^\theta+2\) em cada lado de \(B\) têm massa total \(\gg B^{1+\theta}/L\), que supera \(Jp\) para \(B\) grande. Assim, quando o reflexo existe, todos os termos do bloco inferior estão em \(B+O(B^\theta)\).

Comparar as médias dos blocos fornece uniformemente
\[
      \frac{k}{h}=\frac{p}{B}
       + O\!\left(\frac pB\left(p^{\theta-1}+B^{\theta-1}\right)\right)
       =\frac pB+O\!\left(\sqrt L\,B^{\theta-1}\right).
\]
Para dois reflexos as razões são estritamente distintas pela ordem das médias dos blocos. A paridade dos comprimentos também dá separação pelo menos \(2/\operatorname{lcm}(h_1,h_2)\ge2/J^2\). Para \(c_\theta\) suficientemente pequeno isso excede a diferença permitida pela estimativa. Prova-se assim a restrição a um reflexo não central. Nenhuma dessas restrições impõe que uma diagonal possua reflexo adicional, nem exclui sozinha um encontro triplo isolado.
