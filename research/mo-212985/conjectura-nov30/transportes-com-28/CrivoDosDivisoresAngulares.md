# Primos divisores com caráter angular não trivial

Seja \(p\equiv7,9\pmod{16}\) primo e \(h\) um inteiro ímpar. Ponha
\[
 T_p=p-\left(\frac{-1}{p}\right),\qquad
 \chi_p(z)=\left(z/\bar z\right)^{T_p/4}\pmod p
 \quad\text{em }\mathbb Z[i]/(p),\quad p\nmid N(z).
\]
Para qualquer \(0<\delta<1/(2\beta_2)\), com \(\beta_2=4.2664\ldots\) o limite do crivo inferior de dimensão dois, valem as seguintes conclusões, uniformemente em \(h\), para \(p\) suficientemente grande.

- Há \(\gg_\delta p/(\log p)^3\) primos \(R\in[p/3,p/2]\) para os quais algum primo \(q\equiv1\pmod4\), \(q>p^\delta\), \(q\ne p\), divide \((R^2+h^2)((R-p)^2+h^2)\) e satisfaz \(\chi_p(\pi_q)\ne1\), onde \(N(\pi_q)=q\).
- Há \(\gg_\delta p^\delta/(\log p)^2\) primos \(q\) distintos assim obtidos.

Pode-se tomar \(\delta=1/9\), ou \(\delta=7/60\), para o qual \(1/(2\delta)=30/7>4.267\). Num possível encontro da conjectura, toma-se \(h=2t+1\), logo \(h^2=X\). A afirmação também vale para todos os demais \(h\) ímpares.

## O divisor gaussiano

No caso inerte, \(\mathbb Z[i]/(p)\) é o corpo de ordem \(p^2\). No caso cindido, é o produto de dois corpos de ordem \(p\), com a conjugação trocando os fatores. Em ambos os casos o grupo de unidades de norma um tem ordem \(T_p\). Portanto \(\chi_p\) é multiplicativo, toma valores cuja quarta potência é um, e \(\chi_p(\bar z)=\chi_p(z)^{-1}\). As unidades gaussianas têm caráter um, pois \(z/\bar z\) vale \(1\) ou \(-1\) para elas e \(T_p/4\equiv2\pmod4\). Para o primo gaussiano de norma dois,
\[
                  \chi_p(1+i)=i^{T_p/4}=-1.
\]
Os primos racionais inertes distintos de \(p\) têm caráter um, pois são iguais aos seus conjugados.

Para \(R\in[p/3,p/2]\) primo, ponha \(z_R=R+ih\), \(w_R=R-p+ih\). Essas duas classes são iguais módulo \(p\). Excetuem-se as no máximo duas soluções \(R\) de \(R^2+h^2\equiv0\pmod p\), após o que ambas as normas são coprimas a \(p\). Como \(R\) e \(h\) são ímpares, \(N(z_R)\equiv2\pmod8\) e \(N(w_R)\) é ímpar. Assim \(1+i\) aparece uma vez na fatoração de \(z_R\) e zero vezes na de \(w_R\). Se todo primo gaussiano cindido dessas fatorações tivesse caráter um, teríamos \(\chi_p(z_R)=-1\) e \(\chi_p(w_R)=1\), contrariando a congruência. Um divisor cindido de caráter diferente de um fornece o \(q\) desejado. A propriedade independe da escolha do associado e do conjugado de \(\pi_q\).

## As classes proibidas e os restos do crivo

Escreva \(F(R)=(R^2+h^2)((R-p)^2+h^2)\), \(I=(p/3,p/2]\) e \(H=\operatorname{li}(p/2)-\operatorname{li}(p/3)\asymp p/\log p\). A base do crivo é o multiconjunto dos \(F(R)\) com \(R\in I\) primo. Crivamos pelos primos cindidos \(q\equiv1\pmod4\) abaixo de \(y=2p^\delta\). Para tais primos, conte apenas as raízes reduzidas de \(F\) módulo \(q\), pois todos os primos da base excedem \(y\). Seja \(\nu(q)\) essa contagem. Para \(q\ge13\), vale \(\nu(q)\le4<q-1\).

Em \(q=5\), vale uniformemente \(\nu(5)\le3\). Se \(5\mid h\), as únicas raízes possíveis são \(0\) e \(p\). Se \(5\nmid h\), as duas duplas de raízes são \(\{a,-a\}\) e \(\{p+a,p-a\}\), com \(a=2h\pmod5\) não nulo. Como \(p\ne5\), a classe de \(p\) é uma das quatro classes \(\pm a,\pm2a\). No primeiro caso a segunda dupla contém zero. No segundo as duas duplas têm pelo menos uma classe em comum.

Para \(d\) quadrado livre suportado nos primos crivados, ponha \(\nu(d)=\prod_{q\mid d}\nu(q)\) e \(g(d)=\nu(d)/\varphi(d)\). O teorema chinês dos restos dá exatamente \(\nu(d)\) classes reduzidas. Com \(A_d=\#\{R\in I : R\text{ primo},\ d\mid F(R)\}\), temos
\[
 A_d=H g(d)+r(d),\qquad |r(d)|\le4^{\omega(d)} E(d),
\]
onde
\[
 E(d)=\max_{(b,d)=1}
 \left|\pi(p/2;d,b)-\pi(p/3;d,b)-H/\varphi(d)\right|.
\]
Bombieri–Vinogradov nos dois extremos dá \(\sum_{d<D}E(d)\ll_A p(\log p)^{-A}\) para \(D=p^{1/2}/(\log p)^{C(A)}\). A estimativa trivial \(E(d)\ll p/\varphi(d)\) segue de contar inteiros na classe e usar \(d<D<p\). Assim, mesmo com o peso \(4^{\omega(d)}\) do resto na versão de Diamond–Halberstam–Richert,
\[
\begin{aligned}
 \sum_{\substack{d<D\\d\mid\prod_{q<y,\ q\equiv1\ (4)}q}}
       4^{\omega(d)}|r(d)|
 &\le \sum_{d<D}\mu^2(d)16^{\omega(d)}E(d)\\
 &\le \left(\sum_{d<D}E(d)\right)^{1/2}
       \left(p\,O\!\left(\sum_{d<D}\frac{\mu^2(d)256^{\omega(d)}}{\varphi(d)}\right)\right)^{1/2}\\
 &\ll_A p(\log p)^{(256-A)/2}.
\end{aligned}
\]
Na última linha, use \(\prod_{q<D}(1+256/(q-1))\ll(\log p)^{256}\). Por exemplo, \(A=270\) dá erro \(O(p/(\log p)^7)\). Toda a dependência de \(h\) fica nas escolhas das classes reduzidas, absorvidas pelos máximos de \(E(d)\). [Forma de Bombieri–Vinogradov, equação (1.1)](https://arxiv.org/pdf/2510.10853) · [Crivo DHR, equação (20)](https://arxiv.org/pdf/1812.11280)

## Dimensão dois e multiplicidade de cada divisor

O limite \(g(q)\le4/(q-1)\) para \(q\ge13\) e \(g(5)\le3/4\) dão, uniformemente em \(h,p\),
\[
 \prod_{w\le q<z,\ q\equiv1\ (4)}(1-g(q))^{-1}
 \le \left(\frac{\log z}{\log w}\right)^2
             \left(1+\frac{C_0}{\log w}\right)\qquad(2\le w\le z).
\]
Para \(w\ge13\), tome logaritmos, use \(-\log(1-g(q))\le4/q+O(1/q^2)\), e some os recíprocos de primos de classe um módulo quatro por somação parcial com o teorema dos números primos nessa progressão fixa. A soma é \(\tfrac12\log(\log z/\log w)+O(1/\log w)\). Para \(2\le w<13\), o único fator adicional possível é o de cinco, limitado por quatro, e basta aumentar \(C_0\). Em particular \(V(y)=\prod_{q<y,\ q\equiv1\ (4)}(1-g(q))\gg(\log y)^{-2}\).

O crivo inferior de Diamond–Halberstam–Richert dá a cota \(HV(y)(f_2(\log D/\log y)-o(1))\) menos o erro ponderado acima. O argumento de \(f_2\) tende a \(1/(2\delta)>\beta_2\), onde \(f_2\) é positiva e contínua. Portanto sobrevivem \(\gg_\delta p/(\log p)^3\) primos \(R\). Retire as no máximo duas raízes módulo \(p\) que atrapalham a definição de \(\chi_p\). Para cada sobrevivente restante, a fatoração gaussiana fornece um \(q\ne p\), e a condição de sobrevivência garante \(q\ge y>p^\delta\). [Diamond e Halberstam, Teorema 9.1](https://www.cambridge.org/core/books/abs/higherdimensional-sieve-method/sieve-method-for-1/5A00D3EA4C00B3B10D3CB8521D68D10C) · [Tabela 17.1 do limite de crivo](https://www.cambridge.org/core/books/abs/higherdimensional-sieve-method/parameters-of-and/6A8B340BB4C663DF58BA5B08FAF9F420) · [Forma explícita para dimensão dois, equação (6.11)](https://arxiv.org/pdf/2510.10853)

Se \(y\le q\le p^{1/2}\), cada classe raiz que contém um primo de \(I\) é reduzida, pois \(q<p/3\) para \(p\) grande. Por Brun–Titchmarsh, as no máximo quatro classes contêm ao todo \(O(p/(q\log p))=O(p^{1-\delta}/\log p)\) desses primos. Se \(q>p^{1/2}\), a contagem de todos os inteiros de \(I\) nas quatro classes dá \(O(1+p/q)=O(p^{1/2})\), menor que \(p^{1-\delta}/\log p\) para \(p\) grande. Atribuindo um divisor angular a cada \(R\), obtemos pelo menos \(\gg_\delta p^\delta/(\log p)^2\) divisores distintos. [Montgomery e Vaughan, equação (1.12)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

A conclusão produz testemunhas de caráter não trivial também quando \(X\) é quadrado. Qualquer exclusão de um encontro triplo exige outra propriedade que torne essas testemunhas incompatíveis com o encontro.
