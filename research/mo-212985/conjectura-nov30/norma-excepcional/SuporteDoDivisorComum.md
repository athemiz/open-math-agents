# Restrições ao divisor comum na exceção 31

Considere um encontro \(Y=T(t)=C(B)=P(p)\) com terminal primo \(p\) e \(L=\log B>31.4\). Escreva \(U=P(B)\) e tome um dos prefixos primos adjacentes, \(W=Y-\epsilon m\). Use \(\epsilon=1,\ m=p\) para o prefixo anterior, ou \(\epsilon=-1\) e \(m\) igual ao sucessor primo de \(p\) para o posterior. Suponha que \((8W+1)(8(W+U)+1)\) seja quadrado. Como na [redução pela norma](../norma-do-candidato/CofatorDaNorma.md), ponha \(x=2t+1,\ y=2B+1,\ g=\gcd(x,y),\ D=\gcd(8W+1,U)\) e escreva \(8W+1=Du^2,\ 8(W+U)+1=Dv^2\), com \(u,v\) ímpares positivos e coprimos. Aqui \(D\equiv1\bmod8\) e \(D\) pode conter quadrados.

No caso \(V_0=U/(Dg^2)=31\), as somas primas genuínas impõem

\[
 D>5\,380\,000\,000,\qquad g>73\,364,\qquad
 \frac{D}{\ell^{v_\ell(D)}}\ge1160\quad\text{para todo primo }\ell.
\]

Assim, \(D\) não pode ser uma potência prima. Uma segunda restrição, de resíduos quadráticos, também exclui famílias com os dois fatores primários de \(D\) arbitrariamente grandes.

## Cofator de uma potência prima

Defina

\[
 a=\frac{B-t}{g},\quad b=\frac{B+t+1}{g},\quad
 r=\frac{v-u}{2},\quad s=\frac{v+u}{2}.
\]

Os pares \((a,b)\) e \((r,s)\) são coprimos, com paridades opostas. As equações do caso 31 dão

\[
 ab=62D,\quad rs=62g^2,\quad rb-sa=16\epsilon.
\]

Com efeito, \(ab=2U/g^2\), \(rs=(v^2-u^2)/4\) e \(xv-yu=2g(rb-sa)=32g\epsilon\). Por \(u=s-r\), \(x=g(b-a)\), \(U= g^2ab/2\) e \(x^2-Du^2=8m\epsilon\), temos

\[
 \frac{(s/r-1)^2}{4s/r}=\rho,\qquad
 \frac{(b/a-1)^2}{4b/a}=\rho+\epsilon\frac mU,\qquad
 \rho=\frac{u^2}{8(U/D)}.
\]

A [faixa analítica certificada](NormaExcepcional31.md) é \(63.94541350<\rho<63.94541396\), com \(64<L<70\). As mesmas cotas dão \(m/U<2.1L^{3/2}e^{-L}<10^{-20}\), usando \(m<1.05B\sqrt L\), \(U>B^2/(2L)\) e \(e^{64}>10^{27}\). A função \((z-1)^2/(4z)\) é crescente para \(z>1\). Comparação racional nos extremos dá

\[
 257.77777468960 < \frac sr,\frac ba < 257.77777652965 < \frac{2320}{9}.
\]

Logo \(1\le2320a-9b < (2779360/10^{11})a\), de modo que \(a\ge35980\), e a mesma conta dá \(r\ge35980\). Substituindo em \(D=ab/62\) e \(g^2=rs/62\) vêm as duas primeiras cotas.

Fixe um primo \(\ell\) e ponha \(d=D/\ell^{v_\ell(D)}\). Pela coprimalidade, algum entre \(a,b\) divide \(62d\). Se \(d\le1159\), a cota \(b>257a\ge257\cdot35980\) força \(a\mid62d\). Se \(\gcd(a,62)\le31\), teríamos \(a\le31d\le35929\). Portanto \(a=62c\) com \(c\mid d\) e \(c\ge581\). Como \(2c>1159\), segue que \(c=d\) e \(b=\ell^{v_\ell(D)}\). Por outro lado,

\[
 1\le2320a-9b<\frac{2779360}{10^{11}}\,62\cdot1159<2 .
\]

Assim \(b=(143840c-1)/9\), \(c\equiv5\bmod9\) e \(b\equiv7\bmod8\). Como \(D=cb\equiv1\bmod8\), obtemos \(c\equiv23\bmod72\). Restam oito valores \(c=599,671,743,815,887,959,1031,1103\). Nos oito casos \(b\) se decompõe em dois inteiros coprimos maiores que 1. O [verificador com aritmética racional](check_common_divisor_support.py) confere os extremos, as desigualdades inteiras e as oito decomposições.

## A condição quadrática do determinante

Como \(rb-sa=16\epsilon\), a potência de 2 de \(rs\) e a de \(ab\) têm a mesma posição, enquanto as potências de 31 têm posições opostas. Para \(e,f\in\{0,1\}\), escreva

\[
\begin{aligned}
 r&=2^e31^f r_0^2,& s&=2^{1-e}31^{1-f}s_0^2,\\
 a&=2^e31^{1-f}d_1,& b&=2^{1-e}31^f d_2.
\end{aligned}
\]

Isso é possível porque \(rs=62g^2\) com \(r,s\) coprimos. Temos \(d_1d_2=D\) e \(\gcd(d_1,d_2)=1\). Com \(A=31^f r_0,\ E=31^{1-f}s_0\), a identidade do determinante vira

\[
 d_2 A^2-d_1 E^2=8\epsilon,\qquad 31\mid AE .
\]

Se \(D\) fosse quadrado, \(d_1,d_2\) seriam quadrados. Os inteiros positivos ímpares \(\sqrt{d_2}A,\sqrt{d_1}E\) teriam diferença de quadrados de módulo 8, logo seriam 3 e 1 em alguma ordem, incompatíveis com \(31\mid AE\). A mesma equação fornece as condições com o símbolo de Legendre

\[
 \left(\frac{2\epsilon d_2}{\ell}\right)=1\quad(\ell\mid d_1),\qquad
 \left(\frac{-2\epsilon d_1}{\ell}\right)=1\quad(\ell\mid d_2).
\]

Em particular, se algum primo \(\ell\mid D\) satisfaz \(\ell\equiv5\bmod8\) e todos os demais primos de valuação ímpar em \(D\) são resíduos quadráticos módulo \(\ell\), então \(D\) é impossível. O fator entre \(d_1,d_2\) que não contém \(\ell\) é resíduo módulo \(\ell\), e tanto \(2\) quanto \(-2\) são não resíduos. Isso exclui, por exemplo, \(D=5^{2j+1}29^{2k+1}\) para quaisquer \(j,k\ge0\), pois \(29\equiv4\bmod5\).

As condições permitem um teste linear para qualquer \(D\) fatorado. Para cada primo \(\ell_i\mid D\), seja \(z_i=0\) se \(\ell_i\mid d_1\), \(z_i=1\) se \(\ell_i\mid d_2\), e seja \(e_i\) a paridade de \(v_{\ell_i}(D)\). Com \([Q]\) igual a 1 quando \(Q\) é verdadeira e a 0 caso contrário, o sistema necessário sobre \(\mathbb F_2\) é

\[
 \sum_{j\ne i}e_j
 \left[\left(\frac{\ell_j}{\ell_i}\right)=-1\right]\,(z_i+z_j)
 +\left[\left(\frac{-1}{\ell_i}\right)=-1\right]z_i
 =\left[\left(\frac{2\epsilon}{\ell_i}\right)=-1\right].
\]

Se todos os primos de valuação ímpar são \(1\bmod4\), ligue dois desses primos quando forem não resíduos quadráticos um do outro. Pela reciprocidade quadrática, somar as equações em uma componente cancela cada aresta duas vezes. Cada componente precisa conter um número par de primos \(5\bmod8\).

A equação também relaciona \(D\) e \(g\). Para cada primo \(\lambda\mid g\), e também para \(\lambda=31\) se \(31\nmid D\), exatamente um entre \(A,E\) é divisível por \(\lambda\). Como \(\gcd(\lambda,D)=1\), a exigência é \(\left(\frac{-2\epsilon d_1}{\lambda}\right)=1\) se \(\lambda\mid A\) ou \(\left(\frac{2\epsilon d_2}{\lambda}\right)=1\) se \(\lambda\mid E\). O produto dos dois símbolos é \(\left(\frac{-D}{\lambda}\right)\). Com \(w_\lambda=1\) se \(\lambda\mid A\) e \(w_\lambda=0\) se \(\lambda\mid E\), isso acrescenta a equação linear

\[
 \sum_j e_j\left[\left(\frac{\ell_j}{\lambda}\right)=-1\right]z_j
 +\left[\left(\frac{-D}{\lambda}\right)=-1\right]w_\lambda
 =\left[\left(\frac{2\epsilon}{\lambda}\right)=-1\right].
\]

Por exemplo, se \(5\mid g\) e todo primo de valuação ímpar em \(D\) é \(1\) ou \(4\bmod5\), então ambos os símbolos são \(-1\) e o caso é impossível. A mesma obstrução vale para qualquer \(\lambda\mid g\) com \(\lambda\equiv5\bmod8\) quando aqueles primos são resíduos quadráticos módulo \(\lambda\).
