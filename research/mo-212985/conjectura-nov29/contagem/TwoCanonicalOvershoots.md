# Restos simultâneos perto dos cortes canônicos

Para inteiros positivos, ponha \(T(t)=t(t+1)/2\), \(P(x)=\sum_{p\le x,\ p\ \mathrm{primo}}p\) e \(C(x)=T(x)-P(x)\). A soma \(C\) inclui 1. Para cada pivô inteiro \(t\ge1\), defina os primeiros cortes que atingem ou ultrapassam \(T(t)\) por

\[
 B(t)=\min\{b\ge1:C(b)\ge T(t)\},\qquad
 p(t)=\min\{p\ \mathrm{primo}:P(p)\ge T(t)\}.
\]

O corte \(B(t)\) é não primo, pois \(C\) só aumenta em não primos. Denote por \(p^-\) o primo imediatamente anterior a \(p>2\).

**Proposição.** Fixe \(M\ge2\) e \(r,s\bmod M\). Para cada \(Z\) suficientemente grande há \(\gg_M Z/\log Z\) primos distintos \(p\le Z\) para os quais existem um inteiro \(t\ge1\) e um composto \(b=B(t)+d\), com \(1\le d\le M\), tais que

\[
 P(p^-)<T(t)<C(b)<P(p),\qquad
 C(b)-T(t)\equiv r\pmod M,\qquad
 P(p)-T(t)\equiv s\pmod M .
\]

Os dois excessos são \(O_M(t)\), onde \(t\sim p/\sqrt{\log p}\). O primo \(p\) é o corte canônico para ambos os alvos \(T(t)\) e \(C(b)\). A cota de contagem, válida para todo \(Z\) suficientemente grande, dá densidade inferior positiva em relação ao conjunto dos primos. Em particular, para \(r=s=0\), os dois excessos são múltiplos estritamente positivos de \(M\), ambos de tamanho \(o(p)\).

## Prova

O Teorema 3.3 de Maynard, com comprimento \(M\), classe \(1\bmod M\), \(\epsilon=1/2\) e \(x=Z/2\), dá \(\gg_M Z/\log Z\) inícios \(q_0\le Z/2\) de blocos \(q_0,\ldots,q_{M-1}\) de primos consecutivos, todos \(1\bmod M\). Cada bloco tem diâmetro \(O(\log Z)\), de modo que termina antes de \(Z\) para \(Z\) grande. Pelo teorema dos números primos, podemos descartar \(q_0<\eta_M Z\), com \(\eta_M>0\) suficientemente pequeno, mantendo \(\gg_M Z/\log Z\) inícios. [James Maynard, *Dense clusters of primes in subsets*, Compositio Mathematica 152 (2016), 1517–1554, Teorema 3.3](https://doi.org/10.1112/S0010437X16007296)

Para um primo \(q\), a plataforma de \(q\) é o conjunto de inteiros \(t\) com \(p(t)=q\), ou, equivalentemente, \(P(q^-)<T(t)\le P(q)\) no intervalo de primos em consideração. As \(M\) plataformas de cada bloco formam um intervalo inteiro. Escreva \(X=Z/\sqrt{\log Z}\). Pela estimativa \(P(q)\sim q^2/(2\log q)\), que segue do teorema dos números primos por somação parcial, essas plataformas, inclusive uma margem de \(M+2\) inteiros em cada ponta, ficam em uma faixa fixa \(c_M X\le t\le C_M X\) com \(c_M>0\).

Nessa faixa, há apenas \(O_M(X/\log X)\) passos \(t\to t+1\) em que \(B(t+1)\ne B(t)+1\). Para ver isso, escreva \(J(t)=B(t)-\pi(B(t))\), o posto do não primo \(B(t)\). Primeiro,

\[
  0\le C(B(t))-T(t)<B(t),\qquad
  T(B(t))-T(t)=P(B(t))+O(B(t)).
\]

A estimativa de \(P\) implica \(B(t)\sim t\) e \(B(t)-t=O(t/\log t)\). Com \(\pi(B(t))=O(t/\log t)\), segue \(J(t)=t+O(t/\log t)\). Além disso, \(P(t+1)>t+1\) para \(t\) grande, portanto \(C(t+1)<T(t)\) e \(B(t)>t+1\). O próximo não primo depois de \(B(t)\) acrescenta mais que \(t+1=T(t+1)-T(t)\). Assim \(J(t+1)-J(t)\) é zero ou um. O número de passos com incremento zero é \(O_M(X/\log X)\) por telescopagem de \(J\) na faixa. Se o incremento é um e \(B(t+1)>B(t)+1\), o corte pula pelo menos um primo. Os intervalos pulados desses passos são disjuntos e contêm ao todo \(O_M(X/\log X)\) primos.

Descarte os blocos cuja união de plataformas ampliada pela margem contém um desses passos. Cada passo descartado está a distância \(O(M)\) de algum inteiro de uma plataforma do bloco. Cada inteiro pertence a uma única plataforma e cada plataforma pertence a no máximo \(M\) blocos. Logo, cada passo elimina \(O(M^2)\) blocos. Como \(X/\log X=o(Z/\log Z)\), ainda há \(\gg_M Z/\log Z\) blocos. Em cada bloco restante, inclusive na margem,

\[
  B(t)=t+h,\qquad P(B(t))=U
\]

para constantes inteiras \(h,U\). A segunda igualdade vale porque os cortes avançam de um em um por não primos.

Em um bloco restante, escolha \(1\le d\le M\) com \(h+d\equiv1\pmod M\). Para \(t\) na união das plataformas, \(b=B(t)+d=B(t+d)\) é composto, \(P(b)=U\) e

\[
  C(b)-T(t)=(h+d)t+T(h+d)-U.
\]

Há uma classe de \(t\bmod M\) que dá o resíduo \(r\). Fixe uma de suas extensões \(t\equiv a\pmod{2M}\), de modo que \(T(t)\equiv T(a)\pmod M\). As \(M\) somas \(P(q_i)\) avançam de um em um módulo \(M\), por isso uma das plataformas tem \(P(q_i)\equiv T(a)+s\pmod M\). Tome \(p=q_i\).

Ponha \(u=T^{-1}(P(p))\) e \(u_-=T^{-1}(P(p^-))\), usando a inversa real não negativa. A largura da plataforma é

\[
  u-u_-=\frac{2p}{u+u_-+1}\sim\sqrt{\log Z},
\]

uniformemente na faixa de primos escolhida, pois \(P(p^-)=P(p)-p\sim P(p)\). Escolha \(t\equiv a\pmod{2M}\) com \(M+3<u-t\le 3M+3\). Isso é possível pois o intervalo tem comprimento \(2M\) e, para \(Z\) grande, fica dentro de \(u_-<t<u\). Então

\[
\begin{aligned}
   0 &< C(b)-T(t)
     < (d+1)B(t)+d(d+1)/2,\\
   P(p)-T(t)&=(u-t)(u+t+1)/2.
\end{aligned}
\]

A primeira desigualdade usa \(B(t)+1,\ldots,B(t)+d\) não primos. Como \(B(t)\sim t\) e \(d\le M\), o primeiro excesso é menor que o segundo para \(Z\) grande, e ambos são \(O_M(t)\). Também \(t\sim u\sim p/\sqrt{\log p}\). Cada primo \(p\) pode ser escolhido de no máximo \(M\) blocos, o que preserva a cota \(\gg_M Z/\log Z\) de primos distintos.

## Exemplo exato

Para \(M=30\) e \(r=s=0\), tome \(t=22\,226\), \(B(t)=23\,485\), \(b=23\,487\) e \(p=72\,701\). Os inteiros de \(23\,485\) a \(23\,487\) são compostos, e \(C(23\,484)=246\,985\,503<T(t)\le C(23\,485)=247\,008\,988\), confirmando o corte inferior. O primo anterior a \(p\) é \(72\,689\), e as somas verificadas por crivo são

\[
  247\,006\,960=P(72\,689)
  <247\,008\,651=T(t)
  <247\,055\,961=C(b)
  <247\,079\,661=P(72\,701).
\]

Os excessos \(47\,310\) e \(71\,010\) são múltiplos de 30. O corte inferior usado na congruência fica dois passos acima de \(B(t)\).
