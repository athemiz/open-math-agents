# Um corte falso só admite representações em uma proporção nula dos pesos

Fixe um encontro inferior \(Y=T(t)=C(B)\) com \(\log B>31.4\), seu primo de cruzamento \(p\) e os inteiros \(A=8P(p)+1,\ D=A+8P(B)\). Para cada primo \(s>p\), ponha \(Q=P(s)-P(p)\). Em cada uma das duas orientações, considere todos os primos \(s\) para os quais
\[
                    Q a^2+p b^2=QA+pD
\]
tem solução inteira. A densidade relativa desse conjunto entre os primos é **um** se \(P(p)=Y\) e **zero** se \(P(p)>Y\). Na primeira alternativa, todos os pesos admitem a solução ímpar prevista. Na segunda, a conclusão vale até permitindo coordenadas pares ou nulas. A orientação trocada tem a mesma dicotomia. [Definições e espaçamento](DoisPesos.md).

De fato, \(A,D\) são ambos quadrados exatamente na primeira alternativa. Fixe agora um corte em que ao menos um deles não seja quadrado. Como \(Q\) cresce, eventualmente \(Q>pD\) e qualquer solução exige \(a^2\le A\). Há só um número finito de possibilidades para \(|a|\). Se \(a^2=A\), seria preciso \(b^2=D\), o que está excluído. Para cada \(a^2<A\), ponha \(c=(A-a^2)/p>0\) e \(d=D-cP(p)\). A equação exige \(b^2=c P(s)+d\).

Se \(S_n\) é a soma dos primeiros \(n\) primos, então, para \(c>0,d\) fixos, \(\sqrt{cS_n+d}\) é equidistribuída módulo 1. A prova para constantes gerais segue da estimativa de incrementos de Cilleruelo e Luca. Abaixo estão os detalhes da adaptação; a simples equidistribuição da sequência sem o fator \(\sqrt c\) não bastaria para justificar uma dilatação irracional. [Cilleruelo e Luca, lema 3, equação (19) e demonstração do teorema 4](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/Sum%20of%20primes.pdf).

Use \(X/2<n\le X,\ L=\log X,\ T=\lfloor L^2\rfloor\). A equação (19) e a estimativa do erro no teorema dos números primos fornecem, para \(0\le k<T\), \(n+k\le X\),
\[
 \sqrt{S_{n+k}}-\sqrt{S_n}=k h(n)+o(1)
\]
uniformemente no bloco, com \(h'(u)\asymp1/(X\sqrt L)\) para \(X/2<u<X\). Essa escala de derivada é também a usada pelos autores na estimativa do comprimento da pré-imagem após (20). Para qualquer frequência real fixa \(\lambda\ne0\), faça a média das primeiras \(T\) translações da soma de \(\exp(2\pi i\lambda\sqrt{S_n})\). O custo normalizado nas extremidades é \(O(T/X)\). A soma geométrica interna dividida por \(T\) tem módulo
\[
 \ll \min(1,1/(T\|\lambda h(n)\|))+o(1).
\]
Exceto quando \(\|\lambda h(n)\|\le L^{-1}\), a expressão é \(O(1/L)+o(1)\). A variação de \(\lambda h\) no bloco é \(O_\lambda(1/\sqrt L)\). Para \(X\) grande, o bloco toca no máximo duas das vizinhanças de inteiros de raio \(L^{-1}\). Pela cota inferior da derivada, cada pré-imagem tem comprimento \(O_\lambda(X/\sqrt L)\). O conjunto excepcional tem proporção tendendo a zero. Segue cancelamento \(o(X)\) para toda frequência real fixa, primeiro no bloco e então para os primeiros \(X\) termos por soma diádica.

O critério de Weyl com \(\lambda=m\sqrt c,\ m\in\mathbb Z\setminus\{0\}\), dá a equidistribuição de \(\sqrt{cS_n}\). Somar \(d\) sob o radical altera os termos em \(O_{c,d}(S_n^{-1/2})\), o que preserva a conclusão. Os índices em que \(\sqrt{cS_n+d}\) é inteiro têm densidade zero, pois suas partes fracionárias estão em todo intervalo \([0,\epsilon)\). A união pelas finitas escolhas de \(a\) continua com densidade zero.

A afirmação fixa o corte antes de fazer \(s\) tender ao infinito. No caso de uma coincidência exata, o termo constante \(a^2=A,\ b^2=D\) produz representações para todos os pesos. Portanto esta estimativa identifica a contribuição de uma coincidência exata a uma média sobre os pesos, mas não limita o número dessas coincidências quando \(p\) também varia.
