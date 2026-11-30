# A cauda refletida fornece um terceiro corte para as somas reais

Escreva \(P(x)=\sum_{q\le x,\ q\ {\rm primo}}q\), \(C(B)=T(B)-P(B)\) e \(T(B)=B(B+1)/2\). Suponha \(Y=P(p)=C(B)\), com \(p\) primo, \(B\) não primo e \(L=\log B>31.4\). Isso inclui todo possível segundo encontro triplo. Ponha \(w=\log p\), \(U=P(B)\), \(a=\pi(B)\), \(V=P(p-B)\), \(m=\pi(p-B)\) e \(n=\pi(p)-m\). Defina as duas somas ponderadas
\[
 R=\sum_{p-B<q\le p,\ q\ {\rm primo}}(p-q)=pn-Y+V,\qquad
 S=p\pi(p)-2Y .
\]
A escolha estrita em \(p-B\) fixa o uso de \(P(p-B)\), inclusive se \(p-B\) é primo. A reflexão \(q\mapsto p-q\) coloca as parcelas da cauda nos inteiros pares de \([0,B)\).

**Valem \(R<S<U\) e**
\[
 \frac{13}{25}n^2<S-R=p\pi(p-B)-P(p-B)-Y<\frac{93}{100}n^2.       \tag{1}
\]
Além disso,
\[
  0<T(B)-pn-P(p-B)=U-R
      <\frac{B}{2}(a-n)-\frac{B^2}{4L^2}-\frac{B^3}{14p w^2}.     \tag{2}
\]
A estimativa \(S<U\) para encontros triplos já seguia da área das lacunas. Aqui os limites usam o terceiro corte genuíno \(p-B\) e valem também quando a massa comum não é triangular. [Área do prefixo superior](../area-dos-dois-cortes/README.md) · [Fronteira](../cruzamentos-triangulares-primos/Range2684.md)

## A primeira massa na faixa refletida

Escreva \(J_2(v)=2P(e^v)/e^{2v}\). Usamos \(1/v+1/(2v^2)< J_2(v)<1.02/v\) para \(v>31.4\), pelas cotas explícitas de Axler. Temos \(1-1.02/L<2Y/B^2<1-1/L\), pois \(2Y/B^2=1+1/B-J_2(L)\) e \(B>2L^2\). Em particular, \(2P(5B)/B^2<25\cdot1.02/L<0.82<2Y/B^2\), logo \(p>5B\). A cota inferior em \(p\) dá \(p/B<\sqrt w\). A superior dá \(p/B>0.97\sqrt w\), pois \((1-1.02/L)/1.02>0.97^2\). De \(w-L<\tfrac12\log w\) segue primeiro \(w<2L\) e depois \(w<1.07L\). Para a última implicação use \(\tfrac12\log(2L)<0.07L\) para \(L\ge31.4\). [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Ponha \(\lambda=\log(p-B)>w-1/4\), já que \(B/p<1/5\). No intervalo \([p-B,p]\), o resto de Chebyshev satisfaz \(|\vartheta(x)-x|<\epsilon=3p/(20w^3)\), pois \(x/\log^3x\) é crescente e o limite de Axler vale nos dois extremos. Para \(f(x)=(p-x)/\log x\) ou \(f(x)=1/\log x\), fracamente decrescentes e não negativas, a fórmula de Abel limita o erro em \(\int_{p-B}^p f\,d\vartheta\) por \(2\epsilon f(p-B)\). As integrais principais depois da reflexão são
\[
 R_c=\int_0^B\frac{s\,ds}{\log(p-s)},\qquad
 n_c=\int_0^B\frac{ds}{\log(p-s)} .
\]
Em particular \(|R-R_c|/B^2<0.002/w^2\), usando \(p/B<\sqrt{w}\) e \(0.3/(\sqrt w(w-1/4))<0.002\). A cota análoga para \(n\) dá um erro relativo inferior a \(0.001\) quando normalizado por \(B/w\). Comparando as integrais com as densidades constantes \(1/w\) e \(1/(w-1/4)\), obtêm-se as margens
\[
 \frac{1}{2w}-\frac{0.002}{w^2}<\frac{R}{B^2}
     <\frac{1}{2w}+\frac{0.13}{w^2},
 \qquad 0.999<\frac{nw}{B}<1.009 .                              \tag{3}
\]
Para a última cota, o erro relativo mais preciso é menor que \(0.3/[w^{3/2}(w-1/4)]\). [Axler, Teorema 1 para \(\vartheta\), faixa \(x\ge19\,035\,709\,163\)](https://math.colgate.edu/~integers/s52/s52.pdf)

## A diferença entre as duas quantidades superiores

A margem efetiva para \(\mu(w)=S/(2Y)\), válida para \(w\ge31.4\), é
\[
 \frac{1}{2w}+\frac{5}{4w^2}<\mu(w)<
 \frac{1}{2w}+\frac{5}{4w^2}+\frac6{w^3}.
\]
Multiplique pelo intervalo acima para \(2Y/B^2\). Para a cota inferior, \(w/L<1.07\) e
\(1.25-0.51(1.07)-1.275/31>0.66\). Para a superior substitua \(1-1/L\) por \(1-1/w\) e use \(0.75+4.75/31<0.905\). Segue
\[
 \frac{1}{2w}+\frac{0.66}{w^2}<\frac{S}{B^2}
          <\frac{1}{2w}+\frac{0.905}{w^2}.
\]
Como \(w-L>\log5>1.6\), temos \(U/B^2>1/(2L)+1/(4L^2)>1/(2w)+1.05/w^2\). Assim \(U>S\). Subtraindo as cotas de (3) resulta \(0.53<(S-R)w^2/B^2<0.907\), que implica (1) pelas cotas de \(n\). O cancelamento entre \(R\) e \(S\) deixa uma quantidade de ordem \(n^2\). [Margens polinomiais de \(\mu\)](../crivo-do-posto-superior/README.md)

Para (2), \(B a-2U>B^2/(2L^2)\), pela mesma cota inferior de \(\mu(L)\). Na faixa refletida, a densidade \(1/\log(p-s)\) é crescente, com derivada ao menos \(1/(p w^2)\). Parear \(s\) com \(B-s\) na integral dá
\[
       2R_c-Bn_c\ge\int_{B/2}^B\frac{(2s-B)^2}{p w^2}\,ds
                    =\frac{B^3}{6p w^2}.
\]
O peso \((2(p-x)-B)/\log x\) é decrescente em \([p-B,p]\), pois \(|2(p-x)-B|\le B\) e \(p-B>4B\). O erro de Abel em \(2R-Bn\) é menor que \(4\epsilon B/\lambda\). Em relação ao último limite inferior, isso custa menos que \(3.6p^2/(B^2w\lambda)<3.6/\lambda<1/7\), logo \(2R-Bn>B^3/(7p w^2)\). Some as duas margens na identidade
\[
 B(a-n)-2(U-R)=(Ba-2U)+(2R-Bn).
\]
Em particular, \(a>n\) e as médias das duas amostras \(U/a\) e \(R/n\) ficam em lados opostos de \(B/2\).

Mais precisamente, \(p/B=\sqrt{w}(1+O(1/w))\) e \(w=L+O(\log L)\). Expandindo o integrando de \(R_c\) uma ordem além de (3), obtém-se
\[
 \frac{R}{B^2}=\frac{1}{2w}+\frac{B}{3p w^2}+O(w^{-3}),
 \qquad
 \frac{S}{B^2}=\frac{1}{2w}+\frac{3}{4w^2}+O(\log w/w^3).
\]
Na primeira fórmula, \(1/\log(p-s)=1/w+s/(p w^2)+O(s^2/(p^2 w^2))\) uniformemente na faixa, e o erro de Abel é \(O(w^{-7/2})\) depois de normalizar. Na segunda, use \(J_2(L)=1/L+O(L^{-2})\) e a margem de \(\mu(w)\). Também \(nw/B=1+O(w^{-3/2})\). Portanto
\[
              \frac{S-R}{n^2}=\frac34-\frac1{3\sqrt w}
                              +O(\log w/w).
\]

### Uma faixa efetiva para um rótulo racional

Para \(w\ge225\), o limite assintótico \(3/4\) é atingido por baixo no seguinte sentido efetivo:
\[
 \frac34-\frac{0.64}{\sqrt w}
   <\frac{S-R}{n^2}<\frac34-\frac{0.01}{\sqrt w}.              \tag{5}
\]
Se \(a_1/d\) é o quociente reduzido, isso exige \(d>\sqrt w/2.56\), pois \(3/4-a_1/d\ge1/(4d)\). Para qualquer rótulo racional fixo \(a_1/d\) a altura é, portanto, efetivamente finita. Se o rótulo é menor que \(3/4\), a cota em \(w\ge225\) é \(w<(0.64/(3/4-a_1/d))^2\). Rótulos iguais ou superiores a \(3/4\) só precisam ser considerados para \(w<225\).

Para a cota superior, a derivada da densidade de \(n_c\) é ao menos \(1/(p w^2)\). Assim \(n_c-B/w\ge B^2/(2p w^2)\) e o erro de Abel é menor que uma fração \(0.6/\lambda\) dessa margem. Logo \(n>B/w\). O mesmo argumento para \(R_c\) dá
\[
 R/B^2>\frac1{2w}+\frac{1}{3w^{5/2}}-\frac{0.3}{w^{5/2}\lambda}.
\]
Subtraia de \(S/B^2<1/(2w)+0.75/w^2+4.75/w^3\), já demonstrado. Para \(w\ge225\), \(4.75/\sqrt w+0.3/\lambda<1/3-0.01\).

Para a cota inferior, \(J_2(L)<1/L+1/L^2\) e \(\delta=w-L<\frac12\log w\) dão
\[
 \frac{S}{B^2}>
 \frac{1}{2w}+\frac{1}{w^2}\left(\frac34-
 \frac{\delta}{2L}-\frac{w}{2L^2}-\frac{1.25}{L}-\frac{1.25}{L^2}\right).
\]
As quatro parcelas subtraídas somam menos que
\((0.2675\log w+1.917)/w<0.23/\sqrt w\), usando \(w/L<1.07\) e o decréscimo de \((0.2675\log w+1.917)/\sqrt w\) a partir de 225. Agora \(p-B>0.93p\) e \(\lambda>0.998w\). A derivada da densidade de \(R_c\) é no máximo \(1/((p-B)\lambda^2)\), de onde, incluindo o erro de Abel,
\[
 \biggl(\frac{R}{B^2}-\frac{1}{2w}\biggr)w^2
   <\frac{B}{3(p-B)}\left(\frac{w}{\lambda}\right)^2+
     \frac{0.3}{\sqrt w\lambda}<\frac{0.38}{\sqrt w}.
\]
Por (3) e a cota mais precisa de Abel para a contagem,
\(nw/B<1+0.26/w\), cujo quadrado é menor que \(1+0.521/w\).
Portanto \((S-R)/n^2>(3/4-0.61/\sqrt w)/(1+0.521/w)>3/4-0.64/\sqrt w\).


## Como o terceiro corte limita o candidato superior

Fixe um alvo \(Y=C(B)=T(t)\). Para um inteiro \(x\) na escala candidata \(0.97B\sqrt L<x<B\sqrt{1.07L}\), calcule
\[
    K_B(x)=x\pi(x-B)-P(x-B)-Y .
\]
Um terminal primo de uma tripla precisa satisfazer
\[
                \frac{9B^2}{20L^2}<K_B(x)<\frac{19B^2}{20L^2}. \tag{4}
\]
De fato, (1) e (3) dão (4) em \(x=p\) usando \(L<w<1.07L\). Em \(x\) inteiro,
\[
 K_B(x+1)-K_B(x)=\pi(x-B)+B\mathbf 1_{\{x+1-B\ {\rm primo}\}}.
\]
Na escala candidata, \(x-B>0.79B\sqrt L\) e \(\log(x-B)<1.07 L\), logo \(\pi(x-B)>0.73B/\sqrt L\). Assim todos os inteiros que passam (4) ocupam um bloco de diâmetro menor que \(0.7B/L^{3/2}\), localizável por duas bisseções com somas e contagens no corte \(x-B\). A versão mais precisa (1) dá uma exclusão adicional para rótulos como \(n^2\mid K_B(p)\). [Cotas de contagem, Axler, Proposição 3.11](https://arxiv.org/abs/1703.08032)

Há também um teste exato no candidato canônico, aquele em que \(P(p^- )<Y\le P(p)\), com \(p^-\) o predecessor primo. Se \(E=P(p)-Y\), então \(0\le E<p\) e
\[
 E\equiv P(p-B)-R-Y\pmod p .
\]
Como \(R\) é par nas alturas consideradas, sua computação pode somar \( (p-q)/2\) no bloco e multiplicar o resto por dois. O teste pode usar uma avaliação modular do prefixo interior e um crivo só na faixa refletida. Já o intervalo (4) é uma localização, e a escala \(n^2\) é muito maior que \(p\). Para o candidato canônico com \(E<p\), a relação \(K_B(p)=S-R+E\) e as mesmas expansões mostram que os intervalos numéricos de (1) e (4) continuam satisfeitos em altura suficientemente grande, inclusive com \(E>0\).

## Controles no prefixo real

O verificador recompõe \(R,S,K_B(p)\) no encontro \(28\), no maior encontro triangular inferior catalogado e no corte \(B=45\,500\,250\,000\,000\) com seu primeiro prefixo primo acima de \(C(B)\). Ambos os cortes maiores têm excesso positivo e satisfazem as desigualdades geométricas testadas. A congruência recupera o excesso exato nos dois. Os oráculos opcionais `--primecount` e `--primesum` recompõem os dados de contagem em \(p-B\) por Gourdon e Deléglise–Rivat e os de soma por Deléglise–Rivat e Lagarias–Miller–Odlyzko. [Catálogo triangular inferior](../niveis-do-deficit/catalogo/catalog.json) · [Corte alto e seu primeiro prefixo superior](../contraexemplo/upper_from_previous_result.json) · [Verificador](check_reflection.py) · [Controles](controls.json)

~~~text
python -B check_reflection.py --check controls.json
~~~
