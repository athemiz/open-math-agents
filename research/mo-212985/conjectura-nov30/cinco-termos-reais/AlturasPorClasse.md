# Uma parte livre de quadrados fixa só ocorre em um número finito de alturas

Retome a [diagonal e os três fatores](CincoTermos.md). Para cada \(d\), o número de razões reduzidas \(r=(2B+1)/(2t+1)\) em coincidências triplas com essa parte livre de quadrados é, **em todas as alturas juntas**, no máximo \(K^{1+\omega(d)}\) para uma constante absoluta \(K\). Aqui \(\omega(d)\) conta os fatores primos distintos. O número de faixas diádicas \([2^k,2^{k+1})\) de \(B\) ocupadas tem o mesmo limite, a menos de uma constante absoluta. Em particular qualquer sequência infinita de novos encontros exigiria \(d\to\infty\). O resultado não fornece um último \(B\) efetivo para uma dada classe.

## As duas curvas elípticas

Ao dividir \(ACH\) por \(a^6\), a direção dá ponto racional sobre a curva
\[
       C_d:\quad d z^2=(2-r^2)(2r^2-1)(9r^2-8).
\]
A curva projetiva lisa tem gênero 2 pois há seis raízes geométricas distintas. Os parâmetros \(r^2\) e \(1/r^2\) dão os quocientes elípticos
\[
 E_1:\quad v^2=u(u+7d)(u+27d),\qquad
    u=9d-18dr^2,\quad v=18d^2 z,
\]
\[
 E_2:\quad v^2=u(u-10d)(u-24d),\qquad
    u=16d/r^2-8d,\quad v=16d^2 z/r^3.
\]
As identidades verificam-se multiplicando os três fatores. A primeira aplicação preserva \((r,z)\mapsto(-r,z)\); a segunda preserva \((r,z)\mapsto(-r,-z)\). Os diferenciais invariantes \(du/v\) recuam para múltiplos não nulos de \(r\,dr/z\) e \(dr/z\), uma base dos diferenciais de \(C_d\). Assim o homomorfismo induzido de sua jacobiana para \(E_1\times E_2\) tem diferencial de posto dois e é uma isogenia sobre \(\mathbb Q\). O posto da jacobiana é a soma dos dois postos.

A torção racional de cada curva é exatamente a 2-torção cindida para todo \(d>0\) livre de quadrados. Para ocorrer 4-torção seria preciso dividir por dois uma das raízes. As duas diferenças em relação às outras raízes teriam de ser quadrados, portanto somente a maior raiz poderia servir. Ali a razão das diferenças é \(27/7\) ou \(24/14\), respectivamente, ambas não quadradas. Para a 3-torção, a abscissa dividida por \(d\) teria de anular um dos polinômios
\[
 3w^4+136w^3+1134w^2-35721,\qquad
 3w^4-136w^3+1440w^2-57600 .
\]
São as fórmulas de divisão por 3 nos modelos com \(d=1\). O coeficiente líder é unidade em 11 e nenhum dos dois polinômios tem raiz módulo 11. A classificação de Mazur para curvas com 2-torção cindida elimina as demais possibilidades. Em \(1<r<\sqrt2\), temos \(z\ne0\), logo ambos os pontos de um encontro têm ordem infinita. [Divisão por dois](https://arxiv.org/abs/1702.02255) · [Mazur](https://www.numdam.org/item/PMIHES_1977__47__33_0.pdf) · [Verificação módulo 11 e exemplo de posto um](conferir_cinco.py).

## Um limite em todas as alturas

Para limitar os postos, use a descida por 2 nas duas primeiras coordenadas \(u-e_i\), onde \(e_i\) são as raízes da cúbica. Fora dos primos que dividem \(2\cdot3\cdot5\cdot7d\) as três raízes são distintas módulo o primo; em um polo os três fatores têm a mesma valoração, que tem de ser par, e se houver um único fator com valoração positiva esta também é par. Nos pontos de 2-torção usa-se o produto das duas diferenças para representar o fator zero. Cada uma das duas classes fica, portanto, no grupo gerado pelo sinal e por no máximo \(\omega(d)+4\) primos. A injeção pela descida dá \(\operatorname{rank}E_i(\mathbb Q)\le2\omega(d)+10\).

Pelo Teorema 1.1 de Dimitrov, Gao e Habegger, sobre \(\mathbb Q\) uma curva projetiva lisa de gênero 2 possui no máximo \(c^{1+\operatorname{rank}\operatorname{Jac}(C)(\mathbb Q)}\) pontos racionais, com \(c\) absoluto. As duas estimativas de posto dão o limite \(K^{1+\omega(d)}\) indicado. Para a finitude com \(d\) fixo basta o teorema de Faltings. [Dimitrov, Gao e Habegger](https://annals.math.princeton.edu/2021/194-1/p04).

Para passar de direções para alturas, use \(r^{-2}=1-8P(B)/(2B+1)^2\). A expansão da soma dos primos, com \(L=\log B\), dá uniformemente
\[
   1-r^{-2}=L^{-1}+\tfrac12L^{-2}+O(L^{-3}),\qquad
   (1-r^{-2})^{-1}=L-\tfrac12+O(1/L).
\]
Uma direção fixa determina \(L\) dentro de um intervalo de comprimento menor que \(\log2\) acima de um limiar absoluto. Logo ocupa no máximo duas faixas diádicas ali, e cada faixa contém finitos inteiros. As faixas pequenas custam uma constante absoluta. Em particular, para \(d\le D\) há, em toda a reta positiva, \(O(D(\log(2D))^{k-1})\) faixas ocupadas para algum inteiro absoluto \(k\). De fato, escolha \(k\ge K\); o número de decomposições ordenadas de um inteiro \(n\) em \(k\) fatores positivos é pelo menos \(k^{\omega(n)}\). A soma dessas decomposições até \(D\) é \(O_k(D(1+\log D)^{k-1})\) pela soma harmônica. [Axler, expansão da soma dos primos](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf).

Os argumentos algébricos valem também para os encontros de duas sequências \(C(B)=T(t)\) quando \(S\) é tomado igual a esse alvo. Para uma diagonal \(S=P(p)=C(B)\), os três fatores são computados diretamente das duas somas genuínas antes de se saber se \(S\) é triangular. Um crescimento de \(d\) continua compatível com a existência de um segundo encontro.
