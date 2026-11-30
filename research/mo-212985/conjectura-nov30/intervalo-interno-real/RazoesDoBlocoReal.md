# Restrições aritméticas do bloco primo entre os dois cortes inferiores

Escreva \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\text{ primo}}q\), \(\pi(x)=\#\{q\le x:q\text{ primo}\}\) e \(C(B)=T(B)-P(B)\). Para um inteiro \(t\), escolha o primeiro não primo \(B\) com \(C(B)\ge T(t)\) e o primeiro primo \(p\) com \(P(p)\ge T(t)\). Ponha
\[
L=\log B,\quad h=B-t,\quad U=P(B),\quad S=P(p),\quad
M=P(B)-P(t),\quad n=\pi(B)-\pi(t).
\]
As restrições abaixo valem para um encontro triplo e, mais geralmente, para os próprios cruzamentos canônicos com excesso. Em particular se aplicam quando já se sabe que \(P(p)=T(t)\) e ainda se procura o corte não primo exato.

**Em altura suficientemente grande, no máximo uma das três divisibilidades \(M\mid U\), \(n\mid h\) e \(U\mid S\) pode valer.** Uma restrição conjunta mais precisa vem da combinação
\[
 \boxed{8\frac hn-7\frac UM-\frac SU=\frac32+\frac5{24L^3}+O(L^{-4}).}
\tag{1}
\]
O mínimo múltiplo comum dos denominadores reduzidos de \(h/n,U/M,S/U\) é, portanto, pelo menos \((12/5+o(1))L^3\). Separadamente, o mínimo múltiplo comum dos denominadores reduzidos de \(n/h\) e \(M/U\) é pelo menos \((48+o(1))L^4\).

Aqui \(M\) e \(n\) vêm do bloco inteiro real \((t,B]\). Resultados anteriores localizam o primo de posto \(2h\) nesse bloco e comparam densidades acumuladas nos dois cortes inferiores. As restrições acima combinam massa e contagem internas com o prefixo primo superior real. [Primo de posto dobrado](../../conjectura-nov29/intervalo-complementar/PrimoDePostoDobrado.md) · [Densidades acumuladas](../../PrimeDensityAtThePivot.md)

## Os termos que cancelam nas razões

Os excessos canônicos são \(E_C=C(B)-T(t)\in[0,B)\) e \(E_P=S-T(t)\in[0,p)\), pelos tamanhos dos saltos nos dois cortes. As identidades exatas são
\[
h(B+t+1)=2(U+E_C),\qquad S=T(B)-U-E_C+E_P.
\tag{2}
\]
O teorema dos números primos dá \(t\sim B\), pois \(T(t)=T(B)-U-E_C\sim B^2/2\). Também dá \(S\sim T(t)\), pois \(p=o(S)\). Da relação \(S\sim p^2/(2\log p)\) segue primeiro \(\log p\sim L\), depois \(p\sim B\sqrt L\). Em particular, os excessos em (2) produzem erros menores que qualquer potência fixa de \(1/L\) nas razões abaixo.

Escreva \(z=1/L\), \(u=2U/B^2\) e \(d=h/B\). A expansão de \(\operatorname{li}(B^2)\) por integração por partes e o resto do teorema dos números primos dão
\[
u=z+\tfrac12z^2+\tfrac12z^3+\tfrac34z^4+\tfrac32z^5+O(z^6).
\]
A primeira identidade de (2) dá \(2d-d^2=u+O(B^{-1})\), logo
\[
d=\tfrac12z+\tfrac38z^2+\tfrac7{16}z^3+O(z^4).
\]
Usaremos também \(P(x)=\operatorname{li}(x^2)+O(x^2e^{-a\sqrt{\log x}})\) e \(\pi(x)=\operatorname{li}(x)+O(xe^{-a\sqrt{\log x}})\), com \(a>0\) absoluto. Como \(t\sim B\), a diferença dos restos nas duas pontas é menor que qualquer potência fixa de \(z\), mesmo depois de dividir pelo comprimento relativo \(d\asymp z\). [Axler, equações (1.2)–(1.4) e (5.2)](https://www.numdam.org/item/10.5802/jtnb.1081.pdf)

Portanto \(2M/B^2\) e \(n/h\) são dadas, até erros menores que qualquer potência fixa de \(z\), pelas integrais
\[
2\int_0^d\frac{1-w}{L+\log(1-w)}\,dw,
\qquad
\frac1d\int_0^d\frac{dw}{L+\log(1-w)}.
\]
Para \(0\le w\le d\), ponha \(r=-\log(1-w)=w+w^2/2+w^3/3+O(w^4)\). Substitua \(1/(L-r)=z+z^2r+z^3r^2+O(z^4r^3)\) nas integrais. Obtemos
\[
\begin{aligned}
\frac{2M}{B^2}
 &=zu+z^2(d^2-d^3/3-d^4/12)+\tfrac23z^3d^3+O(z^7)\\
 &=zu+\tfrac14z^4+\tfrac13z^5+\tfrac9{16}z^6+O(z^7),\\
\frac{n}{h}
 &=z+z^2(d/2+d^2/6+d^3/12)+\tfrac13z^3d^2+O(z^6)\\
 &=z+\tfrac14z^3+\tfrac{11}{48}z^4+\tfrac38z^5+O(z^6).
\end{aligned}
\]
Dividindo a primeira expansão por \(u\), temos \(M/U=z+z^3/4+5z^4/24+z^5/3+O(z^6)\). Inverta as duas razões locais e use \(S/U=u^{-1}-1+O(L^{3/2}/B)\), pela segunda identidade de (2). As três linhas resultantes são
\[
\begin{aligned}
U/M&=L-\tfrac14z-\tfrac5{24}z^2-\tfrac{13}{48}z^3+O(z^4),\\
h/n&=L-\tfrac14z-\tfrac{11}{48}z^2-\tfrac5{16}z^3+O(z^4),\\
S/U&=L-\tfrac32-\tfrac14z-\tfrac38z^2-\tfrac{13}{16}z^3+O(z^4).
\end{aligned}
\]
Essas linhas dão (1), com os termos de ordem \(z\) e \(z^2\) cancelados. Elas também dão
\[
U/M-h/n=\tfrac1{48}z^2+O(z^3),\quad
U/M-S/U=\tfrac32+\tfrac16z^2+O(z^3),\quad
h/n-S/U=\tfrac32+\tfrac7{48}z^2+O(z^3).
\]
Em altura grande, nenhuma das três diferenças é inteira. Como a integralidade das três razões equivale às três divisibilidades enunciadas, no máximo uma delas pode valer.

Para a primeira afirmação sobre denominadores, a razão combinada em (1) tem denominador reduzido \(D\) que divide o mínimo múltiplo comum dos três denominadores. Como está estritamente acima de \(3/2\), sua distância a \(3/2\) é ao menos \(1/(2D)\). Por (1), segue \(D\ge(12/5+o(1))L^3\). A segunda afirmação vem de \(n/h-M/U=1/(48L^4)+O(L^{-5})>0\). O denominador reduzido dessa diferença é pelo menos seu inverso e divide o mínimo múltiplo comum dos dois denominadores locais.

## O sinal nos incrementos não primos

Seja \(J=B+t+1\), o dobro da média de todos os inteiros de \((t,B]\). Temos
\[
 nJ-2M=2(C(B)-C(t))-(h-n)J,
 \qquad nJ-2M\sim\frac{B^2}{48L^5}.
\]
A identidade usa a decomposição da soma inteira do intervalo entre primos e não primos. A estimativa segue multiplicando \(n/h-M/(U+E_C)\) por \(hJ\), a partir de (2). Portanto a média dos primos no intervalo está abaixo de \(J/2\), e a dos não primos está acima de \(J/2\). Num encontro inferior exato, \(C(B)-C(t)=P(t)\), de modo que \(2P(t)-(h-n)J\) é exatamente esse desvio positivo. Uma reflexão perfeita da palavra de primalidade por \(q\mapsto J-q\) daria desvio zero e fica excluída em altura grande.

## Controle em um corte real arquivado

Para \(B=19124668901030\) e \(t=18804014192964\), o cruzamento inferior é exato. O cruzamento superior canônico, em \(p=106016100865679\), tem excesso \(38766980862476\). Deléglise–Rivat e Lagarias–Miller–Odlyzko concordam nas massas dos três cortes. Deléglise–Rivat e Gourdon concordam nas duas contagens. [Contagens arquivadas](../../conjectura-nov29/intervalo-complementar/controls.json) · [Excesso superior arquivado](../peneira-do-candidato/controls.json)

| Quantidade | Valor inteiro |
|---|---:|
| \(U\) | 6081005402416398181331835 |
| \(P(t)\) | 5882107425519474713835533 |
| \(S\) | 176795474884643945101511606 |
| \(M\) | 198897976896923467496302 |
| \(n\) | 10488006324 |
| \(nJ-2M\) | 314356964511431776 |

Os numeradores exatos dão \(n/h-M/U\approx2.584745\cdot10^{-8}\), \(U/M-S/U-3/2\approx9.501207\cdot10^{-5}\) e \(8h/n-7U/M-S/U-3/2\approx-9.827259\cdot10^{-5}\). Em particular, o termo cúbico ainda tem sinal oposto nesse ponto. A prova assintótica acima não fornece um limiar numérico para esse sinal. As exclusões demonstradas eliminam configurações de divisibilidade e denominadores pequenos. Para concluir a unicidade de 28 seria necessário excluir também os cruzamentos com denominadores grandes.
