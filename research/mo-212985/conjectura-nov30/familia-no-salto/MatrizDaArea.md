# A matriz da área no encontro das duas somas

Escreva \(T(B)=B(B+1)/2\), \(U=P(B)>0\) e \(S=P(p)\), onde \(P\) é a soma dos primos. Num encontro genuíno \(S=T(B)-P(B)\), ponha
\[
X=8S+1,\qquad V=X+8U=(2B+1)^2,\qquad
F=8S+4U+1=\frac{V+X}{2}.
\]
Se o encontro também for triangular, a área \(N=UF=(V^2-X^2)/16\) tem de ser um número congruente. O critério abaixo exclui quatro encontros genuínos por matrizes de posto cheio, incluindo \(B=164\,637\) e \(B=83\,961\,758\). Também dá uma família explícita de partes livres de quadrados que excluem um encontro triplo em qualquer altura. [Catálogo da diagonal](../../conjectura-nov29/intersecoes-distantes/certificate.json)

## Da igualdade triangular à área

Quando \(X,V\) são quadrados, \(4\sqrt{XV}\) é racional e positivo. O triângulo retângulo com lados \(V^2-X^2,2XV,V^2+X^2\) tem área \(XV(V^2-X^2)\). Dividir cada lado por \(4\sqrt{XV}\) dá área \(N\). Escrevendo \(N=d k^2\) com \(d\) livre de quadrados, a divisão adicional por \(k\) dá um triângulo racional de área \(d\). Assim, se a matriz de Monsky de \(d\) tem nulidade zero, o encontro genuíno das duas somas não pode ser triangular. A condição vale também quando \(N\) é par. O parâmetro da matriz é \(d\), cuja paridade depende da valoração de \(N\) em 2. [Monsky, apêndice ao artigo de Heath-Brown](https://ora.ox.ac.uk/objects/uuid%3Ae494535c-67cd-4022-9042-f3e3f5363f78/files/m2c3a3a5b5a27021819e9f98078a124fc)

Para \(d\) ímpar, ordene seus fatores primos \(q_1,\ldots,q_r\). Em \(\mathbb F_2\), escreva \([a/q]=0\) para símbolo de Legendre \(+1\) e \([a/q]=1\) para \(-1\). Ponha \(A_{ij}=[q_j/q_i]\) para \(i\ne j\), escolha a diagonal de \(A\) para que a soma de cada linha seja zero e defina \(D_b=\operatorname{diag}([b/q_i])\). A matriz ímpar é
\[
M_d=\begin{pmatrix}A+D_2&D_2\\D_2&A+D_{-2}\end{pmatrix}.
\]
Sua nulidade é a dimensão do grupo de Selmer de 2 após o quociente pela 2-torção racional de \(y^2=x^3-d^2x\). O posto de Mordell–Weil é limitado superiormente por essa nulidade. A existência de um triângulo racional de área \(d\) equivale a posto positivo para essa curva. Logo todo encontro triplo exige \(\operatorname{rank} M_d<2r\). Para \(d\) par, usando os fatores de \(d/2\), a matriz correspondente é
\[
M_d=\begin{pmatrix}D_2&A+D_2\\A^\mathsf{T}+D_2&D_{-1}\end{pmatrix},
\]
com a mesma condição de nulidade positiva. [Fórmulas das duas matrizes, Watkins et al., §4.1](https://www.dpmms.cam.ac.uk/~taf1000/papers/rankcongr.pdf)

## Uma família excluída em toda altura

Suponha \(d\) ímpar e que os fatores possam ser ordenados com \((q_j/q_i)=+1\) sempre que \(i<j\). Para essa família, **a matriz tem posto cheio se e somente se todos os \(q_i\) valem 3 módulo 8**.

Nessa ordem \(A\) é triangular inferior. Intercale as coordenadas dos dois blocos para obter uma matriz triangular por blocos de ordem 2. O bloco diagonal do primo \(q_i\) é
\[
\begin{pmatrix}a+b&b\\b&a+c\end{pmatrix},
\qquad (a,b,c)=(A_{ii},[2/q_i],[-2/q_i]).
\]
Se \(q_i\equiv3\pmod8\), então \((b,c)=(1,0)\) e o determinante é 1 para ambos os valores de \(a\). Se \(q_i\equiv7\pmod8\), temos \((b,c)=(0,1)\), e o determinante é zero. Se \(q_i\equiv1\pmod4\), a reciprocidade e a ordenação tornam todos os símbolos em sua linha iguais a \(+1\) fora da diagonal, logo \(a=0\). Nas classes 1 e 5 módulo 8 vale \(b=c\), e o determinante volta a ser zero. Isso estabelece a classificação sob a hipótese da ordenação. Em particular, os produtos ordenáveis de primos da classe 3 módulo 8 são áreas proibidas. A condição permite listas de qualquer comprimento. Dados os fatores anteriores, basta escolher o próximo primo na classe 3 módulo 8 e na classe 1 módulo cada fator anterior, pelo teorema de Dirichlet.

Num encontro triplo, com \(X=x^2\) e \(V=y^2\), temos \(F=((x+y)/2)^2+((x-y)/2)^2\). Para \(q\equiv3\pmod4\), a valoração de \(F\) em \(q\) é par, pois \(q\) só divide uma soma de dois quadrados se dividir os dois termos antes de quadrá-los. Logo todo fator da classe 3 módulo 8 da parte livre de quadrados de \(N\) vem de um expoente ímpar em \(U\).

## Matrizes dos encontros genuínos

| \(B\) | \(p\) | \(S\) | Fatoração de \(U\) | Fatoração de \(F\) | Posto |
|---:|---:|---:|---|---|---:|
| 9 | 11 | 28 | \(17\) | \(293\) | \(1/4\) |
| 142.511 | 482.593 | 9.260.197.734 | \(2\cdot3\cdot113\cdot1319419\) | \(7\cdot53\cdot209325731\) | \(12/12\) |
| 164.637 | 561.199 | 12.374.540.078 | \(5^4\cdot31\cdot60811\) | \(3\cdot5^4\cdot37\cdot1494907\) | \(10/10\) |
| 4.878.612 | 18.991.039 | 11.101.148.723.618 | \(2^4\cdot5\cdot9991015487\) | \(3\cdot5\cdot7\cdot876250616617\) | \(8/8\) |
| 83.961.758 | 357.198.967 | 3.325.997.869.054.417 | \(2^6\cdot4871\cdot637672501\) | \(11\cdot17\cdot19\cdot127051\cdot60705371\) | \(14/14\) |

Em \(B=164\,637\), \(N=625^2\cdot312\,810\,262\,934\,457\), com fatores da parte livre de quadrados na ordem \(3,31,37,60811,1494907\). As linhas de \(M_d\) são

~~~text
1000010000
1010000000
0111000100
1110000010
1101000001
1000000000
0000011100
0010001110
0001011110
0000111011
~~~

Em \(B=83\,961\,758\), \(N=8^2\cdot85\,116\,984\,906\,521\,442\,680\,108\,074\,123\), com fatores da parte livre de quadrados na ordem \(11,17,19,4871,127051,60705371,637672501\). As linhas de \(M_d\) são

~~~text
11100001000000
11001100000000
00000100010000
10100000000000
11110010000100
11011010000010
00001110000001
10000000110000
00000001100110
00100000010010
00000001011000
00001001111101
00000101101111
00000010000111
~~~

Em 28, \(X=225\), \(V=361\) e \(d=N=4\,981\). Os catetos \(19924/285\) e \(285/2\) dão área \(4\,981\), como exige a construção. Os quatro casos excluídos também falham na condição de \(F\) ser soma de dois quadrados. O programa reconstitui \(P(B)\) e \(P(p)\) por crivo ponderado de quocientes, certifica a fatoração por divisão de teste e usa eliminação sobre \(\mathbb F_2\) para obter os postos. [Verificador](check_area.py)

~~~sh
python -B check_area.py
~~~

Uma matriz singular ainda permite que o posto de Mordell–Weil seja zero. Mesmo um posto positivo fornece apenas um triângulo racional de área \(d\), enquanto a igualdade exige o triângulo de parâmetros específicos \(V,X\). A classificação acima exclui as partes livres de quadrados descritas. Resta saber se existe um segundo ponto na diagonal genuína cujas duas somas também sejam triangulares.
