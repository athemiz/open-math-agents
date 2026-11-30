# Uma condição de classe estreita no campo biquadrático

Seja \(Y=T(t)=C(B)\) um encontro inferior genuíno e seja \(p\) o primeiro primo com \(P(p)\ge Y\). Ponha \(U=P(B)\), \(x=2t+1\), \(y=2B+1\), \(J=B+t+1\), e use os discriminantes do prefixo anterior
\[
 A_1=8P(p-1)+1,qquad A_2=A_1+8U,qquad D=A_1A_2.
\]
Num triplo valem \(x^2-A_1=y^2-A_2=8p\). Assuma \(D\) não quadrado, \(p\) ímpar e \(p\nmid A_1A_2J\). Na faixa aberta, a última condição é necessária num triplo, pois \(0<x<y<p\) e \(J<p\). As duas equações exigem que \(A_i\) seja resíduo não nulo módulo \(p\). Elas também são impossíveis se um \(A_i\) for quadrado, na faixa \(0<x<y<p\): para \(z^2-A_i=8p\) temos \((z-\sqrt{A_i})(z+\sqrt{A_i})=8p\), com ambos os fatores pares positivos e menores que \(2p\), portanto nenhum pode conter o fator primo \(p\). [Discriminantes e cotas dos cortes](../divisores-nos-centros/DoisDivisoresNaTravessia.md)

Trabalhe com \(K_i=\mathbb Q(\sqrt{A_i})\) para \(i=1,2\), \(K_3=\mathbb Q(\sqrt D)\) e \(L=K_1K_2\). As partes livres de quadrados de \(A_1,A_2,D\) são \(1\bmod 8\). Assim 2 se decompõe completamente em \(L\), bem como \(p\) quando os dois testes quadráticos em \(p\) passam. Escrevemos \([I]\) para a classe estreita de um ideal, em que geradores de ideais principais são totalmente positivos.

## Os ideais do teste

Escolha livremente uma raiz \(u_i\) de \(A_i\) módulo \(p\) para cada \(i=1,2\). Os quatro primos sobre \(p\) em \(L\) recebem os sinais dos dois resíduos \(\pm u_i\). Denote por \(\mathfrak P_{--}\) o primo de resíduos \((-u_1,-u_2)\). Para os primos sobre 2, chame de sinal \(+\) na coordenada \(i\) o resíduo \(-z_i\bmod 4\) de \(\sqrt{A_i}\), onde \(z_1=x,z_2=y\). Chame de \(\mathfrak T_{--}\) o primo de dois sinais negativos. Seja \(\mathfrak t\) o primo de \(K_3\) em que \(\sqrt D\equiv-xy\bmod 4\). Estes resíduos módulo 4 distinguem os dois primos sobre 2 porque as partes quadradas removidas dos radicandos são ímpares.

Resta um ideal construído a partir de \(J\) e dos discriminantes. Ponha \(\gamma'=(A_1-\sqrt D)/2\in\mathcal O_{K_3}\) e \(G=(J)+(\gamma')\) em \(K_3\). Para cada primo ímpar \(\ell\mid J\), ponha \(v=v_\ell(J)\). Para um primo \(\mathfrak l\mid\ell\) de \(K_3\), use \(e_\mathfrak l,f_\mathfrak l\) para seu índice de ramificação e seu grau residual. Determine \(a_\mathfrak l\ge0\) por
\[
 \sum_{\mathfrak l\mid\ell}f_\mathfrak l a_\mathfrak l=2v,
 \qquad \min(a_\mathfrak l,e_\mathfrak l v)=v_\mathfrak l(G).
\]
Em caso inerte ou ramificado há um único \(a_\mathfrak l\) possível pela primeira igualdade. No caso decomposto, os dois expoentes somam \(2v\); se ambos os mínimos valem \(v\), os dois expoentes valem \(v\). Caso contrário, o expoente abaixo de \(v\) é dado pelo mínimo, e o outro, pela soma. A inexistência de expoentes coerentes já exclui o candidato. Forme \(\mathfrak a_J=\prod_{\ell\mid J,\ \ell\ne2}\prod_{\mathfrak l\mid\ell}\mathfrak l^{a_\mathfrak l}\). A extensão \(\mathfrak a_J\mathcal O_L\) deve ser quadrado de ideal; denote sua raiz por \(\mathfrak J\).

**Num triplo, para uma das escolhas das raízes em \(p\), vale**
\[
 \boxed{[\mathfrak P_{--}\mathfrak T_{--}]
       =[(\mathfrak t\mathcal O_L)^{1+v_2(J)}\mathfrak J]
       \qquad\text{em }\mathrm{Cl}^+(L).}                        \tag{1}
\]
Quando \(A_1,A_2\) são coprimos e livres de quadrados, \(\ell\mid J\) implica \(\ell\nmid D\). Para \(\ell\) ímpar, \(\mathfrak a_J\) seleciona \(\sqrt D\equiv A_1\pmod\ell\) com expoente \(2v_\ell(J)\). Usando \(\mathfrak j\) como na condição no terceiro campo, (1) se reduz a \([\mathfrak P_{--}\mathfrak T_{--}]=[(\mathfrak t\mathfrak j)\mathcal O_L]\). [Condição anterior no terceiro campo](../quarticos-do-predecessor/ReciprocidadeEClasses.md)

O teste pede apenas fatoração de ideais, uma classe estreita e quatro escolhas de resíduos. Em particular, ele não pede que \(u_1=-x\) ou \(u_2=-y\) módulo \(p\). Na travessia canônica, impor qualquer uma dessas congruências já verificaria a própria massa, pois \(1\le Y-P(p-1)\le p\). A condição de classe omite essa verificação e pode ser calculada por um grupo de classes ou por um quociente detectado por um campo de classes.

## Prova e projeções aos três subcampos

Num triplo, ponha \(n=2p\) e \(\alpha_i=(z_i+\sqrt{A_i})/2\) com \(z_1=x,z_2=y\). Cada \(\alpha_i\) é totalmente positivo e tem norma \(n\) em \(K_i\). Portanto seu ideal escolhe um primo sobre 2 e um sobre \(p\), cada um com expoente 1. São as orientações \(+\) descritas acima quando tomamos \(u_i=-z_i\bmod p\). Para \(\beta=\alpha_1\alpha_2\), a conjugação de \(L/K_3\) envia \(\beta\) a \(n^2/\beta\). O traço relativo é \((xy+\sqrt D)/2\). Logo
\[
 (\beta+n)^2=\beta\,\alpha_+,\qquad
 \alpha_+=\frac{xy+8p+\sqrt D}{2}=xJ-\gamma',\qquad
 N_{K_3/\mathbb Q}(\alpha_+)=8pJ^2.
\]
A última identidade segue de \((xy+8p)^2-D=8p(x+y)^2\). Acima de \(p\), \(\alpha_+\) seleciona a raiz \(-xy\bmod p\) de \(D\), com valoração 1. Acima de 2 seleciona \(\mathfrak t\), com valoração \(3+2v_2(J)\). Em ambos os casos esses primos se estendem a \(L\) aos dois primos de sinais opostos. Nos primos ímpares sobre \(J\), a igualdade \(\alpha_+\equiv-\gamma'\bmod J\) determina os mínimos e \(N(\alpha_+)\) determina sua soma ponderada. Portanto esses fatores formam \(\mathfrak a_J\).

Em cada uma das duas listas de quatro primos sobre \(p\) e sobre 2, na ordem \(++,+-,-+,--\), \(\beta\) tem expoentes \((2,1,1,0)\). Em \(\alpha_+\), os expoentes são \((0,1,1,0)\) sobre \(p\) e \((0,3+2v_2(J),3+2v_2(J),0)\) sobre 2. A identidade quadrática exige que os expoentes restantes de \(\mathfrak a_J\mathcal O_L\) sejam pares e dá
\[
 (\beta+n)=(2p)\,\mathfrak P_{--}^{-1}\mathfrak T_{--}^{-1}
                   (\mathfrak t\mathcal O_L)^{1+v_2(J)}\mathfrak J.
\]
Como \(\beta+n\) é totalmente positivo, segue (1).

Se \(\mathfrak p_i,\mathfrak t_i\) são os primos selecionados por \(\alpha_i\) em \(K_i\), a norma de (1) aos dois primeiros subcampos dá \([\mathfrak p_i\mathfrak t_i]=1\). Com efeito, para qualquer ideal \(I\) de \(K_3\), a norma de \(I\mathcal O_L\) a \(K_i\) é a extensão do ideal racional \(I\overline I\); isso segue tomando o produto dos dois conjugados em \(L/K_i\) e da injetividade da extensão de ideais. A norma de \(\mathfrak J\) a esses campos também é principal, gerada pela parte ímpar de \(J\). Para \(K_3\), a norma de \(\mathfrak J\) é \(\mathfrak a_J\), de modo que (1) dá \([\mathfrak p_3\mathfrak t^{3+2v_2(J)}\mathfrak a_J]=1\), a condição no terceiro campo. Reciprocamente, estender as três identidades e combinar seus produtos dá o quadrado de (1). Essa dedução deixa aberta uma classe residual de ordem 2 em \(L\); a fatoração de \(\beta+n\) elimina também essa possibilidade num triplo.

## Um fracasso além do gênero na segunda coordenada

No maior corte do catálogo genuíno, \(B=19\,124\,668\,901\,030\), \(p=106\,016\,100\,865\,679\), e
\[
 A_2=41 b,\qquad b=\ell_1\ell_2,\qquad
 \ell_1=1\,878\,752\,791\,159,\quad \ell_2=18\,993\,034\,013\,663.
\]
As duas \(\ell_i\) e \(p\) são primos \(7\bmod8\). Temos \((A_2/p)=+1\) e \((2p/\ell)=+1\) para cada \(\ell\mid A_2\). Em \(K_2\) os primos acima de 2 e \(p\) têm todos os caracteres de gênero \(+1\): os discriminantes primos com sinal são \(41,-\ell_1,-\ell_2\), todos \(1\bmod8\) e resíduos quadráticos módulo \(p\). A equação de norma integral \(N(\xi)=2p\) admite solução local em todos os lugares: em 2 e \(p\) o anel local é decomposto; em cada \(\ell\mid A_2\) o número \(2p\) é quadrado em \(\mathbb Z_\ell^\times\); nos demais primos as normas de unidades de extensões quadráticas não ramificadas são sobrejetivas. No lugar real podemos escolher as duas imagens positivas. [Dados genuínos](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json)

Em \(\mathbb Q(\sqrt{41})\), ponha \(\theta=471105902835029+73568466281308\sqrt{41}\). Temos \(N(\theta)=b\). Seja \(E=\mathbb Q(\sqrt{41},\sqrt b)\) e \(F=E(\sqrt\theta)\). A extensão \(F/K_2\) é cíclica quártica. A conjugação de \(E/K_2\) troca os sinais das duas raízes e se estende enviando \(\sqrt\theta\) a \(\sqrt b/\sqrt\theta\); o quadrado desse automorfismo troca o sinal de \(\sqrt\theta\). O elemento \(\theta\) não é quadrado em \(E\): se fosse, em \(\mathbb Q(\sqrt{41})\) seria um quadrado ou \(b\) vezes um quadrado, enquanto sobre cada \(\ell_i\) tem valoração 1 em apenas um dos dois primos e 0 no outro.

Nos primos ímpares, \(F/E\) é não ramificada porque as valorações de \(\theta\) são pares em \(E\). As únicas valorações não nulas em \(\mathbb Q(\sqrt{41})\) ocorrem sobre os dois fatores de \(b\), e cada uma dobra pela ramificação ao adjungir \(\sqrt b\). O passo \(E/K_2\) é não ramificado: sobre 41 o radicando \(b\) é unidade, sobre cada \(\ell_i\) o radicando 41 é unidade, e nos demais primos ímpares ambos são unidades. Nos primos sobre 2, ambos os radicandos são quadrados locais e \(\theta\equiv1\bmod8\) para as duas raízes \(\pm\sqrt{41}\) em \(\mathbb Q_2\). Assim \(F/K_2\) é não ramificada em todo primo finito e os primos sobre 2 têm Frobenius trivial. [Extensões quárticas e classes estreitas, §§4–5](https://arxiv.org/pdf/1806.06250)

Em \(p\), o campo \(E\) se decompõe completamente. As raízes de 41 são \(43426783578248\) e \(62589317287431\), e os valores correspondentes de \(\theta\) são \(63605587971038\) e \(30477410773588\bmod p\). Ambos são não resíduos. Logo todo primo de \(K_2\) sobre \(p\) tem Frobenius não trivial em \(F/K_2\). Nenhum produto \(\mathfrak p_2\mathfrak t_2\) pode ser principal estreito. Em particular, não há inteiro algébrico de norma \(2p\) em \(K_2\), mesmo permitindo qualquer coeficiente de \(\sqrt{A_2}\). Uma norma positiva permite trocar o sinal do gerador para torná-lo totalmente positivo.

Pela projeção a \(K_2\), a obstrução exclui (1) nesse corte. Ela distingue a classe após todos os testes locais e de gênero **da segunda coordenada** passarem. O primeiro discriminante já falha localmente, portanto o controle não é uma falha após os testes simultâneos. Entre as 20 linhas arquivadas, cinco passam \((A_1/p)=(A_2/p)=1\), incluindo o triplo 28. Nas outras quatro, um fator de \(A_1\) tem \((2p/\ell)=-1\). Assim esse catálogo não contém um falso candidato que passe todos os testes locais nas duas coordenadas. A checagem usa apenas os dados arquivados. [Verificador](check_narrow_classes.py)

~~~sh
python -B check_narrow_classes.py
~~~
