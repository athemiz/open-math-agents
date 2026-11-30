# Órbitas de unidades para o coeficiente dos vizinhos

Fixe um cruzamento e os cortes primos consecutivos \(p,q\), com \(p\) o terminal candidato. Seja \(W=P(p-1)\) e \(U_c=0\) ou \(P(B)\), conforme o centro seja \(2t+1\) ou \(2B+1\). Os dois discriminantes genuínos são
\[
 \Delta_-=8(W+U_c)+1,\qquad
 \Delta_+=8(P(q)+U_c)+1,\qquad
 \Delta_+-\Delta_-=8(p+q).
\]
Escreva \(\Delta_\pm=d_\pm v_\pm^2\), com \(d_\pm>1\) livres de quadrados. Num triplo, o mesmo traço \(z\) realiza
\[
 \alpha_\pm=\frac{z+v_\pm\sqrt{d_\pm}}2,\qquad
 N(\alpha_-)=2p,\quad N(\alpha_+)=-2q.
\]
As duas equações de norma com coeficiente livre admitem um teste em classes de ideais. A redução das **órbitas integrais** acrescenta a congruência do coeficiente e a compatibilidade dos traços. [Teste de norma livre](../classe-biquadratica/CriterioCubico.md)

## Um filtro conjunto em módulo finito

Seja \(d>1\) livre de quadrados, \(d\equiv1\bmod8\), e \(\omega=(1+\sqrt d)/2\). Para uma norma prescrita \(n\in\{2s,-2s\}\) com \(s\) primo ímpar, enumere os ideais integrais de norma \(|n|\) em \(\mathbb Z[\omega]\). Para cada ideal que tenha um gerador de norma \(n\), escolha um \(\gamma\). Os geradores de norma \(n\) de todo o ideal são exatamente \(\pm\gamma\varepsilon^k\), \(k\in\mathbb Z\), onde \(\varepsilon>1\) é a menor unidade de norma \(+1\) na primeira imersão. Isso inclui os dois sinais da primeira imersão e preserva a norma assinada. O ideal e o sinal podem ser verificados antes da redução.

Para \(m\ge2\), reduza cada órbita em \(\mathcal O_K/m\mathcal O_K\), usando as coordenadas \(a+b\omega\). Todas as potências de \(\varepsilon\) se repetem a partir de 1, pois a imagem da unidade é invertível. Defina
\[
 {\cal T}_{d,n,v}(m)=
 \bigl\{2a+b\bmod m:
        a+b\omega\ \text{ocorre em uma dessas órbitas e }b\equiv v\bmod m\bigr\}.
\]
Para o mesmo centro nos dois vizinhos, a condição necessária é
\[
 {\cal T}_{d_-,2p,v_-}(m)\ \cap\
 {\cal T}_{d_+,-2q,v_+}(m)\ne\varnothing.
\]
Se o centro é conhecido apenas módulo \(m\), seu resíduo deve pertencer à interseção. Mesmo cada condição de não vacuidade pode descartar candidatos que passam a norma livre e a solubilidade local com o coeficiente prescrito no mesmo módulo. Para \(f\mid v\), a congruência \(b\equiv0\bmod f\) testa se um gerador pertence à ordem \(\mathbb Z+f\mathcal O_K\); a formulação também testa \(b\equiv v\bmod m\) quando \(v\) é unidade módulo \(m\).

Quando se testam somente as equações locais, os dois traços com coeficientes prescritos satisfazem a mesma congruência
\[
 z^2\equiv\Delta_-+8p\equiv\Delta_+-8q\pmod m.
\]
Logo a interseção acima pode ser vazia apesar de um traço local comum, pois ela exige que o resíduo venha de um gerador inteiro. O filtro não usa o excesso ou o valor exato do centro.

Cada conjunto \({\cal T}\) é estável por \(z\mapsto-z\), pois \(\alpha\mapsto-\bar\alpha\) troca o sinal do traço e preserva o coeficiente \(b\) e a norma. Se \(m\) é um primo ímpar, os conjuntos estão contidos nas mesmas no máximo duas raízes opostas. Portanto duas projeções não vazias coincidem automaticamente. O mesmo vale numa potência de primo ímpar quando o traço local é unidade. Módulos compostos permitem distinguir os sinais relativos nos diferentes fatores: a mesma escolha de ideal, sinal global e potência da unidade deve realizar todas as congruências.

## Testemunha genuína no corte \(B=564\)

No cruzamento \(P(1327)=T(516)=133386\), o primeiro corte com \(C(B)\ge133386\) é \(B=564\), com \(U=P(B)=25800\). O sucessor é \(q=1361\). Para \(U_c=U\),
\[
 \Delta_-=1262873=19\cdot66467,\qquad
 \Delta_+=1284377=97\cdot13241 .
\]
São livres de quadrados, então ambos os coeficientes prescritos valem 1. Em \(m=79\), \(\Delta_-+8p\equiv\Delta_+-8q\equiv9\), e \(z\equiv\pm3\) levanta para traços comuns em \(\mathbb Z_{79}\) com coeficiente 1 nas duas equações. A igualdade dos dois radicandos ajustados e Hensel, com derivada \(2z\not\equiv0\bmod79\), asseguram o mesmo levantamento.

Para \(\Delta_+\), os quatro ideais de norma \(2722\) têm geradores de norma \(-2722\). Em base \(1,\omega\), a unidade fundamental de norma \(+1\) reduz a \((78,27)\) módulo 79, com ordem exata 16. As reduções de um gerador por ideal são:

| \(b\) em \(I_b=(2722,(b+\sqrt{\Delta_+})/2)\) | Gerador reduzido na base \(1,\omega\) |
|---:|---:|
| 879 | \((47,35)\) |
| 1843 | \((45,70)\) |
| 3601 | \((43,70)\) |
| 4565 | \((47,39)\) |

Multiplicando cada redução pelas 16 potências, incluindo os sinais, resultam 32 resíduos distintos. Seus coeficientes são
\[
 2,8,9,21,33,35,37,39,40,42,44,46,58,70,71,77.
\]
Nenhum é 1. Assim, o sucessor exclui todos os traços inteiros sem sequer prescrever o traço \(2B+1\). Na primeira coordenada do mesmo sucessor, \(\Delta_+=1077977\) e o gerador \((1033+\sqrt{1077977})/2\) realiza o coeficiente 1 e o traço original. Na segunda coordenada, o antecessor já falha localmente em \(p\), logo o exemplo não passa os testes locais em todos os lugares dos dois vizinhos. A nova falha é no lado sucessor, onde ambas as normas livres admitem geradores e a condição local escolhida admite o coeficiente fixado. [Controle de norma livre em \(B=564\)](../classe-biquadratica/CriterioCubico.md)

Os mesmos dados dão uma restrição simultânea em \(403=13\cdot31\). Há geradores inteiros de norma \(-2722\) com coeficiente \(1\bmod13\), e outros com coeficiente \(1\bmod31\). Em cada primo aparecem os dois traços locais \(\pm3\). Porém \({\cal T}_{1284377,-2722,1}(403)\) é vazio, apesar dos quatro traços comuns locais \(3,127,276,400\bmod403\). Com os representantes \(I_b\) do certificado, módulo 13 a unidade reduz a 1 e apenas \(b=879,4565\) com sinal global negativo realizam o coeficiente 1. Módulo 31, a unidade tem ordem 15 e os quatro representantes realizam o coeficiente 1 somente com sinal global positivo. Essas duas condições não podem valer para o mesmo gerador.

Como controle positivo, em \(28\) os quatro radicandos, na ordem antecessor superior, antecessor inferior, sucessor superior e sucessor inferior, são \(137,273,329,465\). Os passos são \(11,11,13,13\) e as normas \(22,22,-26,-26\). Com coeficiente 1, os conjuntos de traços em módulo 79 são \(\{\pm15\},\{\pm19\},\{\pm15\},\{\pm19\}\). Módulo 403, ambos os lados realizam todos os traços locais em cada centro, incluindo os traços originais \(15\) e \(19\).

## Certificação da enumeração integral

Nos exemplos, 2 e o primo do passo são distintos e decompostos. Os quatro ideais de norma \(2s\) são \(I_b=(2s,(b+\sqrt d)/2)\), com \(b^2\equiv d\bmod8s\) e \(0\le b<4s\). O quociente pelo ideal é \(\mathbb Z/(2s)\) via \(\omega\mapsto(1-b)/2\). Para achar um gerador, compare as frações contínuas de \(\omega\) e de \((b+\sqrt d)/(4s)\). Se \(\kappa_i\) e \(\kappa_{i+1}\) são quocientes completos consecutivos e \(a_i=\lfloor\kappa_i\rfloor\), os módulos correspondentes satisfazem
\[
 \mathbb Z+\mathbb Z\kappa_i
    =(\kappa_i-a_i)(\mathbb Z+\mathbb Z\kappa_{i+1}).
\]
No primeiro estado do ciclo escolhido em comum, o quociente dos dois produtos desses fatores, vezes \(2s\), gera \(I_b\). A falta de cauda comum exclui principalidade pelo critério unimodular. Todos os produtos são em \(\mathbb Q(\sqrt d)\), sem arredondamento. [Justificativa das caudas e recorrência](../classe-biquadratica/NormaNoSucessor.md)

Para conferir a unidade, escreva-a como \((X+Y\sqrt d)/2>1\) com \(X,Y>0\). Se a norma é \(\pm1\), \(X^2-dY^2=\pm4\) e \(\gcd(X,Y)\in\{1,2\}\). Como todos os \(d\) usados excedem 64, vale
\[
 \left|\frac XY-\sqrt d\right|
  = \frac{4}{Y^2(X/Y+\sqrt d)} < \frac1{2Y^2}.
\]
A fração reduzida é convergente de \(\sqrt d\) pelo critério de Legendre. Percorrer os denominadores até ultrapassar o menor \(Y\) já encontrado de norma \(+1\) certifica a unidade mínima. Para uma norma fixa, \(Y\) cresce com o valor da unidade acima de 1. O grupo das unidades com primeira imagem positiva é cíclico: em cada intervalo compacto de valores acima de 1 só há um número finito, pois a conjugada é \(\pm1/\varepsilon\) e as coordenadas são inteiras. A menor não trivial gera o grupo por divisão por suas potências. Se existe unidade de norma \(-1\), essa menor unidade tem norma \(-1\) e seu quadrado é a menor de norma \(+1\). Seu \(Y\) é menor que o \(Y\) do quadrado, pois \(\eta+1/\eta=Y\sqrt d>8\) implica \(\eta-1/\eta>1\). Portanto a mesma busca também decide se é possível trocar o sinal da norma de um gerador. [Critério de Legendre, Teorema 8.1.5](https://www.staff.science.uu.nl/~beuke106/getaltheorie/getalscript.pdf)

~~~sh
python -B check_unit_orbits.py
~~~

## Uma família de passos primos excluídos

O testemunho fixa um campo e um módulo, \(K=\mathbb Q(\sqrt{1284377})\) e \(m=79\). Ponha \(q_0=1361\) e fixe a classe de um dos ideais \(\mathfrak q_0\mid q_0\) no grupo de classes a raio com módulo \(79\mathcal O_K\) e os dois lugares reais. Se \(q\) é um primo racional decomposto em \(K\) com algum \(\mathfrak q\mid q\) nessa mesma classe, escreva
\[
 \mathfrak q\,\mathfrak q_0^{-1}=(\beta),
 \qquad \beta\equiv1\bmod79\mathcal O_K,\quad
 \beta\text{ totalmente positivo}.
\]
Aqui a congruência é local nos primos do módulo. Temos \(N(\beta)=q/q_0\), portanto \(q\equiv q_0\bmod79\). Multiplicar por \(\beta\) ou por \(\bar\beta\), conforme o ideal acima de \(q_0\), leva bijetivamente os conjuntos de geradores de norma \(-2q_0\) aos de norma \(-2q\) nos quatro ideais correspondentes. Os resíduos módulo 79 são preservados. Logo existem geradores integrais de norma \(-2q\), mas nenhum tem coeficiente \(1\bmod79\). Já a equação local com qualquer \(v\equiv1\bmod79\) admite traço \(\pm3\bmod79\).

Há densidade positiva de tais \(q\). O corpo de classes a raio é galoisiano sobre \(\mathbb Q\) porque o módulo é estável pela conjugação de \(K\). A classe fixada determina, via Artin, uma classe de conjugação no grupo sobre \(\mathbb Q\) composta pelo elemento correspondente e, possivelmente, seu conjugado. Chebotarev fornece densidade positiva de primos racionais com esse Frobenius, todos decompostos em \(K\), com algum ideal sobre \(q\) na classe fixada. Assim um triplo de qualquer altura é excluído caso o discriminante sucessor tenha parte livre de quadrados \(1284377\), coeficiente \(v\equiv1\bmod79\) e passo \(q\) nessa classe a raio. A densidade se refere aos passos primos, e não assegura que esses discriminantes surjam como prefixos genuínos em infinitos cruzamentos. [Reciprocidade e densidade de Chebotarev](https://www.jmilne.org/math/CourseNotes/cft.html)

Pode-se tomar \(403\) no lugar de \(79\) em todo esse argumento. A nova família mantém os geradores que atingem o coeficiente \(1\) separadamente em 13 e 31, e mantém a impossibilidade de atingir o coeficiente \(1\) nos dois módulos ao mesmo tempo.

## Controle independente de um primo auxiliar cúbico

Para os dois campos do corte \(B=564\), o primo \(146983\) também distingue os dois coeficientes ao mesmo tempo. Com \(C=\Delta_-+8p=\Delta_+-8q\), escolha as raízes de \(C,\Delta_-,\Delta_+\) dadas por \(17985,140735,48641\bmod146983\). Os dois quocientes \((\sqrt C+\sqrt{\Delta_\pm})/(\sqrt C-\sqrt{\Delta_\pm})\) reduzem a \(36029,129097\); elevar à potência \((146983-1)/3\) dá \(52660\) em ambos, diferente de 1.

Todo elemento integral de norma \(2p\) ou \(-2q\) produz, dividindo por seu conjugado, uma unidade de norma \(+1\) fora dos primos acima de 2 e do passo correspondente. No primeiro campo, \(p\) é inerte. No segundo, \(q\) é decomposto. Em cada primo racional decomposto do conjunto, o certificado encontra um gerador de norma positiva do quadrado de um dos dois ideais acima do primo. Dividir esse gerador pelo primo racional dá um elemento de norma 1 com vetor de valuações \((1,-1)\) nesse par e zeros nos demais. Esses elementos, junto com as unidades globais, geram o grupo de norma 1 em questão, pois a norma força valuações opostas em cada par e nulas nos inertes.

No campo antecessor, a unidade fundamental de norma 1 e o gerador para 2 dão resíduos \(48188,71325\). No sucessor, a unidade e os geradores para 2 e \(q\) dão \(36304,98032,1420\). Todos são cubos módulo \(146983\). Assim os quocientes prescritos, que são não cubos, não podem vir de um gerador global com o coeficiente exigido módulo esse primo, apesar de os traços locais existirem. [Certificado separado](check_selective_prime.py)
