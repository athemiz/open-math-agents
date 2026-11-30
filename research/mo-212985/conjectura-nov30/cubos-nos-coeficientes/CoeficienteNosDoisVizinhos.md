# Um primo distingue o coeficiente prescrito em dois prefixos vizinhos

Seja \(Y=T(t)=C(B)\) um encontro inferior, onde \(T(j)=j(j+1)/2\), \(P(j)\) soma os primos até \(j\) e \(C(j)=T(j)-P(j)\). Seja \(p\) o primeiro primo com \(P(p)\ge Y\) e \(q\) seu sucessor. Fixe uma das duas coordenadas centrais
\[
       C=8P(p)+1\quad\hbox{ou}\quad C=8(P(p)+P(B))+1 .
\]
Aqui \(C\) sem argumento denota esse inteiro. Os radicandos vizinhos são \(A_-=C-8p,\ A_+=C+8q\), com \(n_-=2p,\ n_+=-2q\). Escreva \(A_i=d_i f_i^2\), com \(d_i\) livre de quadrados; na aplicação todos os \(A_i\) são positivos e iguais a 1 módulo 8. Num encontro triplo, para \(K_i=\mathbb Q(\sqrt{d_i})\), existe o inteiro algébrico
\[
          \alpha_i=(z+f_i\sqrt{d_i})/2,\qquad
          N(\alpha_i)=n_i,\qquad z^2=C .
\]
Uma norma integral com outro coeficiente pode ocorrer num corte falso. Em \(B=564\), por exemplo, a norma do sucessor existe, mas todos os seus geradores têm coeficiente incompatível com \(f_+\) módulo 79. [Órbitas integrais verificadas](../ordens-dos-vizinhos/OrbitasDosCoeficientes.md).

**Teorema.** Suponha \(2<p<q\), que \(C\) não seja quadrado, \(\gcd(C,pq)=1\) e \(d_-,d_+>1\). Há um conjunto de primos auxiliares \(\ell\), de densidade natural relativa aos primos pelo menos \(1/26244\), com as duas propriedades seguintes.

1. As duas equações de norma admitem soluções em \(\mathbb Z_\ell\) com os coeficientes **exatos** \(f_-,f_+\) e o mesmo traço. Há inclusive duas escolhas de sinal para a raiz local de \(C\).
2. Para cada \(i\), **nenhum** inteiro algébrico global \((u+v\sqrt{d_i})/2\) de norma \(n_i\) tem \(v\equiv f_i\bmod\ell\). Tampouco se obtém o coeficiente oposto, por conjugação. Isso vale simultaneamente nos dois campos e inclui todos os ideais e todas as potências de unidades.

O limite inferior é independente dos corpos, dos reguladores e da altura do corte. O menor primo suficiente é limitado incondicionalmente por uma potência absoluta de \(p\) na faixa em aberto. A prova abaixo dá constantes, muito grandes, para essa afirmação.

## Grupos de unidades e dois elementos independentes

Ponha \(F=\mathbb Q(\sqrt C,\sqrt{A_-},\sqrt{A_+},\zeta_3)\), de grau no máximo 16. Para cada lado tome \(\Lambda_i\), o grupo dos elementos de norma 1 em \(K_i\) cujas valorações podem ser não nulas apenas nos primos acima de \(2\) e do primo do passo \(s_i\) (\(s_-=p,\ s_+=q\)). O posto de \(\Lambda_i\) é no máximo 3. Em cada primo racional decomposto, as duas valorações de um elemento de norma 1 são opostas e contribuem no máximo um parâmetro. No caso inerte ou ramificado a única valoração é zero. O núcleo das valorações é o grupo de unidades de norma 1 de um corpo quadrático real, de posto 1. A torção \(\{\pm1\}\) é formada por cubos. Portanto a imagem conjunta dos dois grupos em \(F^\times/F^{\times3}\) tem dimensão \(h\le6\).

Em \(F\) defina
\[
          w_i=\frac{\sqrt C+\sqrt{A_i}}{\sqrt C-\sqrt{A_i}}.
\]
Cada conjugado de \(w_i\) é \(w_i\) ou \(w_i^{-1}\). Como \(C\) é ímpar e coprimo a \(pq\), é coprimo a ambos os \(A_i\). Um fator primo com expoente ímpar em \(C\) está ausente dos dois \(A_i\). Assim a classe de \(C\) é independente das classes de \(A_-,A_+\) em \(\mathbb Q^\times/\mathbb Q^{\times2}\). Existe um automorfismo \(\tau\) que troca o sinal de \(\sqrt C\) e fixa os dois campos \(K_i\). Ele se estende a \(F\) e leva cada \(w_i\) a \(w_i^{-1}\).

Em um primo de \(F\) acima de \(s_i\), a soma e a diferença de raízes que formam \(w_i\) são inteiras. Não podem ser ambas não unidades, pois sua soma é \(2\sqrt C\), uma unidade. O produto é \(C-A_i=4n_i=\pm8s_i\). Logo \(v(w_i)=\pm e\), onde \(e\) é o índice de ramificação. Todo índice de ramificação em \(F/\mathbb Q\) é potência de 2, portanto \(3\nmid e\). No mesmo primo, \(w_j\) do outro lado é unidade, pois \(s_i\ne s_j\).

Se \(w_-^a w_+^b=\lambda v^3\) em \(F\), com \(\lambda\) no grupo gerado pelos dois \(\Lambda_i\), aplique \(\tau\) e divida pela relação original. Segue que \(w_-^{-2a}w_+^{-2b}\) é cubo. As valorações respectivamente acima de \(p\) e \(q\) impõem \(3\mid a\) e \(3\mid b\). As duas classes são independentes módulo o subespaço das unidades, mesmo se \(K_-=K_+\).

## Primos que aceitam as raízes e rejeitam os geradores

Seja \(M\) o corpo obtido de \(F\) adjungindo as raízes cúbicas dos elementos de ambos os grupos e de \(w_-,w_+\). É uma extensão finita de Galois de \(\mathbb Q\), pois os grupos e os dois pares de elementos inversos são preservados por conjugação e \(F\) contém \(\zeta_3\). Pela dualidade de Kummer, \(\operatorname{Gal}(M/F)\) é o dual do espaço de dimensão \(h+2\) gerado pelas classes acima. Exatamente quatro caracteres são triviais nos dois grupos e não triviais em **ambas** as direções \(w_-,w_+\). Eles formam um subconjunto estável por conjugação no grupo total. Chebotarev fornece a densidade exata desse conjunto de Frobenius,
\[
     \frac{4}{[F:\mathbb Q]\,3^{h+2}}\ \ge\ \frac{4}{16\cdot3^8}
                       =\frac1{26244}.
\]
Outros primos também podem excluir coeficientes. [Kummer e reduções de grupos multiplicativos, Debry e Perucca](https://arxiv.org/abs/1312.6620) · [Chebotarev e condições de Frobenius, Ahn e Kwon](https://arxiv.org/abs/1807.00508).

Tome um desses primos fora dos divisores de \(6pqCA_-A_+\). Ele se decompõe completamente em \(F\). Todas as reduções das unidades de \(\Lambda_-,\Lambda_+\) são cubos em \(\mathbb F_\ell^\times\), enquanto \(w_-,w_+\) e seus inversos são não cubos. Em \(\mathbb Z_\ell\), uma raiz \(z_\ell=\sqrt C\) dá as soluções locais das duas normas com os coeficientes prescritos.

Se um inteiro algébrico global \(\alpha=(u+v\sqrt{d_i})/2\) de norma \(n_i\) tivesse \(v\equiv f_i\bmod\ell\), a equação da norma daria \(u^2\equiv C\bmod\ell\). Em um dos fatores decompostos, a redução de \(\alpha/\bar\alpha\) seria \(w_i\) ou \(w_i^{-1}\), conforme a escolha da raiz do traço. Mas \(\alpha/\bar\alpha\in\Lambda_i\). A contradição exclui inclusive os geradores com traço global livre.

## Um limite uniforme para o primeiro primo

Escreva \(H=6pq C A_- A_+\). Acrescente \(\sqrt{\operatorname{rad}(H)}\) ao corpo base e repita a construção de Kummer nesse corpo. A prova pelas valorações permanece válida, inclusive se o novo radical já está no corpo. O grau total \(N\) é no máximo \(32\cdot3^8=209952\). Cada primo de \(H\), incluindo 2 porque seu radical é par e livre de quadrados, fica ramificado no corpo total. Fora de \(H\), os corpos de base são não ramificados. Todos os radicandos cúbicos são unidades locais e o resíduo tem característica distinta de 3, portanto adjungir suas raízes mantém a extensão não ramificada.

Para um corpo de Galois de grau \(N\), o expoente do discriminante racional em \(l\) é no máximo \(N(1+v_l(N))\). De fato, após retirar a parte não ramificada da extensão local, tome um uniformizante da extensão totalmente ramificada de grau \(e\). Na derivada de seu polinômio de Eisenstein, as valorações dos termos não nulos são distintas módulo \(e\); o termo líder tem valoração \(e-1+e v_l(e)\). O expoente da diferente é no máximo essa valoração. Somar as contribuições locais e usar \(e\mid N\) dá a cota anunciada. Segue \(|\Delta|\le (NH)^N\).

A cota de Ahn e Kwon aplicada a uma das classes desejadas dá um primo não ramificado \(\ell\le|\Delta|^{12577}\le(NH)^{12577N}\). Na faixa em aberto a geometria das somas dá \(C<p^2/5,\ 0<A_\pm<p^2,\ q<2p\), e então \(H<12p^8\). Sob a hipótese de Riemann generalizada para o corpo total, a cota efetiva de Chebotarev dá ainda \(\ell\ll(\log p)^2\), pois o grau é limitado absolutamente. A conclusão de densidade e a existência de um limite polinomial são incondicionais. [Limite incondicional, Ahn e Kwon](https://www.numdam.org/item/10.5802/aif.3274.pdf) · [Limite sob ERH, Bach e Sorenson](https://www.ams.org/mcom/1996-65-216/S0025-5718-96-00763-6/S0025-5718-96-00763-6.pdf).

## Aplicação aos cortes da conjectura

Na faixa ainda não coberta, as duas coordenadas centrais são quadrados simultaneamente se e somente se \(P(p)=Y\), pelo espaçamento de uma translação comum de dois quadrados. Quando \(P(p)>Y\), escolha uma coordenada não quadrada. Se \(p\) ou \(q\) divide \(C\), já existe obstrução direta, pois \(0<C<p^2<q^2\). Se algum \(A_i\) for quadrado, \(C\) e \(A_i\) tampouco podem ser simultaneamente quadrados nessa faixa. Suas raízes positivas seriam ímpares menores que \(s_i\), e a diferença dos quadrados é \(\pm8s_i\). Isso exigiria que a soma ou diferença das raízes fosse múltipla de \(s_i\), impossibilidade pela paridade e pelos limites estritos. Em todos os demais casos o teorema fornece o mesmo primo auxiliar para os dois vizinhos. [Espaçamento e limites do corte](../formas-dos-dois-saltos/DoisPesos.md).

O teorema garante um certificado para cada corte falso e preserva a solução \(28\). A etapa em aberto é produzir uma obstrução em **todo** encontro inferior posterior a 28 sem assumir antes que uma coordenada central não é quadrada. A densidade uniforme aqui se refere ao primo auxiliar \(\ell\) com o corte fixo.

## Uma verificação em 146983

Tome \(P(1327)=T(516)=133386\), \(B=564\) o primeiro corte inferior que alcança essa soma, \(P(B)=25800\) e \(q=1361\). Na segunda coordenada, \(C=1273489\), \(A_-=1262873,\ A_+=1284377\), ambos livres de quadrados. Embora a norma do sucessor tenha geradores globais, o **mesmo primo \(146983\)** satisfaz o critério acima nos dois lados. A raiz de traço pode ser \(17985\) e as raízes dos radicandos podem ser \(6248,48641\) respectivamente. Os dois valores de \(w_i\) são \(26864,129097\); elevando ao expoente \((146983-1)/3\) obtêm-se \(94322,52660\), ambos diferentes de 1.

Os dados do certificado contêm, para cada campo, uma unidade de norma 1 cujo expoente no grupo das unidades de norma 1 é primo a 3. Isso se prova exibindo uma redução não cúbica, módulo 43 no primeiro campo e 31 no segundo. Para cada primo racional decomposto \(l\) em \(\{2,s_i\}\) há um elemento \(\pi_l\) de norma absoluta \(l^4\), primitivo em \(l\). As valorações de \(\pi_l/\bar\pi_l\) nesse par de ideais são \(4,-4\) em alguma ordem. No primeiro campo apenas 2 se decompõe; no segundo, 2 e 1361 se decompõem. Para qualquer \(\lambda\in\Lambda_i\), pode-se cancelar as valorações de \(\lambda^4\) usando potências desses quocientes. O restante é unidade de norma 1. Como 4 é primo a 3, basta verificar que os geradores indicados reduzem a cubos. Suas reduções são \(3828,24532\) no primeiro campo e \(36304,107727,116466\) no segundo. Os opostos e inversos dão o mesmo teste. Esse argumento dispensa conhecer a ordem do grupo de classes ou provar que a unidade impressa é fundamental. No primeiro campo já há também uma obstrução local no próprio 1327; a solubilidade local afirmada neste exemplo é em **146983**. [Geradores](generators.json) · [Verificador e busca opcional](replay.py).

No controle \(B=564\), a densidade da condição de Frobenius descrita no teorema é exatamente \(1/8748\). Os três radicandos positivos são independentes módulo quadrados pelas fatorações distintas acima e \(\sqrt{-3}\) acrescenta outro grau dois. Logo \([F:\mathbb Q]=16\). Os postos das duas imagens de unidades são 2 e 3. De fato, os geradores com valorações não nulas dão uma direção por primo decomposto, independente módulo 3 porque as valorações são \(\pm4\), e a unidade restante é não cúbica no respectivo campo pelo certificado. A passagem a \(F\) preserva a independência, pois o grau de cada extensão é primo a 3 e a norma leva a inclusão de uma classe à sua potência por esse grau. As imagens dos dois grupos pertencem a caracteres quadráticos distintos de \(\operatorname{Gal}(F/\mathbb Q)\) e têm interseção zero. A fórmula com \(h=5\) dá o valor anunciado.

O arquivo Lean verifica a implicação algébrica do coeficiente prescrito para qualquer traço em um corpo de característica diferente de 2. Verifica também as duas normas locais, as raízes, os dois não cubos e os cinco cubos, incluindo a redução dos geradores exatos do certificado. A parte de corpos de números e de densidade está provada no texto. [Certificado Lean](CubicResidues.lean) · [Extensão aos quatro campos dos dois centros](QuatroCampos.md).
