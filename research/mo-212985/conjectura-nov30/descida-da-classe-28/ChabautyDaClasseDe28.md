# A direção de 28 é única em sua classe

**Se \(a,b\) são inteiros positivos, ímpares e coprimos, com \(1<b/a<\sqrt2\), e**
\[
 2a^2-b^2=89u^2,\qquad 2b^2-a^2=497v^2,\qquad
 9b^2-8a^2=161w^2
\]
**para inteiros \(u,v,w\), então \((a,b)=(15,19)\).** A demonstração usa uma única quártica de gênero 1 sobre \(\mathbb Q(\sqrt2)\), uma cota de posto por descida por 2-isogenia e um cálculo de Chabauty no primo cindido 17. O resultado vale sem limite de altura. Com a distribuição obrigatória dos três fatores e a exclusão dos múltiplos, isso deixa 28 como único encontro na classe \(d=145337\). [Distribuição das classes e exclusão dos múltiplos](../cinco-termos-reais/ClasseDe28.md)

## Um único recobrimento sobre \(\mathbb Q(\sqrt2)\)

Escreva \(s=\sqrt2,\ K=\mathbb Q(s)\) e \(\epsilon=1+s\). O anel \(\mathbb Z[s]\) é euclidiano pela norma absoluta. Arredondar independentemente os dois coeficientes de um elemento de \(K\) produz erro de norma absoluta no máximo \(1/2\). As unidades são \(\pm\epsilon^n\). Para ver isso, multiplique uma unidade positiva por uma potência de \(\epsilon\) até obter \(1\le \alpha<\epsilon\). Como \(\bar\alpha=\pm1/\alpha\), o coeficiente inteiro de \(s\) tem valor absoluto menor que 1.

Módulo 3, a terceira equação dá \(a^2\equiv2w^2\), portanto \(3\mid a,w\). Use as duas formas lineares
\[
 \ell_2=a+bs,\qquad \ell_3=b+(2a/3)s .
\]
Cada forma é coprima à sua conjugada em \(\mathbb Z[s]\). Um ideal primo comum dividiria os dois coeficientes ou estaria acima de 2. Os coeficientes são coprimos pelas hipóteses sobre \(a,b\) e as normas são ímpares. Temos \(N(\ell_2)=-497v^2\) e \(N(\ell_3)=161(w/3)^2\).

Mantenha \(b>0\) e, se preciso, troque o sinal de \(a\) para que \(11-5s\) divida \(\ell_2\). A troca \(a\mapsto -a\) permuta as duas orientações no primo 71. A desigualdade \(|a|<b\) garante \(\ell_2>0,\ \bar\ell_2<0\) e \(\ell_3,\bar\ell_3>0\) nas duas possibilidades de sinal. Assim as classes das unidades são \(\epsilon\) e 1, respectivamente. Os fatores acima de 7 são \(3\pm s\), os de 71 são \(11\pm5s\) e os de 23 são \(5\pm s\).

Os fatores de 7 que entram em \(\ell_2,\ell_3\) são conjugados. No lugar em que \(a/b=-s\), a redução de \(\ell_3/b\) vale \(-1/3\), enquanto no lugar conjugado vale \(7/3=0\). Logo \(\ell_2\ell_3\) tem apenas as classes \(7\epsilon(11-5s)(5\pm s)\) em \(K^\*/K^{\*2}\).

No lugar conjugado de \(11-5s\) sobre 71, faça \(s\mapsto-11/5\). A normalização anterior exige \(a/b\equiv-11/5\) módulo 71, e
\[
                 \ell_2\ell_3/b^2\equiv -(14/3)(11/5)\not\equiv0 .
\]
O ponto \((a,b)=(15,19)\) tem essa redução e fornece a classe \(\delta_0=(15+19s)(19+10s)=665+511s\). A outra classe difere por 23, pois \((5+s)/(5-s)=(5+s)^2/23\). Como \(23\) é não resíduo módulo 71, a outra classe é impossível. Segue que **\(\ell_2\overline{\ell_3}\) tem sempre a classe**
\[
                        \delta=(15+19s)(19-10s)=-95+211s .
\]
De fato, \(\overline{\ell_3}/\ell_3\) tem classe 161, a mesma que no ponto conhecido. [Verificação local e aritmética de \(K\)](conferir_descida.py)

Parametrize \(2a^2-b^2=89u^2\) por retas pela solução \((15,19,1)\). Com parâmetro \(\tau\in\mathbb P^1(\mathbb Q)\), temos \((a:b:u)=(A:B:V)\), onde
\[
 A=-15\tau^2+38\tau-30,\qquad
 B=19\tau^2-60\tau+38,\qquad V=2-\tau^2.
\]
Isso dá um ponto na quártica \(H/K\)
\[
 z^2=F(\tau)/(3\delta),\qquad F=(A+sB)(3B-2sA).
\]
O produto das formas cancela o quadrado da escala projetiva. As duas razões que anulam os fatores de \(F\) são distintas e diferentes dos dois valores de ramificação da cônica sobre a razão \(b/a\). Logo \(F\) tem quatro raízes distintas. O tratamento de \(\tau=\infty\) usa as formas homogêneas de grau dois.

## O posto é um

Escreva \(\tau_0=30/19,\ h=\tau-\tau_0,\ q=-178/361\) e
\[
 F(\tau_0+h)/(3\delta)=q^2+d h+c h^2+b_3 h^3+a_4 h^4 .
\]
O ponto \((h,z)=(0,q)\) é a origem. O modelo de Weierstrass \(W\) e a mudança de coordenadas são
\[
\begin{aligned}
 W:\quad y^2&=x^3+c x^2+(db_3-4q^2a_4)x
                +q^2 b_3^2+a_4d^2-4q^2a_4c,\\
 x&=\frac{2q(z+q)+dh}{h^2},&
 y&=\frac{(x^2-4q^2a_4)h-dx-2q^2b_3}{2q},\\
 h&=\frac{2qy+dx+2q^2b_3}{x^2-4q^2a_4}.
\end{aligned}
\]
As fórmulas seguem completando o quadrado na equação quadrática em \(h\) obtida ao eliminar \(z\).

Os invariantes clássicos do quártico \(F\) são \(I=6907112,\ J=-12813516544s\). O modelo curto de \(W\) tem coeficientes \(-I_f/3,-J_f/27\) para \(f=F/(3\delta)\). No modelo com coeficientes \(-27I,-27J\) do quártico \(F\), a torção por \(s\) dá os coeficientes \(-47088\cdot89^2,1963008\cdot89^3\). Os coeficientes \(-47088,1963008\) dão a raiz 192 e a translação \(x=36X+192,\ y=216Y\) produz \(Y^2=X(X^2+16X+49)\). Reunindo as torções, \(W\) é isomorfa sobre \(K\) a
\[
 E:\quad Y^2=X(X^2+16\mu X+49\mu^2),\qquad
 \mu=16554+4539s=89\cdot3s\epsilon(11-5s)(5+s).
\]
A classe de \(\mu\) é a de \(89s(3\delta)\). O 2-isógeno é
\[
 \widehat E:\quad Y^2=X(X^2-32\mu X+60\mu^2).
\]
Para \(Y^2=X(X^2+A_2X+B_2)\), a imagem da descida pelas abscissas em \(K^\*/K^{\*2}\) tem representantes quadrado-livres \(d_1\) suportados nos divisores primos de \(B_2\), com unidade entre \(\{\pm1,\pm\epsilon\}\). Fora desses divisores, a valoração de \(X\) é par, seja ela positiva ou negativa. Cada representante da imagem precisa satisfazer localmente
\[
        N^2=d_1 M^4+A_2 M^2 L^2+(B_2/d_1)L^4,
\]
com \((M,L)\) localmente primitivo. As duas cartas \((M,L)=(r,1),(1,r)\), nesta última com \(r\) no ideal maximal, cobrem todas as possibilidades. [Descida por 2-isogenia, Silverman e Tate](https://mathoverflow.net/questions/168644/is-there-is-a-known-relation-or-expression-containing-the-algebraic-rank-r)

O verificador enumera os divisores quadrado-livres e testa ambas as cartas. Para \(E\), os primos são \(s,3,5+s,11-5s,19\pm15s,3\pm s\). Para \(\widehat E\) saem \(3\pm s\) e entra 5. Nos lugares cindidos sobre 23, 71 e 89 que dividem \(\mu\), escreva \(\mu=\pi \mu_0\). Se \(\pi\nmid d_1\), é necessário que \(d_1\) ou \(B_2/(\pi^2d_1)\) seja quadrado residual. Se \(d_1=\pi d_0\), o termo de valoração um precisa cancelar. Isso requer uma raiz residual \(Z\) de
\[
 Z^2+(A_2/\pi)Z+B_2/\pi^2
\]
com \(Z/d_0\) quadrado não nulo. Nos demais lugares usam-se diretamente os quadrados nos anéis residuais. Os totais de classes sobreviventes são os seguintes.

| Testes acumulados | \(E\) | \(\widehat E\) |
|---|---:|---:|
| Lugares reais e cindidos sobre 23, 71, 89 | 8 | 64 |
| Módulo \(7^3\) nas duas imersões sobre 7 | 8 | 16 |
| Módulo \(s^{15}\) | 1 | 8 |
| Módulo \(3^4\) | 1 | 8 |
| Módulo \(5^3\) | 1 | 8 |

As contagens são cotas superiores para as imagens globais, pois somente condições necessárias foram usadas. Para o par de isogenias, o produto das ordens das imagens é \(2^{r+2}\), com \(r=\operatorname{rank}E(K)\). Com efeito, \(E(K)[2]\) tem ordem 2 e o ponto não trivial do núcleo da isogenia dual tem imagem \(60\mu^2\), não quadrada em \(K\), pela descida no outro lado. Da composição que dá multiplicação por 2 segue a fórmula. Assim \(r\le1\). [Verificador da descida](conferir_descida.py)

As reduções boas em \(s=6\bmod17\) e \(s=8\bmod31\) têm ordens 24 e 28. Como \(17\nmid28\) e \(31\nmid24\), a injeção da torção de ordem prima ao característico dá ordem de torção divisora de 4. A 4-torção exigiria \(2\mu\) ou \(30\mu\) quadrado, pelos pontos que duplicam para \((0,0)\), com \(X=\pm7\mu\). Isso é impossível, pois \(N(\mu)=(89\cdot3)^2\cdot3266\) não é quadrado. A torção é, portanto, exatamente \(\{O,T\}\) de ordem 2. Os quatro pontos distintos
\[
             (\tau,z)=(30/19,\pm178/361),\qquad(19/15,\pm89/225)
\]
existem em \(H(K)\) e mostram \(r=1\). Denote por \(P\) o ponto \((19/15,-89/225)\) em \(W\) e por \(T\) o de sinal positivo no mesmo \(\tau\). O verificador obtém \(T\) com \(y=0\) e \(P\) com \(y\ne0\). [Contagens de pontos e mudança de modelo](conferir_chabauty.py) · [Redução da torção, Silverman](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

## Chabauty no primo cindido 17

Use as duas imersões de \(K\) em \(\mathbb Q_{17}\) com \(s\equiv6,11\). O verificador confere redução boa nas duas, enumera os dois grupos de 24 elementos e mantém a união dos subgrupos \(\langle R,\bar T\rangle\) do produto que contêm \(\bar P\), com \(R\) percorrendo o produto. A imagem real de redução está nessa união, pois \(E(K)\) é gerado por um gerador livre \(G\) e \(T\). A união tem 12 elementos. Impor que as duas reduções de \(\tau\) coincidam, condição necessária para \(\tau\) racional, deixa exatamente os quatro pares na tabela. A enumeração inclui \(\tau=\infty\).

Seja \(D=[24]P\). Com parâmetro formal \(w=-x/y\) em \(W\), a aritmética exata em \(K\) dá
\[
                    (w_+(D),w_-(D))/17\equiv(8,9)\pmod{17}.
\]
Escreva \(P=kG+T_0\), com \(T_0\) de torção. Então \(17\nmid k\), pois \([24]G\) está no núcleo de ambas as reduções e \([17]\) aumenta em pelo menos um a valoração de seu parâmetro formal. Basta uma componente de valoração exatamente um para certificar esse fato.

| Ponto conhecido | \(\tau\bmod17\) | \(z_+\bmod17\) | \(z_-\bmod17\) | \(8z_+-9z_-\bmod17\) |
|---|---:|---:|---:|---:|
| \(O\) | 15 | 15 | 15 | 2 |
| Outro ponto em \(30/19\) | 15 | 2 | 2 | 15 |
| \(T\) | 16 | 1 | 1 | 16 |
| \(P\) | 16 | 16 | 16 | 1 |

Para excluir um segundo ponto no mesmo par de discos, suponha que dois pontos de parâmetros racionais \(Q,Q'\) estejam nele. A diferença \(R=Q'-Q\) está no núcleo das duas reduções. Temos
\[
                     [24k]R=[m]D
\]
para algum inteiro \(m\). Se \(m=0\), \(R\) é de torção e portanto nulo no núcleo. Se \(m\ne0\), escreva \(e=v_{17}(m)\). O logaritmo formal é isométrico no núcleo e coincide com \(w\) módulo \(w^2\) em 17. Como 24 e \(k\) são unidades, obtemos
\[
  (w_+(R),w_-(R))/17^{e+1}
       \equiv \frac{m/17^e}{24k}(8,9)\pmod{17}.
\]
Na quártica, \(d\tau=-2z\,dx/(2y)\). O sinal resulta de \(w=-h/(2q)+O(h^2)\) na origem. A identidade de diferenciais se propaga na curva, pois os dois diferenciais invariantes são proporcionais. Os modelos próprios lisos de boa redução identificam os discos da quártica com os de \(W\). Nos quatro pares, \(\tau\) é finito e a expansão local integral por translação dá \(\tau(Q+R)-\tau(Q)\equiv-2z(Q)w(R)\pmod {17^{e+2}}\) em cada componente. A diferença entre as duas mudanças, no dígito de ordem \(17^{e+1}\), é não nula pela última coluna da tabela. Isso contraria a racionalidade de ambos os parâmetros. O argumento usa apenas a saturação em 17 e a enumeração finita, sem determinar o índice global de \(P\) no grupo livre. [Cálculo de redução e parâmetros formais](conferir_chabauty.py) · [Logaritmo formal, Silverman, cap. IV](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

Cada um dos quatro pares já contém o ponto conhecido correspondente. Assim os únicos parâmetros racionais de \(H(K)\) são \(30/19\) e \(19/15\). A parametrização da cônica dá \(|B/A|=19/15\) em ambos, como requerido.

## Reprodução

Use apenas a biblioteca padrão do Python.

```text
python -B conferir_descida.py
python -B conferir_chabauty.py
```

O controle independente em PARI/GP reproduz os parâmetros formais \((8,9)\) e as ordens residuais \((24,24,28)\). [Controle em GP](conferir_modelo.gp)

Um terceiro cálculo confere diretamente o isomorfismo entre os dois modelos de Weierstrass, a boa redução da quártica em ambos os lugares sobre 17 e uma contagem adicional no primo inerte 11. [Verificação do isomorfismo e das reduções](../chabauty-inerte/conferir_inerte.py)
