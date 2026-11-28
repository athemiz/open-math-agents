# Auditoria da obstrução elíptica em p = 1327

Sejam $A=1067088$, $B=1273488$ e $E$ a curva $y^2=x(x+A)(x+B)$. Não existem três quadrados racionais $z,z+A,z+B$ com $v_2(z)=0$. O posto de $E$ é exatamente um. O cálculo de posto abaixo usa uma descida por 2-isogenia e aritmética modular exata.

## Redução de escala

Suponha que os três quadrados existam, com raízes $r_0,r_1,r_2$. Todos são unidades de $\mathbb Z_2$ porque $A,B$ são pares. Escolha os sinais para que as três raízes sejam congruentes módulo 4. Ponha

$$
X_0=(r_0+r_1)(r_0+r_2),\qquad
Y_0=(r_0+r_1)(r_0+r_2)(r_1+r_2).
$$

As diferenças dos quadrados dão $X_0+A=(r_0+r_1)(r_1+r_2)$ e $X_0+B=(r_0+r_2)(r_1+r_2)$. Assim $(X_0,Y_0)\in E(\mathbb Q)$ e $v_2(X_0)=2$, pois cada soma de duas raízes tem valoração um. A mudança $(x,y)=(X_0/4,Y_0/8)$ produz um ponto com $v_2(x)=0$ em $E'$ de coeficientes $A/4=266772$, $B/4=318372$.

## Impossibilidade direta pelos lugares 2 e 5

Divida mais uma vez as coordenadas de $E'$ por 4 e 8, obtendo uma curva de parâmetros $a_0=66693$ e $b_0=79593$. Traslade o índice para $u=x/4+79593$. A equação fica

$$
v^2=u(u^2+au+c),\qquad
a=-92493,\quad c=1026749700=2^2\,3^2\,5^2\,43^2\,617.
$$

Se $x$ é uma unidade no modelo $E'$, os três fatores daquele modelo são unidades e o produto é congruente a $x$ módulo 8. Portanto $x\equiv1\bmod8$. Segue que $u=(x+318372)/4$ tem classe 5 em $\mathbb Q_2^\times/\mathbb Q_2^{\times2}$. Além disso $u>0$ porque $a<0<c$ e o produto é negativo se $u<0$. O caso $u=0$ tem $x=-318372$, cuja valoração é dois.

Escreva $u=d(m/n)^2$, com $d$ inteiro positivo livre de quadrados e $(m,n)=1$. Todo primo que divide $d$ divide $c$. De fato, uma valoração negativa de $u$ é par porque $u^3$ é o termo dominante. Uma valoração positiva em um primo que não divide $c$ também é par, pois nesse caso $u^2+au+c$ é unidade. Logo $d$ é ímpar e vale $5\bmod8$. Sem o fator 5, os primos possíveis são $3,43,617$, cujos resíduos geram apenas $\{1,3\}\bmod8$. Assim $5\mid d$.

O ponto exige a equação inteira

$$
w^2=d m^4+a m^2n^2+(c/d)n^4 .
$$

Com efeito, seu lado direito é o quadrado racional $(vn^3/(dm))^2$ e é inteiro. Módulo 5, torna-se $2m^2n^2$. Como 2 é um não resíduo módulo 5, um dos inteiros $m,n$ é múltiplo de 5. O outro não é múltiplo de 5 pela coprimalidade. As valorações de $d$ e $c/d$ são ambas um, então o lado direito tem exatamente valoração um. Isso contradiz a equação. Esta demonstração dispensa o cálculo de posto.

## Certificado de posto superior

A descida por 2-isogenia do modelo trasladado considera também o modelo dual de parâmetros $-2a=184986$ e $a^2-4c=4447956249$. A imagem de cada modelo na primeira classe quadrada é um subconjunto dos divisores livres de quadrados com sinal do termo constante, incluindo 1 no infinito e a classe do termo constante na raiz zero. Para cada candidato $d$ testa-se a quártica da seção anterior módulo $p^k$. Todo par primitivo $(m,n)$ tem pelo menos uma coordenada unidade. Em cada chart normaliza-se essa coordenada a 1. Basta então testar se o valor é quadrado no anel finito. Em particular não se usa nenhuma afirmação de suficiência local.

| Modelo | Módulos | Classes sobreviventes |
| --- | --- | --- |
| Trasladado | real, 16, 25 | 1, 129, 617, 79593 |
| Dual | 27, 121, 2209 | 1, 43 |

No primeiro modelo os três testes excluem respectivamente 32, 24 e 4 candidatos. No dual, excluem 24, 4 e 2. O produto dos tamanhos das duas imagens é $2^{r+2}$. De fato, são os índices das imagens das duas isogenias duais, cuja composição é $[2]$. O kernel da isogenia dual está na imagem da primeira, porque o modelo original tem as outras duas raízes racionais. Assim o produto dos índices é $[E(\mathbb Q):2E(\mathbb Q)]=2^{r+2}$. Temos $r\le1$. [Cohen, descrição da descida por 2-isogenia](https://swc-math.github.io/aws/2006/06CohenExtract.pdf), [Elkies, notas sobre isogenias e classes quadradas](https://people.math.harvard.edu/~elkies/M223.24/index.html)

## Norma, duplicação e classes de Kummer

Para o ponto GP

$$
G=\left(\frac{1763482288}{154449},\frac{7635150003174400}{60698457}\right),
$$

os três fatores são exatamente $43(6404/393)^2$, $43(62240/393)^2$ e $(445480/393)^2$. O produto das três raízes listadas, multiplicado por 43, é a coordenada positiva $y(G)$. A norma é portanto $y(G)^2$ e a imagem de Kummer é $(43,43,1)$. A fórmula $x(2G)=(x(G)^2-AB)^2/(4y(G)^2)$ dá

$$
x(2G)=\frac{468914329059414687671814749161}{16074093371281232268996},
\qquad v_2(x(2G))=-2 .
$$

Em $E'$ a valoração depois da duplicação é $-4$. O próprio ponto $G$ tem valoração da coordenada $x$ igual a 4, que passa a 2 em $E'$. Depois da segunda divisão de coordenadas ele tem valoração zero. É essencial distinguir as escalas.

Para as classes de Kummer use as três coordenadas na ordem $(x,x+A,x+B)$. Numa raiz, substitua a coordenada nula pelo produto das outras duas diferenças. As escalas de coordenadas multiplicam os argumentos por quadrados e preservam as classes.

| Ponto | Classes sobre $\mathbb Q$ | Classes sobre $\mathbb Q_2$ |
| --- | --- | --- |
| $O$ | $(1,1,1)$ | $(1,1,1)$ |
| $(0,0)$ | $(318989,66693,79593)$ | $(5,5,1)$ |
| $(-A,0)$ | $(-66693,-517,129)$ | $(3,3,1)$ |
| $(-B,0)$ | $(-79593,-129,617)$ | $(7,7,1)$ |
| $G$ | $(43,43,1)$ | $(3,3,1)$ |

As reduções boas nos primos 7 e 13 têm respectivamente 8 e 16 pontos, o que exclui torção ímpar. Cada ponto não trivial de ordem dois tem classe de Kummer não trivial, de modo que nenhum é dobro de ponto racional e não há torção de ordem quatro. Assim a torção é $(\mathbb Z/2)^2$. A classe de $G$ é independente das duas classes dos geradores da torção, pois todos os três elementos não triviais do subgrupo de torção têm terceira coordenada global diferente de 1. Logo existem oito classes no quociente por 2, o posto é um e as classes da tabela geram o quociente. Isto não requer saturar $G$ como gerador de todo o grupo.

Localmente a tabela gera apenas quatro classes, sempre com terceira coordenada 1. Um ponto unitário em $E'$ teria classe $(1,5,5)$, dando uma segunda demonstração da obstrução. O [verificador](auditar_isogenia_1327.py) confere o posto superior, a norma, as classes e a fórmula de duplicação com inteiros e frações exatos.
