# A classe do produto dos dois números triangulares

Escreva \(T(v)=v(v+1)/2\), \(P(v)=\sum_{p\le v}p\) e \(C(v)=T(v)-P(v)\). Num encontro inferior genuíno \(Y=C(B)=T(t)>0\), com \(B\) não primo, ponha \(A=T(B)\), \(U=P(B)\) e \(G=\gcd(U,Y)=\gcd(A,Y)\). Defina
\[
a=A/G=d_a u^2,\qquad b=Y/G=d_b v^2,\qquad
m=a-b=U/G,\qquad D=\operatorname{sf}(AY)=d_a d_b.
\]
As partes livres de quadrados \(d_a,d_b\) são coprimas porque \(a,b\) são coprimos.

**Se \(B>36\,200\,000\,000\,000\) e \(D\le 97\), então \(u,v\ge 101\)**. A conclusão vale em toda altura acima desse limite e se aplica a um encontro inferior isolado. Em particular, os quocientes \(A/G\) e \(Y/G\) têm, cada um, um divisor quadrado de pelo menos \(10\,201\). Nenhum limite sobre as partes livres de quadrados individuais de \(A,Y\) é necessário. A cobertura até o limite inferior deixa \(28\) como único encontro triplo com \(D\le97\) e \(\min(u,v)\le100\). Nesse encontro \(D=35\), \(G=1\) e \((u,v)=(3,2)\). [Problema original](https://mathoverflow.net/questions/212985) · [Cobertura inferior](../../ContinuousCoverage36200.md) · [Limite anterior nas duas classes individuais](../inventario-classes/README.md)

## De uma razão reduzida a uma janela finita

Escreva \(w=\log B\) e \(z=A/U=a/m\). Os Teoremas 1.1 e 1.2 de Axler implicam
\[
  w-0.52<z<w-0.50
  \quad\text{e, portanto,}\quad z+0.50<w<z+0.52 .
\]
De fato, para \(B\) nesta faixa e \(w>31.2\), eles limitam \(2P(B)/B^2\) por \(f_{0.30}(w)\) e \(f_{1.325}(w)\), onde
\[
  f_K(w)=w^{-1}+\tfrac12 w^{-2}+\tfrac12 w^{-3}+K w^{-4}.
\]
Temos \((w-0.52)f_{1.325}(w)<1\), pois \(0.02w^2>0.24w+1.065\) para \(w>31.2\). Também \((w-0.50)f_{0.30}(w)>1+1/(4w^2)>1+1/B\). Para a última desigualdade basta \(e^w>w^6/720>4w^2\). Como \(z=(1+1/B)/(2P(B)/B^2)\), seguem as duas desigualdades. O verificador certifica \(e^{31.2}<36.2\cdot10^{12}\) por arredondamento inteiro. [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf#page=3)

Logo \(z>767/25=30.68\), o que equivale a \(767b>742a\). Além disso \(z\le a\) e \(z=1+b/m\le b+1\). Assim, sem hipótese sobre \(D\),
\[
  w < D\min(u,v)^2+1.52 .
\]
Para qualquer \(D\) e qualquer limite \(H\) de \(\min(u,v)\), basta enumerar as razões \(a/b\) com \(1\le\min(u,v)\le H\), \(a=d_a u^2>b=d_b v^2\), \(d_a d_b=D\), \(\gcd(a,b)=1\) e \(767b>742a\). Para cada \(u\le H\), as últimas desigualdades dão um intervalo finito para \(v\), e vice-versa. A seguir certificamos a janela para \(B\) separadamente para cada uma dessas razões. \(D=1\) é excluído pelo argumento de duas classes iguais. [Classes iguais](../familias-globais-novas/DuasClassesQuadradas.md)

## Frações contínuas para cada razão

Os centros ímpares \(x=2B+1\), \(y=2t+1\) satisfazem
\[
  a y^2-b x^2=m .
\]
Escreva \(g=\gcd(x,y)\), \(x_0=x/g\), \(y_0=y/g\). Então \(g\) é ímpar, \(g^2\mid m\) e
\[
 0<\frac{y_0}{x_0}-\sqrt{b/a}
   =\frac{m}{a g^2 x_0^2(y_0/x_0+\sqrt{b/a})}
   <\frac1{2x_0^2}.
\]
A última desigualdade segue de \(m/a<25/767\) e \(b/a>742/767>1/4\), que dão \(y_0/x_0+\sqrt{b/a}>1\). Portanto \(y_0/x_0\) é uma convergente de \(\sqrt{b/a}\) pelo critério de Legendre. Para \(D>1\) esta raiz é irracional. Basta percorrer as convergentes até que o denominador ultrapasse o maior \(2B+1\) permitido. A cada convergente com centros reduzidos ímpares, verificam-se todos os \(g\) ímpares com \(g^2\mid m\), a janela para \(B\) e a equação inteira. [Critério de Legendre](https://www.numdam.org/article/JTNB_1994__6_1_81_0.pdf)

O programa de referência calcula \(\lfloor e^{z+0.5}\rfloor\) por baixo e \(\lceil e^{z+0.52}\rceil\) por cima, usando uma grade inteira de passo \(10^{-24}\). Certifica os limites de \(\log 2\) pela série de \(2\operatorname{arctanh}(1/3)\), usa esse intervalo para reduzir o expoente a \([0,1]\), e aplica a série exponencial até grau 30 com resto menor que \(2/31!\). Usa aritmética inteira nas recorrências de \(\sqrt{ab}/a\), nos centros e na equação \(a y^2-b x^2=m\). Os arredondamentos conservadores podem ampliar a janela, o que preserva a exclusão. [Verificador](check_reduced_classes.js)

Para \(D\le97\) e \(H=100\), foram enumeradas 37.975 razões reduzidas e 7.683.007 convergentes, sem nenhum par \((B,t)\) sobrevivente acima da fronteira. A auditoria em Python usa exponenciais intervalares de 70 algarismos e outra forma de calcular a norma da convergente. Se a fração completa seguinte é \((\sqrt{ab}+P_{n+1})/Q_{n+1}\), a norma da \(n\)-ésima convergente é \((-1)^{n+1}Q_{n+1}\), a partir de \(n=0\). Com \(c_{n+1}\) o próximo coeficiente da fração contínua, a verificação indutiva usa
\[
Q_{n+2}=Q_n+2c_{n+1}P_{n+1}-c_{n+1}^2 Q_{n+1}
\]
e a identidade para o termo misto \(a y_n y_{n-1}-b x_n x_{n-1}=(-1)^n P_{n+1}\). O resumo SHA-256 da lista ordenada com a contagem de convergentes por razão permite comparar as duas execuções. [Auditoria](audit_reduced_classes.py) · [Certificado](reduced_classes_97_100.json)

```text
node check_reduced_classes.js 100 97
python -B audit_reduced_classes.py reduced_classes_97_100.json
```

## Primos que podem aparecer nas duas massas

Em um encontro triplo com primo terminal \(p\), temos ainda a massa genuína do intervalo \(V=P(p)-P(B)=Y-U\). Para \(B\) acima da fronteira, \(Y>U\) pelas cotas anteriores. Temos \(V/G=2b-a\) e \(\gcd(V,Y)=G\).

- Para todo primo ímpar \(q\mid U/G\), vale \(\left(\frac Dq\right)=1\). Com efeito, \(a\equiv b\not\equiv0\pmod q\), e a classe de \(ab\) é \(D\).
- Para todo primo ímpar \(q\mid V/G\), vale \(\left(\frac{2D}q\right)=1\), pois \(a\equiv2b\not\equiv0\pmod q\).
- Se \(2\mid U/G\), então \(a,b,u,v\) são ímpares e \(m\equiv(D-1)b\pmod8\). Isso dá \(v_2(m)=1\) para \(D\equiv3,7\pmod8\), \(v_2(m)=2\) para \(D\equiv5\pmod8\) e \(v_2(m)\ge3\) para \(D\equiv1\pmod8\).

Assim, quando \((D/q)\ne1\), toda a potência \(q^{v_q(U)}\) divide \(G\), e para \((2D/q)\ne1\) vale o mesmo para \(q^{v_q(V)}\). Aqui \(q\) é ímpar e o símbolo zero também está incluído. Cada potência correspondente é no máximo \(h+1\), onde \(h=B-t\). De fato, \(2G\) é o produto dos quatro máximos divisores comuns entre um membro de \(\{t,t+1\}\) e um de \(\{B,B+1\}\). Os quatro fatores são coprimos dois a dois e dividem, cada um, algum dos inteiros \(h,h-1,h+1\). Também se \(q>\max(h+1,\sqrt{B+1})\) divide \(B(B+1)t(t+1)\), deve dividir \(D\). Nessa faixa ele não é comum aos dois produtos de consecutivos, e aparece somente com expoente um. [Estrutura do divisor comum das somas](../../excesso-zero-nov29/divisores-entre-somas/SharedPrimeFactors.md)

Por exemplo, em qualquer encontro com \(D=35\), um fator primo \(3\) de \(P(B)\) tem toda a sua potência em \(Y\), e uma potência de \(5\) ou \(7\) em qualquer uma das massas \(U,V\) também está em \(Y\). Em 28, as massas \(U=17\) e \(V=11\) verificam respectivamente \(35\equiv1\pmod{17}\) e \(70\equiv4\pmod{11}\). A restrição usa a classe do produto e as somas reais. Um encontro em classe arbitrária, ou na classe limitada com raízes reduzidas maiores que 100, continua em aberto.
