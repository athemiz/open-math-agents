# Teto para dois primos ímpares com base menor até $2^{23}$

Considere os fatores primitivos $(h,J,D,E)$ de [Três primos no produto](../TresPrimosNoProduto.md), com $Q=hJDE/4$ ímpar, $h\in\{1,2\}$ e exatamente dois primos ímpares $a<b$ em $Q$. Escreva $R=J/h$, $M=\log_2 J$, $V=E/D$ e $F=16hDE/J^3$. Este certificado cobre $a\le2^{23}$. O regime $R<2^{16}$ já tem $M<17$.

## Eliminação da base maior

Para $R\ge2^{16}$, as cotas no texto anterior dão $D/J>\sqrt R/5$, $E/J<\sqrt R/4+1$ e $|F-1|\le3\ln R/R$. Como $E-D=J-h$, segue

$$
\frac3{\sqrt R}<\frac{J-h}{E}\le\ln V\le\frac{J-h}{D}<\frac5{\sqrt R},
\qquad |\ln F|\le\frac{6\ln R}{R}.
$$

Os dois fatores pares de $hJDE$ têm valuação 2-ádica 1. Assim $\sigma=\nu_2(V)\in\{-1,1\}$ e $f_0=\nu_2(F)$ vale $2$ ou $6$, conforme $h=1$ ou $h=2$. Escreva $e=\nu_b(E)$, $f=\nu_b(D)$, $j=\nu_b(J)$, $v_b=e-f$ e $f_b=e+f-3j$. Então

$$Z=V^{f_b}F^{-v_b}=a^d2^n,\qquad n=\sigma f_b-f_0v_b.$$

Se $v_b=f_b=0$, então $e=f$ e $2e=3j$. A presença de $b$ em $Q$ obrigaria $b$ a dividir simultaneamente $E,D,J$, logo também $h$. Se $Z=1$ com $(v_b,f_b)\ne(0,0)$, a valuação em 2 implica $f_b=(f_0/\sigma)v_b$, com $v_b\ne0$, donde $F=V^{f_0/\sigma}$. Isso é incompatível com $|\ln F|\le6\ln R/R<6/\sqrt R<f_0\ln V$. Portanto $Z\ne1$.

Ponha $\lambda_z=\log_2 z$. Como $E,D<J^{3/2}$, temos $e,f\le3M/(2\lambda_b)$ e $j\le M/\lambda_b$. Isso dá $|v_b|\le1.5M/\lambda_b$, $|f_b|\le3M/\lambda_b$. A expressão de $n$ é $(\sigma-f_0)e+(\sigma+f_0)f-3\sigma j$. A soma das contribuições de cada sinal, separadamente, é limitada por $10.5M/\lambda_b$ nas quatro combinações de $(\sigma,f_0)$. Por exemplo, com $(1,6)$ obtemos $7f-5e-3j$. Logo $|n|\le10.5M/\lambda_b<7M$.

As estimativas para $F,V$ dão

$$
|\log_2 Z|\le\frac{M}{\lambda_b\ln2\sqrt R}\left(15+\frac{9\ln R}{\sqrt R}\right).
$$

A função $\ln R/\sqrt R$ é decrescente em $R\ge2^{16}$ e nela é menor que $7/160$. Usando $2/3<\ln2<7/10$, $\sqrt h<3/2$, $\lambda_b>3/2$ e $\lambda_a\le\lambda_b$, segue

$$|\log_2 Z|<24M2^{-M/2},\qquad \lambda_a|\log_2 Z|\le\lambda_b|\log_2 Z|<35M2^{-M/2}.$$

Como $d\lambda_a+n=\log_2 Z$, obtemos $|d|<5M$ e $|d|<11M/(\lambda_a\lambda_b)\le11M/\lambda_a^2$. Para a segunda cota, multiplique por $\lambda_b$ e use $\lambda_b|n|\le10.5M$ e $35\,2^{-M/2}\le35/256<1/2$. Para $M\ge18$, a cota $24M2^{-M/2}<1$ implica $d\ne0$. Nesse regime segue também $\log_2 b<11M/\lambda_a$.

## Redução do teto inicial

Na forma multiplicativa do teorema de Matveev, use corpo $\mathbb Q$, bases $2,a$, alturas $\ln2,\ln a$ e $B=7M$. Para $M\ge18$, a cota $|\log_2Z|<1$ também implica $n\ne0$. O coeficiente da cota inferior para $\ln|Z-1|$ é no máximo $1.4\cdot30^5\cdot2^{4.5}\cdot23(\ln2)^2<10^{10}$. A cota superior anterior implica $|Z-1|<48M2^{-M/2}$. As duas cotas contradizem $M\ge10^{12}$, pois

$$
\ln(48M)+10^{10}(1+\ln(7M))-\frac{\ln2}{2}M<0.
$$

A expressão é negativa em $10^{12}$, usando $\ln(48\cdot10^{12})<32$, $\ln(7\cdot10^{12})<30$ e $\ln2>2/3$, e é decrescente daí em diante. O certificado usa o teto anterior mais folgado $M<10^{16}$, com $1\le|d|\le7\cdot10^{16}$. [Matveev, 2000](https://www.mathnet.ru/links/11696330cc866d273c92c771a63da235/im314_eng.pdf) · [Forma multiplicativa, Ddamulira–Luca, Teorema 2](https://pure.mpg.de/rest/items/item_3181483_1/component/file_3181485/content)

## Certificado inteiro

O crivo enumera as 564.162 bases primas ímpares até $2^{23}$. Para cada uma, calcula $A$ com $A/S\le\lambda_a<(A+2)/S$ e $S=10^{60}$. Os logaritmos naturais são calculados com precisão 80 pelo `Decimal.ln`, corretamente arredondado, alargados para os dois decimais vizinhos, e divididos com arredondamento dirigido. O programa confere a inclusão no intervalo da grade. [Documentação de `Decimal.ln`](https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln)

Dado um limite inteiro $T$ para $|d|$, tome as frações contínuas de $A/S$ e dois convergentes consecutivos $p/q,p'/q'$ com $1\le q\le T<q'$. Os vetores $(p,q),(p',q')$ têm determinante $\pm1$. Para $1\le d\le T$, os coeficientes inteiros de $(n,d)$ nessa base têm sinais contrários quando o segundo coeficiente for diferente de zero. Os erros dos dois convergentes têm sinais contrários ou o segundo é zero. Assim $|dA-nS|\ge|qA-pS|$. Simetria dá a mesma cota para $d<0$, e o erro na inclusão decimal fornece

$$|d\lambda_a+n|\ge (|qA-pS|-2T)/S.$$

O menor numerador certificado para $T=7\cdot10^{16}$ é `9327194640048472607746296152590057715`, em $a=1095979$. A comparação inteira $(24mS)^2<N^2 2^m$ em $m=178$ implica $M<178$. Agora $|d|<5\cdot178<900$ e o mesmo cálculo com $T=900$ dá $M<93$. Usa-se em cada aplicação que $M2^{-M/2}$ é decrescente para $M\ge18$.

Para cada primo, partindo de $M<m_*$, a cota $|d|<11M/\lambda_a^2$ permite $T=\lfloor(11m_*S^2-1)/A^2\rfloor$. Se $T=0$, fica $M<18$. Para $T>0$, multiplique a margem anterior por $A/S$ para obter um numerador $W$ sobre $S^2$ que limita inferiormente $\lambda_a|\log_2 Z|$. Quando $(35mS^2)^2<W^2 2^m$ para um inteiro $m\ge18$, fica $M<m$. A função `height_upper_for_prime(a)` itera essa redução até estabilizar. Ela se aplica a entradas primas já conferidas entre $3$ e $2^{23}$.

Aplicando o mínimo de $W$ entre as bases, o teto $M<93$ implica $M<57$, e o mínimo calculado para $M<58$ implica $M<53$. As bases que determinam essas duas reduções são $5931641$ e $4194301$, respectivamente. Assim $J<2^{53}$ e $R<2^{53}/h$. Com a redução independente por base, 562.990 bases têm teto $M<18$, apenas 539 têm teto superior a 24, 210 têm teto superior a 30 e 40 têm teto superior a 40. A [lista de tetos superiores a 24](heights-above-24.json) segue a ordem crescente das bases e contém um par $[a,m]$ para cada uma, com $M<m$.

```powershell
python -B check_small_base.py
```

O comando refaz as cotas e exige igualdade com os dois certificados JSON, incluindo [os mínimos e o histograma](small_base.json). Para regenerar os certificados, use `--write`.
