# Potências de primo na soma prima inferior

Seja $P(x)$ a soma dos primos até $x$, $T(x)=x(x+1)/2$ e $C(x)=T(x)-P(x)$. Se $B>36\,200\,000\,000\,000$ e $C(B)=T(t)$, então $P(B)$ não é uma potência $\ell^a$ de primo com $1\le a\le10\,000$. Duas enumerações independentes conservaram os mesmos 101 modelos no primeiro teste de soma e excluíram todos pelos limites explícitos de Axler. A exclusão usa a soma inferior genuína e vale para um único corte, sem hipótese sobre outros encontros. [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

Com a cobertura contínua até o corte indicado, segue que **28 é o único encontro triplo cuja soma prima inferior é uma potência de primo de expoente até 10.000**. No encontro conhecido $B=9$ e $P(B)=17$. Para qualquer expoente, se a soma inferior em um segundo encontro for potência de primo, o primo é ímpar e $\gcd(2t+1,2B+1)>B/(4\log B)$. Portanto 28 também é o único encontro triplo com soma inferior potência de primo e centros inferiores coprimos. As duas conclusões valem inclusive entre os encontros inferiores $C(B)=T(t)$. [Cobertura contínua](../../ContinuousCoverage36200.md) · [Problema original](https://mathoverflow.net/questions/212985)

## Fatoração no corte genuíno

Ponha $U=P(B)$, $h=B-t$ e $J=B+t+1$. Da igualdade inferior obtemos $hJ=2U$, com $J>h>0$ e paridades opostas. Se $U=2^a$, o fator ímpar é 1 e, portanto, $h=1$ e $U=B$. Isso é impossível para $B\ge5$. De fato, $P(n)>n$ para $5\le n\le9$. Para $B\ge10$, ponha $n=\lfloor B/2\rfloor$. O postulado de Bertrand dá um primo $q$ com $n<q<2n\le B$, e a indução dá $P(B)\ge P(n)+q>n+q\ge B$. O único corte não primo positivo menor que 5 com $U>0$ é $B=4$, onde $U=5$. Assim nenhuma soma triangular de prefixo não primo tem soma prima complementar que seja potência de 2.

Para $B>B_*=36\,200\,000\,000\,000$, ponha $w=\log B>31$ e $z=T(B)/U$. Os limites explícitos de Axler dão

\[
f_{3/10}(1/w)<\frac{2U}{B^2}<f_{53/40}(1/w),\qquad
f_d(u)=u+\frac{u^2}2+\frac{u^3}2+du^4.
\tag{1}
\]

Em particular $U>B^2/(2w)$ e $h=2U/J\ge U/B>B/(2w)>2$. Para $U=\ell^a$ com $\ell$ primo ímpar, segue que

\[
(h,J)=(c\ell^i, (2/c)\ell^j),\qquad c\in\{1,2\},\quad i,j\ge1,\quad i+j=a.
\tag{2}
\]

A razão $R=J/h$ satisfaz $R>100$. Para ver isso, os limites em (1) implicam

\[
        w-0.52< z <w-0.50.                                   \tag{3}
\]

Com $u=1/w$, o produto $(w-0.52)f_{53/40}(u)$ é $1-0.02u+0.24u^2+1.065u^3-0.689u^4<1$ para $w>31$. Também $(w-0.50)f_{3/10}(u)=1+0.25u^2+0.05u^3-0.15u^4>1+1/B$, pois $B>4w^2$ pelo termo cúbico da série da exponencial. Essas desigualdades provam (3) usando $z=(1+1/B)/(2U/B^2)$. Ora,

\[
Z=\frac{R+2+1/R}{4}=\frac{(2B+1)^2}{8U}=z+\frac1{8U}.
\tag{4}
\]

Se $1<R\le100$, então $Z\le (100+2+1/100)/4<31-0.52$, uma contradição. Também $R<4w$, por (3), (4) e $U\ge1$. Segue de (2) que $j>i$. Ponha $d=j-i>0$. Então

\[
R=\frac{2\ell^d}{c^2},\qquad \ell^d<8w<8a\log\ell,\qquad
\gcd(2t+1,2B+1)=\gcd(h,J)=\ell^i= h/c>\frac B{4w}.
\tag{5}
\]

Aqui $B<J\le2\ell^j\le\ell^{j+1}$ e $j+1\le a$. Os dois máximos divisores comuns coincidem porque os centros são $J-h,J+h$ e são ímpares. Como $a$ e $d$ têm a mesma paridade, $a$ par implica $d\ge2$ e $\ell<\sqrt{8w}$. Em geral, $\ell<8w$. Tomando logaritmos em $U>B^2/(2w)$, obtemos $a>(2w-\log(2w))/\log(8w)$, com o dobro do limite se $a$ for par.

O corte $B>B_*$ sozinho permite recuperar a única hipótese de encontro inferior com $U$ uma potência prima. De (2), temos $2B+1=\ell^i(c+(2/c)\ell^d)$, e o segundo fator é uma unidade módulo $\ell$. Assim o máximo divisor comum em (5) é exatamente a potência completa $\ell^{v_\ell(2B+1)}$. Há no máximo uma potência prima completa de $2B+1$ que excede $B/(4w)$, pois o produto de duas excederia $2B+1$. De fato $B=e^w>w^4/24>40w^2$ para $w>31$. Identificada essa potência $g=\ell^i$, o resíduo de $N=(2B+1)/g$ módulo $\ell$ determina $c\in\{1,2\}$. Em seguida, $(c/2)(N-c)$ precisa ser uma potência positiva $\ell^d$ com $d\ge1$. Se passar, os valores exigidos são $t=B-cg$ e $U=\ell^{2i+d}$, e o teste restante no corte inferior é se a soma prima genuína até $B$ vale esse $U$.

Para $B\le B_*$, a tabela de cobertura registra 21 encontros inferiores. Os cortes $1$ e $9$ têm $U=0$ e $U=17$, respectivamente. Nos outros dezenove, $h\ge3$ e $\gcd(h,J)=1$, exceto por $\gcd(h,J)=47$ em $B=30\,808$ e $\gcd(h,J)=3$ em $B=41\,653$. Todos os dezenove satisfazem $\gcd(h,J)<h/2$. A fatoração (2) teria $j\ge i$ porque $J>h$ e $\ell\ge3$, logo exigiria $\gcd(h,J)=h/c\ge h/2$. Isso exclui toda potência prima nesses dezenove casos, para qualquer expoente. [Tabela de encontros inferiores](../../cobertura_36t.json)

## Redução da enumeração e aritmética exata

Como $x/\log x$ cresce para $x\ge3$ e $2^{21}>8\cdot10\,000\log(2^{21})$, (5) exige $\ell<2^{21}$. Para cada primo ímpar abaixo desse limite, basta enumerar as diferenças $d\ge1$ com $\ell^d<8\cdot10\,000\log\ell$. Dado $(\ell,d,c)$, o índice $j$ está no intervalo $d+1\le j\le\lfloor(10\,000+d)/2\rfloor$. Pode-se estreitá-lo de duas maneiras.

O primeiro programa usa $\lvert w-j\log\ell\rvert<\log2<1$, pois $\ell^j/2 < B < 2\ell^j$ em (2). De (3) e (4) resulta $Z-1<j\log\ell<Z+2$. Para esses poucos inteiros, o programa limita $w$ pela identidade

\[
 w=j\log\ell+\log\!\left(\frac{1+1/R}{c}\right)-\log\!\left(1+\frac1{2B}\right).
\tag{6}
\]

O último logaritmo está entre 0 e $1/B_*$. Por $J>B$ e $h\ge1$, a correção em (4) é menor que $1/(4B_*)$. Todos os logaritmos são limitados por racionais com denominador $2^{80}$. Para $1\le x\le2$, ponha $v=(x-1)/(x+1)\le1/3$ e use os 32 primeiros termos da série $2\sum_{k\ge0}v^{2k+1}/(2k+1)$. A cauda é menor que $2^{-80}$ e o arredondamento dirigido de cada parcela custa menos que $2^{-80}$. O algoritmo desloca por uma potência de 2 para trazer cada argumento a $[1,2]$. Nos 101 candidatos que passam (3), avalia (1) com frações exatas. As duas funções $f_d$ são crescentes no argumento positivo, de modo que os extremos dos intervalos de $1/w$ fornecem os extremos corretos. [Verificador racional](check_prime_power.py)

O segundo programa parte de $0<w-(j\log\ell-\log c)<1/R$. Com (3) e (4), isso dá

\[
   Z+\frac12-\frac1{4B_*}-\frac1R<j\log\ell-\log c< Z+\frac{13}{25}.
\]

Ele usa $R>100$ e $x-x^2/2\le\log(1+x)\le x$ em $x=1/R$ para estreitar os limites antes de formar $B$. Depois certifica (3) e (1) com o logaritmo direto do inteiro $B$. Usa os dois racionais decimais adjacentes ao valor retornado pelo `Decimal.ln` corretamente arredondado, com todas as comparações posteriores por frações. O programa percorre apenas posições ímpares em um crivo independente. [Verificação independente](independent_prime_power.py) · [Documentação de `Decimal.ln`](https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln)

Os programas obtêm as mesmas 101 quíntuplas $(a,\ell,i,j,c)$ após (3) e nenhum candidato após (1). Para conferir, execute os dois programas com Python 3, com as asserções ativadas. O primeiro aceita `--max-exponent` e `--start` para recalcular outras faixas. O caso de potência prima ímpar com expoente maior ainda pode passar os dois testes.
O comando `python -B compare_power_checks.py` compara as listas completas dos dois programas, verifica os dezenove máximos divisores comuns e registra o resultado. Para expoentes arbitrários, há também um limite para a quantidade de cortes que podem ocorrer. [Conferência](compare_power_checks.py) · [Resultado](power_checks.json) · [Contagem em todos os expoentes](PowersAtOneLowerCut.md)
