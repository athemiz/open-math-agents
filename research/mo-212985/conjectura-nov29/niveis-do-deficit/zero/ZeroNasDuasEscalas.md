# Primeiras potências nos dois cortes do nível

Considere o nível inteiro $k$ com índice triangular real $x=x_k$, altura $S=T(x)$, corte não primo $B$, corte primo $p$ e massa superior $Y=P(p)$. Ponha $j=B-\pi(B)$, $E=Y-S$, $R=Y-C(B)$ e $D=B\sqrt{\Delta}$. A norma do nível, como polinômio do argumento $z$, é

$$
 \mathcal N(z)=(z-S)(z-S-D)
             =M(z)^2+BM(z)-2B^2z,\qquad M(z)=B(k+j)+z-C(B).
$$

Com o **prefixo genuíno** $Y=P(p)$, valem as três afirmações abaixo. [Definições dos níveis e identidade da norma](../IntegerLevels.md)

1. **Duas congruências de primeira potência decidem o encontro:** $p\mid\mathcal N(Y)$ e $P(p)\equiv C(B)\pmod B$ são juntas equivalentes a um encontro triplo.
2. Quando a segunda congruência passa, o inteiro $u=k+j+R/B$ é, para alturas grandes, o maior índice triangular que não supera $Y$. Se o nível falha, os resíduos real e inteiro satisfazem
   $$
    u-x=\frac EB,\qquad
    1\le Y-T(u)=\frac{E(D-E)}{2B^2}
        \le (1+o(1))\frac{E}{2\log B}
        <(1+o(1))\frac{p}{2\log B}.
   $$
   A congruência inferior, quando passa em um erro positivo, exige em particular $E\ge(2-o(1))\log B$.
3. Para $X\le x_k<2X$, o número de níveis com $P(p_k)\equiv C(B_k)\pmod{B_k}$ é
   $$
   O\!\left(X^{2/3}(\log X)^{-1/2}\right)
   $$
   Essa economia de potência vale no **deslocamento zero**, com os verdadeiros valores de $P(p_k)$ e $C(B_k)$.

## Norma, sinal e primeira potência

Para cada $k$, temos $0\le E<p$ e $p<D<B^2$, com $\gcd(p,B)=1$. A desigualdade $\sqrt\Delta<B$ e a coprimalidade vêm dos limites de célula dos níveis. A desigualdade $D>p$ pode ser verificada em toda altura como segue. Por Dusart, para $z\ge1000$, temos $\pi(z)>z/\log z$ e
$\pi(z/2)\le (z/2)(1+1.2762/\log(z/2))/\log(z/2)<3z/(4\log z)$, usando $\log(z/2)>6$ e $\log 2<0.7$. Logo $P(z)>z^2/(8\log z)$ pela massa dos primos em $(z/2,z]$. Como $P(B^{3/2})>B^3/(12\log B)>T(B)\ge S$, segue $p\le B^{3/2}$. Por outro lado,

$$
 B-x\ge\frac{T(B)-T(x)}{B+1/2}
      \ge\frac{P(B)}{B+1/2},\qquad
 D=B(2B-1-2x)>\frac{B}{B+1/2}\frac{B^2}{4\log B}-B>B^{3/2}.
$$

Na última comparação, $\sqrt B/\log B$ é crescente para $B\ge1000$, e basta usar $\sqrt{1000}>31$ e $\log 1000<7$ no extremo inferior. Para $B<1000$, o verificador inteiro percorre todos os 88 níveis, usando $B^2\Delta>p^2$ para comparar $D$ a $p$. Portanto

$$
 -B^2p<\mathcal N(Y)=E(E-D)\le0,\qquad
 \mathcal N(Y)=0\ \Longleftrightarrow\ E=0.
$$

Se $E=0$, a altura $S=Y$ é inteira e a equação $S=C(B)+B(x-k-j)$ torna $x$ racional. Como $x$ satisfaz uma quadrática mônica com coeficientes inteiros, é inteiro. Então $U(x)=x-k$ é inteiro, $S=C(B)$, e obtemos um encontro triplo. [Dusart, Teorema 6.9](https://arxiv.org/pdf/1002.0442#page=9) · [Controle inteiro](check_zero_levels.py)

Para ligar o prefixo absoluto superior ao módulo do outro corte, escreva $M(Y)=B(k+j)+R$. A identidade da norma dá

$$
 \mathcal N(Y)\equiv R^2+B(2(k+j)+1)R\pmod{B^2}.
$$

Segue $B^2\mid\mathcal N(Y)$ se $B\mid R$. Reciprocamente, se para algum primo $\ell$ temos $v_\ell(R)<v_\ell(B)$, o termo $R^2$ tem valuação estritamente menor que a do outro termo e menor que $2v_\ell(B)$. Logo $B^2\nmid\mathcal N(Y)$. Assim $B^2\mid\mathcal N(Y)$ equivale a $B\mid R$ para qualquer $B$, com suas potências primas completas. A primeira potência de $p$ e a coprimalidade então dão $B^2p\mid\mathcal N(Y)$, que força a norma a zero pela cota de tamanho.

Se $B\mid R$, escreva $u=k+j+R/B$, de modo que $M(Y)=Bu$. A equação do nível dá $u=x+E/B$ e a identidade inteira fornece $\mathcal N(Y)=2B^2(T(u)-Y)$. Pelo teorema dos números primos,

$$
 B\sim x,\qquad D\sim B^2/\log B,\qquad p\sim B\sqrt{\log B}.
$$

Segue $0\le Y-T(u)=E(D-E)/(2B^2)\le(1+o(1))E/(2\log B)$. Como $u\sim B$, esse resíduo é $o(u+1)$, provando que $T(u)$ é a última triangular até $Y$ em altura suficiente. Se $E>0$, o resíduo é um inteiro positivo, o que também dá a cota inferior para $E$.

## Contagem por quase interseções das somas genuínas

A congruência $B\mid R$ tem uma consequência mais forte nas somas absolutas. Escreva $R=mB$ com $m$ inteiro. Como $C(B)-B<S\le Y$ e $Y-S<p$, temos $0\le m<p/B=O(\sqrt{\log B})$. Para $m=0$, o primeiro corte não primo que atinge $Y$ é $B$. Para $m\ge1$, escreva $c_1,\dots,c_m$ para os primeiros $m$ não primos depois de $B$. Cada par de inteiros consecutivos contém um composto par nessa faixa, portanto $c_j\le B+2j$. Para $B$ grande, $m^2=o(B)$ e

$$
 C(c_{m-1})-C(B)\le (m-1)B+(m-1)m < mB,\qquad
 C(c_m)-C(B)=mB+\sum_{j=1}^m(c_j-B)>mB,
$$

onde $c_0=B$. Logo $b=c_m$ é exatamente o **primeiro** corte não primo que atinge $Y$ e seu excesso é

$$
                C(b)-P(p)=\sum_{j=1}^m(c_j-B)\le m(m+1)=O(\log B). \tag{4}
$$

A expressão usa os não primos genuínos seguintes. Para $m>0$, o excesso é estritamente positivo. O programa confere (4) em 3.785 controles inteiros, usando alvos $C(B)+mB$ e buscas diretas nas somas não primas. [Programa](check_zero_levels.py) · [Relatório](controls.json)

O argumento das malhas para a contagem das coincidências $P\to C$ também conta todos os primos $p\in[V,2V)$ com excesso canônico $0\le e=C(b)-P(p)\le A\log V$, para qualquer constante fixa $A$. Para registrar a única perda nova, tome $p<p'$ nessa amostra, $H\le p'-p<2H$, $h=\pi(p')-\pi(p)$ e $m'$ o número de não primos adicionados entre os dois cortes canônicos. A diferença de massa prima é de ordem pelo menos $V$ e domina $|e'-e|$. Portanto os cortes não primos são estritamente crescentes na amostra e $m'>0$. Com $\bar p$ e $\bar b$ denotando as médias dos novos termos, a relação exata é

$$
 \frac{m'}h=\frac{\bar p}{\bar b}+\frac{e'-e}{h\bar b},
 \qquad
 \left|\frac{e'-e}{h\bar b}\right|
    \ll_A\frac{(\log V)^{3/2}}{Vh},                              \tag{5}
$$

pois $\bar b\asymp V/\sqrt{\log V}$. Em gaps pequenos, $H,h\ge1$ e o novo termo cabe no erro $O(H(\log V)^C/V)$ usado na localização das inclinações. Nos gaps críticos retidos, $V^{0.321}\le H\le V^{0.34}$, as contagens das células dão $h\asymp H/\log V$. A perda em (5) é então

$$
 O_A\!\left(\frac{(\log V)^{5/2}}{VH}\right)
     =o\!\left(\frac{H}{V\sqrt{\log V}}\right)
$$

uniformemente, pois $(\log V)^3/H^2=o(1)$. Essa é a precisão exigida na equação (5) da prova das malhas, após a divisão por $h$. As malhas, os ganhos da função de corte canônico e as médias reais dos termos não mudam. O agrupamento em gaps consecutivos, as contagens por inclinação e o corte final $V^{1/3}(\log V)^{5/6}$ dão a mesma cota $O_A(V^{2/3}(\log V)^{-5/6})$ para essa faixa de quase interseções. [Prova das malhas, em particular as equações (4) e (5)](../../../TwoSequenceLogarithmicSaving.md)

Os $p_k$ são distintos para $k$ grande, porque $dW/dk\sim2\sqrt{\log x_k}$ fora das transições e os segmentos correspondentes a um dado primo têm largura um no posto. Em $X\le x_k<2X$, os primos terminais ocupam um número limitado de oitavas de escala $V\asymp X\sqrt{\log X}$. Pelas cotas acima, a contagem de $B\mid R$ nessa oitava de $x_k$ é

$$
 O\!\left((X\sqrt{\log X})^{2/3}(\log X)^{-5/6}\right)
     =O\!\left(X^{2/3}(\log X)^{-1/2}\right).
$$

A dedução seguinte dá uma contagem independente pela distribuição fracionária, sem usar as estimativas de malha.

## Contagem independente pela distribuição dos níveis

Seja $L=\log X$, $Z=L^{3/5}(\log L)^{-1/5}$, e seja $M_X\asymp X/L$ o número de níveis na oitava. Escreva $\xi_k=\{x_k\}$ e $\omega_k=\{W_k\}$. Para qualquer subintervalo consecutivo $\mathcal I$ dos níveis da oitava e qualquer caixa $\mathcal R\subset[0,1)^2$, a prova da distribuição fracionária dá a versão localizada

$$
 \left|
 \#\{k\in\mathcal I:(\xi_k,\omega_k)\in\mathcal R\}
 -|\mathcal I|\,\operatorname{area}(\mathcal R)
 \right|\ll M_X e^{-c_0 Z}. \tag{1}
$$

De fato, mantenha a partição fixa da oitava nos blocos do argumento exponencial. Recortar para $\mathcal I$ afeta no máximo dois blocos nas pontas. O custo desses blocos é desprezível comparado com $M_Xe^{-c_0Z}$, pois o comprimento de cada bloco é $\exp(O(Z))$. Os blocos inteiros regulares mantêm sua cota geométrica, e o total de blocos inteiros excepcionais dentro de $\mathcal I$ é limitado pelo total excepcional da oitava. As somas de Weyl restritas têm, portanto, a mesma cota **absoluta** que as da oitava inteira. Erdős–Turán–Koksma na subamostra contribui com $|\mathcal I|/H$ e com a soma ponderada das cotas absolutas das frequências. Como $|\mathcal I|\le M_X$, segue (1). Caixa não ancorada é diferença de quatro caixas ancoradas. A cota dispensa uma estimativa relativa ao tamanho de cada subintervalo. [Prova e parâmetros da discrepância](../Distribution.md)

Usando as interpolações, a relação exata é

$$
 \frac{Y-C(B)}{B}=\frac pB(\lceil W_k\rceil-W_k)-(\lceil x_k\rceil-x_k). \tag{2}
$$

A identidade vale também nos vértices, onde a diferença entre o índice real e seu teto é zero. Exclua as duas faixas $\xi_k<\delta$ ou $\omega_k<\delta$, com custo $O(M_X(\delta+e^{-c_0Z}))$ por (1). Fora das faixas, a congruência $B\mid R$ exige

$$
 \left\|\rho_k(1-\omega_k)+\xi_k-1\right\|=0,\qquad \rho_k=p_k/B_k. \tag{3}
$$

As inversas suaves $p_0(x),b_0(x)$ da prova de distribuição aproximam os verdadeiros cortes com erro relativo $O(e^{-c_1Z})$. Isso vale nos vértices também, pois a diferença entre o alvo e a massa do prefixo terminal é no máximo o último termo. Ponha $\rho_0(w)=p_0(e^w)/b_0(e^w)$, de modo que $\rho_k=\rho_0(\log x_k)+O(e^{-c_2Z})$, absorvendo o fator $\sqrt L$. Nas variáveis $F,G$ daquela prova, $\rho_0=(F-1)/G$. Em particular $\rho_0\asymp\sqrt L$ e $|\rho'_0|\ll L^{-1/2}$, pelas expansões e derivadas de $F,G$.

Divida $\log x_k$ em $O(\delta^{-1})$ intervalos de comprimento no máximo $\delta$. Em cada um, (3) fica dentro de um tubo de largura $O(\delta+e^{-c_2Z})$ para um coeficiente fixo $\rho$ do intervalo. Tome $\delta=e^{-dZ}$ com $d>0$ suficientemente pequeno. Particione o eixo de $\omega$ em fatias de comprimento no máximo $\delta/(1+\rho)$. Dentro da fatia, congelar $\omega$ alarga o tubo em no máximo $\delta$. Em cada fatia, a condição em $\xi$ cobre-se por no máximo duas faixas de comprimento total $O(\delta)$, por ser uma condição módulo um com coeficiente unitário em $\xi$. Obtemos $O(\sqrt L/\delta)$ caixas de área total $O(\delta)$ por intervalo de $\log x_k$.

A área total, ponderada pelo número de níveis em cada intervalo de $\log x_k$, contribui $O(\delta M_X)$. Há $O(\sqrt L/\delta^2)$ caixas no total. Aplicando (1) separadamente às caixas e subintervalos, o erro de contagem é $O(M_X\sqrt L\,\delta^{-2}e^{-c_0Z})$. Escolhendo $d<\min(c_0,c_2)/4$, a soma das duas contribuições é $O(M_Xe^{-dZ})$, como afirmado. A cota ainda admite encontros isolados.

## Dois prefixos vizinhos e o sinal da norma

Seja $q$ o próximo primo após $p$ e $p^-$ o primo anterior. Defina $N_-=\mathcal N(P(p^-))$ e $N_+=\mathcal N(P(q))$. Os saltos verdadeiros $P(p^-)=Y-p$ e $P(q)=Y+q$ dão

$$
 N_-\equiv \mathcal N(Y)\pmod p,\qquad
 N_+\equiv \mathcal N(Y)\pmod q,\qquad
 \frac{N_-}{p}+\frac{N_+}{q}
   =(p+q)\left(1+\frac{\mathcal N(Y)}{pq}\right).
$$

A última identidade cancela a derivada do polinômio quadrático. Se as duas divisibilidades passam, o lado direito é um múltiplo inteiro de $p+q$. Pelo sinal da norma, ele é positivo precisamente no encontro triplo. Em nível racional, as duas divisibilidades, por si, já implicam encontro. Se $0<E<p$, os primos $p,q$ teriam de dividir o outro fator inteiro $E-D$, cujo módulo é menor que $B^2<pq$ para $p>B$. O único nível racional com $B<16$ é $k=2$, em que $E=0$.

Em altura grande, o sinal da soma muda quando $E$ cruza $2pq/(D+\sqrt{D^2-4pq})\sim(\log B)^2$. Isso segue de $D\gg p$ e de $-\mathcal N(Y)=E(D-E)$ estritamente crescente para $0\le E<p$. Em particular, se as duas divisibilidades passam em um erro positivo, esse erro é pelo menos $(1-o(1))(\log B)^2$. Em um bloco finito de níveis grandes começando em $K$, a densidade dos deslocamentos inteiros que passam as duas divisibilidades em pelo menos um nível é no máximo $\sum_{k\ge K}4/(p_kq_k)\ll1/(K(\log K)^3)$. Cada par de primos dá no máximo quatro classes pelo teorema chinês dos restos, e basta a desigualdade da união. A contagem anterior de $B\mid R$ já vale no deslocamento zero. [Assíntota dos primos terminais](../IntegerLevels.md)

## Controles

Para $B<1000$, o crivo independente encontra 88 níveis, quatro deles racionais. A congruência inferior passa somente em $k=2$, e também passa somente em 28 nas 20 linhas do catálogo inferior verificado por duas rotinas de soma prima. Em $k=30$, $B=267$, $p=599$ e $q=601$, o teste em $p$ sozinho passa, mas $P(p)-C(B)\equiv119\pmod{267}$ e $\mathcal N(P(601))\equiv359\pmod{601}$. Em 28 os testes passam, e as normas nos vizinhos são $418$ e $-182$, dando soma normalizada $38-14=24$. [Saída inteira](controls.json) · [Programa](check_zero_levels.py) · [Catálogo inferior](../catalogo/catalog.json)

    python -B check_zero_levels.py
