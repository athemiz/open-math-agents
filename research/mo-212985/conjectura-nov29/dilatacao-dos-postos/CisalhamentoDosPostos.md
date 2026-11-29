# Dilatação do valor e cisalhamento dos postos genuínos

Escreva $i(y)$ e $j(y)$ para os postos reais nos quais as somas primas e não primas, interpoladas linearmente, atingem a massa $y>0$. Tome $A=\sqrt{8y+1}$. Uma tripla tem $A$ inteiro ímpar e ambos os postos inteiros. Entre dois alvos, a dilatação natural é a do centro $A$. Os dois postos genuínos exigem correções de sinais opostos, e a razão entre elas fornece um critério aritmético para qualquer possível segundo encontro depois de 28.

## Dilatação por qualquer fator real

Seja $s=\log A$ e tome $m>1$, sem limite superior. No alvo de centro $mA$ os postos são $i',j'$. Escreva $u=mi-i'$ e $v=j'-mj$, onde $i=i(y)$ e $j=j(y)$. Uniformemente em $m>1$, quando $s\to\infty$,

$$
\begin{aligned}
 \frac{u}{mi}
 &=\left(1-\sqrt{\frac{s}{s+\log m}}\right)
                 \bigl(1+O(\log s/s)\bigr),\\
 \frac{v}{mj}
 &=\frac12\left(\frac1s-\frac1{s+\log m}\right)
                 \bigl(1+O(s^{-1})\bigr),\\
 \frac{u}{v}
 &=\frac{2\sqrt s}{1+\sqrt{s/(s+\log m)}}
                 \bigl(1+O(\log s/s)\bigr).                   \tag{1}
\end{aligned}
$$

As três estimativas são relativas aos termos exibidos. Valem também quando $m$ tende a 1 arbitrariamente rápido. Em particular, qualquer dilatação de um encontro grande que volte a produzir um encontro precisa corrigir o posto primo para baixo por uma quantidade muito maior que a correção para cima no posto não primo. Um ajuste simétrico $i'=mi-h,\ j'=mj+h$ com o mesmo $h$ fica excluído. Para $m>1$ fixo, os erros de posto têm ordens $mi\log m/(2s)$ e $mj\log m/(2s^2)$, respectivamente. [Monotonicidade anterior para direções exatamente proporcionais](../ranks/RankMonotonicity.md)

### Derivadas dos próprios postos entre transições

Dentro de uma célula, sejam $p$ e $B$ o primo e o não primo ativos. Escreva $y=P(p)-\alpha p=C(B)-\beta B$, $i=\pi(p)-\alpha$, $j=B-\pi(B)-\beta$. Com $0\le\alpha,\beta\le1$, a diferenciação em $s$ fornece

$$
 \frac{d}{ds}\log(i/A)=\frac{2y+1/4}{p\,i}-1,\qquad
 \frac{d}{ds}\log(j/A)=\frac{2y+1/4}{B\,j}-1.                  \tag{2}
$$

De fato $dy/ds=A^2/4=2y+1/4$, e as derivadas dos postos em $y$ são $1/p$ e $1/B$. Os postos são contínuos e localmente absolutamente contínuos, inclusive nas transições entre células.

Ponha $L=\log p$ e $\ell=\log B$. O teorema dos números primos e a soma parcial dão, nas escalas dos cortes,

$$
 \frac{\pi(x)}x=\frac1{\log x}+\frac1{\log^2x}+O(\log^{-3}x),
 \qquad
 \frac{2P(x)}{x^2}=\frac1{\log x}+\frac1{2\log^2x}+O(\log^{-3}x).
$$

O primeiro lado direito de (2) é $-1/(2L)+O(L^{-2})$. O segundo é $1/(2\ell^2)+O(\ell^{-3})$, pois seu numerador depois de subtrair $Bj$ é $B\pi(B)-2P(B)+(1-\beta)B+1/4$. Os termos devidos a $\alpha,\beta$ são menores, uniformemente. As massas dão $L=s+\tfrac12\log s-\log2+O(\log s/s)$ e $\ell=s-\log2+O(1/s)$. Assim os integrandos passam, respectivamente, a $-1/(2s)+O(\log s/s^2)$ e $1/(2s^2)+O(s^{-3})$. As derivadas vêm das inclinações locais exatas das interpolações. [Axler, expansões (1.2)–(1.4)](https://numdam.org/item/10.5802/jtnb.1081.pdf)

Integre de $s$ a $s+\log m$. Os erros relativos dos integrandos são limitados em todo o intervalo pelos valores da ordem declarada no limite inferior. A primeira integral principal é $-\frac12\log(1+\log m/s)$, e a segunda é $\frac12(1/s-1/(s+\log m))$. Para obter os erros relativos dos postos, note que $x\mapsto1-e^{-x}$ é crescente e côncava para $x\ge0$, e vale zero na origem. Logo multiplicar $x>0$ por $1+O(\varepsilon)$ muda $1-e^{-x}$ por um fator $1+O(\varepsilon)$ uniformemente em $x$. A segunda integral tem módulo $O(1/s)$, então exponenciar e subtrair um preserva o erro relativo. Dividir as duas fórmulas e usar $i/j=s^{-1/2}(1+O(\log s/s))$ prova (1).

## Um rótulo inteiro ancorado unicamente em 28

Em 28, os dois postos são 5 e o centro é 15. Para uma massa posterior, o quociente das correções quando $m=A/15$ é

$$
 \mathcal R(y)=\frac{A-3i(y)}{3j(y)-A}.
$$

Para todo alvo real $y\ge C(B_0)$, com $B_0=45\,500\,250\,000\,000$, $\mathcal R$ é estritamente crescente e

$$
                   \frac32<\mathcal R(y)<2,\qquad
           0<2-\mathcal R(y)<\frac4{\sqrt{\log p}}.              \tag{3}
$$

Logo um rótulo racional fixado admite no máximo um encontro acima desse marco, sem hipótese sobre outras coincidências. Em particular, qualquer segundo encontro cujo determinante de correção prima seja um múltiplo inteiro da correção não prima está excluído. A cobertura finita já inclui os valores até $C(B_0)$. [Cobertura no extremo inferior](../contraexemplo/upper_from_previous_result.json)

Para verificar as constantes, ponha $a_0=i/A$, $b_0=j/A$ e $H_2=(A-2j)/i$. As cotas de célula já estabelecidas dão
$0.9/\sqrt\ell<H_2<1/5$, $a_0\le0.52/\sqrt L$, $b_0>0.48$, $L>\ell>31$ e $L<1.1\ell$. Para $a_0$, use $i/p<1.04/L$ e $(A/(2p))^2>1/L$. Para $b_0$, use $j/B>0.96$ e $A<2B$. Assim $3b_0-1>0.44$. Como

$$
 2-\mathcal R=\frac{3(a_0+2b_0-1)}{3b_0-1}
             =\frac{3(1-H_2)a_0}{3b_0-1},
$$

obtém-se a cota superior de (3) e seu sinal. Para a inferior $\mathcal R>3/2$, basta $6a_0+9b_0<5$. A expressão da esquerda é $4.5+(6-4.5H_2)a_0$, menor que $4.5+3.12/\sqrt\ell-2.106/\ell<5$. A última função decresce para $\ell\ge31$, e a desigualdade em 31 segue de $\sqrt{31}>5.56$.

Finalmente, use as variáveis de célula $z=A/(2B)>0.98$, $u_* = p\,i/(A^2/4)-1>0.48/L$ e $J_*=j/B-z^2$ com $-J_*\in(0.50/\ell^2,0.57/\ell^2)$. Pela versão não logarítmica de (2),

$$
 -a'_0=\frac{A u_*}{4p},\qquad b'_0=-\frac{B J_*}A,\qquad
 \frac{-a'_0}{b'_0}=\frac{B z^2u_*}{p(-J_*)}>\frac35\sqrt\ell>2.
$$

Na última cota, $p/B<\sqrt L$ e $L<1.1\ell$. Logo
$\mathcal R'=\frac{3b'_0}{3b_0-1}(-a'_0/b'_0-\mathcal R)>0$ em cada célula. A continuidade e a absoluta continuidade estendem o sinal estrito a todo o intervalo. [Cotas de célula, fórmulas (3)–(4) e limites de $H_2$](../ranks/ThreeRankDirections.md)

### Denominadores, localização e espaçamento

Num encontro posterior, escreva $\mathcal R=a/d$ em termos mínimos e $c=2d-a$. Então $a,d,c$ são inteiros positivos. Por (3), $\log p<16d^2/c^2$. Se $3\nmid A$, então a soma do numerador bruto $A-3i$ e denominador bruto $3j-A$ é múltipla de 3, ambos não divisíveis por 3. Segue $a+d\equiv0\pmod3$, logo $3\mid c$. Em particular, nenhum rótulo com $3\nmid c$ pode ocorrer nessa família. Se $i$ é ímpar e $j$ par, o numerador bruto é par e o denominador bruto é ímpar, e, junto de $3\nmid A$, isso dá $6\mid c$.

A localização assintótica é mais estreita. Na mesma célula, com os erros dos termos finais uniformemente desprezíveis em ordens logarítmicas,

$$
 a_0=\frac{1}{2\sqrt L}
         \left(1+\frac{3}{4L}+O(L^{-2})\right),\qquad
 b_0=\frac12-\frac{1}{4L}+O(\log L/L^2).
$$

A primeira fórmula divide a contagem pela raiz da soma prima. A segunda divide $B-\pi(B)$ por $2B\sqrt{1-2P(B)/B^2+O(1/B)}$ e usa $\ell=L-\tfrac12\log L+O(1/L)$. Substituindo em $2-\mathcal R$,

$$
 2-\mathcal R=\frac3{\sqrt L}-\frac3L+\frac{27}{4L^{3/2}}
                   +O(\log L/L^2),\qquad
 \log p=(3d/c-1)^2+\frac52+O(\log L/\sqrt L).                \tag{4}
$$

Para a última, $3d/c=\sqrt L+1-5/(4\sqrt L)+O(\log L/L)$. Assim $d\ge(1/3-o(1))\sqrt{\log p}$ sempre, e $d\ge(1-o(1))\sqrt{\log p}$ se $3\nmid A$.

A derivada exata permite também separar dois rótulos sem perder precisão quando os cortes se aproximam. De (2), $a'_0=-1/(4s^{3/2})(1+O(\log s/s))$ e $b'_0=1/(4s^2)(1+O(1/s))$. Logo

$$
 \mathcal R'=\frac{3}{2s^{3/2}}(1+O(s^{-1/2})).
$$

Para dois encontros posteriores com $s_1<s_2$, denominadores reduzidos $d_1,d_2$ e $s_1$ grande, a separação racional e a integração dão

$$
 d_1d_2\left(\frac1{\sqrt{s_1}}-\frac1{\sqrt{s_2}}\right)
 \ge \frac13-O(s_1^{-1/2}).
$$

Se ambos têm $3\nmid A$, o determinante $a_2d_1-a_1d_2$ é múltiplo de 3, e o termo principal da direita se torna 1. Em qualquer oitava dos centros, os denominadores de dois encontros têm produto $\gg s_1^{3/2}$. Assim para uma constante absoluta pequena há no máximo um encontro por oitava com denominador reduzido no máximo essa constante vezes $s^{3/4}$. [Separação anterior pelo quociente dos dois postos](../razao-e-altura/InverseRank.md)

Para testar um rótulo $a/d$ fixo em massa inteira, o sinal de $\mathcal R-a/d$ é o de $(a+d)^2(8y+1)-9(di+aj)^2$, com os postos interpolados calculados racionalmente. A monotonicidade permite bisseção no intervalo finito de alturas de (3). Num zero em massa inteira, $A$ é inteiro ímpar por racionalidade e congruência módulo 8. Verificar que $i$ e $j$ são inteiros termina o teste. A possibilidade de um encontro isolado com rótulo ainda não testado permanece em aberto.

## Controles de aritmética exata

O verificador criva os prefixos pequenos e recalcula os postos para as dilatações do centro de 28 por $3,5,25,101$. Para os dois cortes maiores, usa as somas primas e contagens registradas nos certificados, verifica os intervalos ativos e calcula os postos interpolados por frações. Em $B_0$ e $B_1=46\,000\,250\,000\,000$, as razões nas massas $C(B_0)$ e $C(B_1)$ são, respectivamente, $1.544676782142274127780\ldots$ e $1.544745198127378098065\ldots$. Em torno de $y=C(B_1)$, o verificador isola $\mathcal R(y)-\mathcal R(y-1)$ entre $3054787\cdot10^{-36}$ e $3054788\cdot10^{-36}$ pelo enquadramento inteiro das duas raízes. [Certificado de $B_0$](../contraexemplo/upper_from_previous_result.json) · [Certificado de $B_1$](../novo-fronte/certificate.json) · [Controles](controls.json)

O comando usa a raiz do repositório como diretório de trabalho.

```powershell
python -B work/conjectura-nov29/dilatacao-dos-postos/check_rank_shear.py
```

O argumento opcional `--primecount ./work/primecount-9.1/primecount.exe` recalcula o posto primo ativo do primeiro corte pelos métodos de Gourdon e Deleglise–Rivat. Na execução registrada, ambos devolveram $7\,959\,074\,255\,230$. [Verificador](check_rank_shear.py)

