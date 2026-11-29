# Restrições nos dois cortes de uma coincidência perfeita par

Sejam $T(x)=x(x+1)/2$, $P(x)=\sum_{p\le x}p$ e $C(x)=T(x)-P(x)$. Tome um expoente inteiro $q\ge43$, $N=2^q$, $t=N-1$ primo e $X=T(t)$. Suponha $C(b)=P(p)=X$, com $b$ não primo e $p$ primo. Escreva $\lambda=q\log 2$ e defina

$$G_- = \gcd(X,P(b)),\qquad G_+ = \gcd(X,C(p)).$$

Para o próximo expoente histórico, $q=89$, as restrições abaixo dão $G_-\mid2^{70}$ e $G_+\mid2^{78}$. Para qualquer inteiro $Q\ge43$ e qualquer real $L\ge1$, entre os expoentes inteiros em $[Q,2Q]$ há no máximo $2\lceil L/5\rceil$ que admitem uma coincidência perfeita com $G_-\ge 2^q/(qL)$ e no máximo $\lfloor\sqrt Q\rfloor$ que admitem uma coincidência perfeita com $G_+$ múltiplo de $t$.

A única entrada analítica é a estimativa explícita para a soma de primos de Axler e sua inversão. Para $w=\log x\ge29$ e $z=T(x)/P(x)$, ela implica

$$\frac1w<\frac{2P(x)}{x^2}<\frac{1.02}{w},\qquad 0<w-z-\frac12<\frac1{3w}.$$

Para a segunda desigualdade, a inversão dá a margem mais precisa $1/(4w)-1/w^2$ a $1/(4w)+2/w^2$. A fatoração diádica para $G_-$ é demonstrada abaixo. As novas restrições vêm da localização analítica empregada em conjunto com essa identidade e com a estrutura de $p+1$. [Inversão das estimativas, equação (2)](../centro-comum-nov29/CentroComum.md) · [Axler, Teoremas 1.1 e 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

## Corte inferior

Ponha $h=b-t$ e $w=\log b$. De $2P(b)=h(2b+1-h)>0$ segue $h\ge1$, $b\ge N$ e $w\ge\lambda>29$. Então

$$\frac b{2w}<h<\frac{0.52b}{w},\qquad \frac hN<\frac{0.53}{w}.$$

O primeiro limite vem de $2b+1-h\le2b$. Para o segundo, escreva $\rho=h/b<1$ e use $\rho(2-\rho)<1.02/w$ e $(0.52/w)(2-0.52/w)>1.02/w$. O terceiro usa $N=b-h+1$.

Seja $H$ o inteiro par entre $h-1$ e $h$ e escreva $H=2^r m$ com $m$ ímpar. Aqui $h\ge2$ e $H<N$. O fator par dentre $b,b+1$ é $N+H$, de valoração $r$, e os dois fatores ficam estritamente entre $t$ e $2t$. Portanto $G_-=\gcd(X,T(b))=2^{r-1}$. Para $e=q-r$ vale a condição explícita

$$\left|\lambda-\frac54-\frac{2^{e-1}}m\right|<\frac1\lambda. \tag{1}$$

De fato, com $s=X/P(b)$, tem-se $|w-s-3/2|<1/(3w)$ e

$$\frac N{2h}-s-\frac14=\frac{2N-h^2+h}{4h(2N+h-1)}.$$

O módulo deste último termo é no máximo $1/(4h)+h/(8N)<0.08/w$. Além disso, $0\le w-\lambda=\log(1+(h-1)/N)<0.53/w$ e $0\le N/(2H)-N/(2h)<4w^2/b<0.01/w$. Essas margens usam $b=e^w>400w^3$ para $w\ge29$. Sua soma é menor que $1/w\le1/\lambda$.

Se $G_-\ge N/(qL)$, então $m=H/(2G_-)<0.53L/(2\log 2)<2L/5$. Para cada $m$ desse intervalo, a quantidade $2^{e-1}/m$ fica entre $Q\log 2-5/4-1/(Q\log 2)$ e $2Q\log 2-5/4+1/(Q\log 2)$. A razão entre as pontas é menor que 4, então há no máximo dois valores de $e$. Para cada par $(e,m)$, a margem em (1) é pequena demais para permitir dois inteiros $q\ge43$, pois $2/(43\log 2)<\log 2$. Há no máximo $\lceil L/5\rceil$ ímpares positivos $m<2L/5$. Isso prova a primeira contagem.

## Corte superior

Ponha $u=(p+1)/N$ e $w'=\log p$. Como $P(t)<X$, temos $p>t$ e $u>1$. Valem

$$z=\frac{T(p)}X=u^2+\frac{u(u-1)}{N-1},\qquad w'=\lambda+\log u+\log(1-1/(uN)).$$

A estimativa para $z$ implica $u^2<w'$. Como $w'<\lambda+\tfrac12\log w'<\lambda+w'/4$, segue $w'<4\lambda/3$. Assim os dois termos de correção acima somam em módulo menos que $((8/3)\lambda+2)/N$. Junto com $1/(3w')$ e $N>400\lambda^3$ isso dá

$$\left|\lambda+\log u-u^2-\frac12\right|<\frac1{2\lambda}. \tag{2}$$

Como $p>t$ são primos, o fator ímpar $t$ divide $G_+=\gcd(X,T(p))$ exatamente quando divide $p+1$. Nesse caso $p+1=2mt$ para um inteiro $m\ge1$ e

$$z=4m^2-\frac{4m^2+2m}{N},\qquad w'=\lambda+\log(2m)+\log(1-(1+1/(2m))/N).$$

Agora $2m^2<z<w'<4\lambda/3$, logo $m^2<2\lambda/3$. Os termos de correção têm soma dos módulos menor que $(4\lambda+3)/N$. O mesmo argumento dá

$$\left|\lambda+\log(2m)-4m^2-\frac12\right|<\frac1{2\lambda}. \tag{3}$$

Quando $q\in[Q,2Q]$, temos $m^2<4Q\log 2/3<Q$. Para cada $m$, a margem em (3) admite no máximo um inteiro $q\ge43$. Isso prova a segunda contagem.

## Certificado racional para $q=89$

Na condição (1), nenhum $1\le e\le17$ admite um $m$ ímpar positivo. Logo $r\le71$ e $G_-\mid2^{70}$. Na condição (2), a função $v^2-\log v+1/2$ é crescente para $v>1$. As avaliações abaixo colocam $u$ estritamente entre $4072/512$ e $4073/512$. A divisibilidade $2^{80}\mid p+1$ faria $u$ múltiplo de $1/512$, então $v_2(p+1)\le79$. Se $t\mid p+1$, teríamos $u=2m(1-1/N)$, abaixo da ponta inferior para $m\le3$ e acima da superior para $m\ge4$. Logo $G_+\mid2^{78}$.

```python
from fractions import Fraction as F

log_low, log_high = F(693147, 10**6), F(693148, 10**6)
partial = sum(F(2, (2*j + 1) * 3**(2*j + 1)) for j in range(8))
remainder = F(9, 8) * F(2, 17 * 3**17)
assert log_low < partial < partial + remainder < log_high

lam_low, lam_high = 89 * log_low, 89 * log_high
lo = lam_low - F(5, 4) - 1/lam_low
hi = lam_high - F(5, 4) + 1/lam_low
for e in range(1, 18):
    power = 2**(e - 1)
    first_odd = (int(power/hi) + 1) | 1
    assert first_odd >= power/lo

v, w = F(4072, 512), F(4073, 512)
log_v_lower = 3*log_low - (8-v)/v
log_w_upper = 3*log_high - (8-w)/8
assert v*v - log_v_lower + F(1, 2) < lam_low - 1/(2*lam_low)
assert lam_high + 1/(2*lam_low) < w*w - log_w_upper + F(1, 2)
assert 6 < v < w < 8 * (1 - F(1, 2**89))
```

O primeiro bloco usa a série de $2\operatorname{atanh}(1/3)$ para $\log 2$, com a cauda majorada pela série geométrica de razão $1/9$. Os últimos limites vêm de $-y/(1-y)\le\log(1-y)\le-y$ para $y=1-v/8$ ou $1-w/8$.
