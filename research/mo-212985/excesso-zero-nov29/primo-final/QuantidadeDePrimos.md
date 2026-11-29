# Peso dos primos nas janelas da congruência terminal

Escreva $T(t)=t(t+1)/2$, $P(x)=\sum_{q\le x,\ q\text{ primo}}q$ e $C(x)=T(x)-P(x)$. Para um primo $p$, tome $Y=P(p)$ e $U=P(B)$, onde $B$ é o primeiro corte com $C(B)\ge Y$. Quando $8Y+1$ é invertível módulo $p$, ponha

$$R_p=\frac{8(Y+U)+1}{8Y+1}\quad\text{em }\mathbb F_p.$$

Fixe $L$ suficientemente grande e $H=L^{3/4}/\log L$. Há uma união explícita de intervalos $E_L\subset[L,2L]$ tal que qualquer encontro triplo com $L\le\log p\le2L$ e $R_p=(a/b)^2$ para inteiros positivos $a,b$ com $a+b\le H$ satisfaz $\log p\in E_L$. A medida relativa de $E_L$ e a fração do peso primo da faixa que ele contém são ambas

$$O\left(\frac{H^2}{L^{3/2}}\right)=O\big((\log L)^{-2}\big),$$

usando o peso $(\log p)/p$ por primo. Fora de $E_L$, a congruência para qualquer desses pares de coeficientes exclui o encontro. [Problema original](https://mathoverflow.net/questions/212985) · [Restrição em faixas explícitas](RazoesModuloPrimo.md)

## Localização das janelas

Num encontro $Y=C(B)=T(t)$, escreva $h=B-t$, $J=B+t+1$ e $\ell=\log p$. Os discriminantes são $(J-h)^2$ e $(J+h)^2$. A expansão $2P(x)=x^2(1/\log x+1/(2\log^2 x)+O(\log^{-3}x))$ dá

$$t=\frac{p}{\sqrt\ell}\left(1+\frac1{4\ell}+O(\ell^{-2})\right),\qquad B=\frac{p}{\sqrt\ell}\left(1+\frac3{4\ell}+O(\log\ell/\ell^2)\right).$$

Para $B$, primeiro $C(B)\sim B^2/2$ dá $B\sim p/\sqrt\ell$. Logo $2P(B)/B^2=1/\ell+O(\log\ell/\ell^2)$, o que dá a segunda expansão ao substituir em $2Y=B(B+1)-2P(B)$. Daí $p/J=\sqrt\ell/2-1/(4\sqrt\ell)+O(\log\ell/\ell^{3/2})$ e $h/J=1/(4\ell)+O(\log\ell/\ell^2)$. Para $L$ suficientemente grande, $J+h\le3p/\sqrt\ell$, $|p/J-\sqrt\ell/2|\le1/(2\sqrt\ell)$ e $h/J\le1/(2\ell)$. [Axler, equação (1.4)](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf#page=3)

A congruência força $p$ a dividir um dos fatores $b(J+h)\pm a(J-h)$. Ambos são não nulos. Para o sinal de menos, um zero exigiria $a/b=(J+h)/(J-h)>1$, embora $a/b-1\ge1/b\ge1/H$ e $2h/(J-h)=O(1/L)$. Logo, para algum inteiro $m$ e inteiros $n,d$,

$$mp=nJ+dh,\qquad 1\le |m|\le3H/\sqrt L,\qquad |n|,|d|\le H.$$

Dividindo por $J$ e escrevendo $\|x\|$ para a distância de $x$ ao inteiro mais próximo, obtemos

$$\left\|m\frac{\sqrt\ell}{2}\right\|\le |m|\left|\frac{\sqrt\ell}{2}-\frac pJ\right|+|d|\frac hJ\le2H/L.$$

Ponha $M=\lfloor3H/\sqrt L\rfloor$ e $\varepsilon=2H/L$. Tomamos $E_L$ como a união em $[L,2L]$ das janelas $\|m\sqrt\ell/2\|\le\varepsilon$, com $1\le m\le M$. Para cada $m$, a variável $v=\sqrt\ell/2$ percorre um intervalo de comprimento $O(\sqrt L)$, com $d\ell/dv=O(\sqrt L)$. Nesse intervalo a condição é a união de $O(m\sqrt L+1)$ janelas de comprimento no máximo $2\varepsilon/m$. Em $\ell$ elas têm comprimento total $O(\varepsilon L)$ por $m$. Logo $|E_L|\ll M\varepsilon L\ll H^2/\sqrt L$, e a união tem $O(M^2\sqrt L+M)=O(L)$ componentes.

## Passagem para primos genuínos

Seja $\vartheta(x)=\sum_{p\le x}\log p$. O limite quantitativo $\vartheta(x)=x+O(xe^{-c\sqrt{\log x}})$, com alguma constante $c>0$, segue do Corolário 14 de Fiori, Kadiri e Swidinsky. Para quaisquer $L\le u\le v\le2L$, a soma parcial dá uniformemente

$$\sum_{e^u<p\le e^v}\frac{\log p}{p}=\frac{\vartheta(e^v)}{e^v}-\frac{\vartheta(e^u)}{e^u}+\int_{e^u}^{e^v}\frac{\vartheta(x)}{x^2}\,dx=v-u+O\big((1+v-u)e^{-c\sqrt L}\big).$$

Incluir o extremo inferior, se for primo, custa no máximo $O(Le^{-L})$. Somando sobre as componentes disjuntas de $E_L$, obtemos $\sum_{\log p\in E_L}(\log p)/p=|E_L|+O(Le^{-c\sqrt L})$. O peso de toda a faixa é $L+O(Le^{-c\sqrt L})$. [Fiori, Kadiri e Swidinsky, Corolário 14](https://arxiv.org/pdf/2206.12557#page=8)

O limite variável $a+b\le(\log p)^{3/4}/\log\log p$ também admite uma cobertura dos primos excepcionais com soma de recíprocos convergente. Em cada faixa $L\le\log p\le2L$ com $L=2^k$, esse limite é no máximo $2H$. Use a mesma construção com $2H$ no lugar de $H$, que preserva a cota $O(L/(\log L)^2)$ para o peso primo. Como $\log p\ge L$, a soma de $1/p$ na cobertura dessa faixa é $O((\log L)^{-2})=O(k^{-2})$. A soma sobre todas as faixas converge.

A conclusão é ponderada. Quando $2L=4k^2$, por exemplo, a janela com $m=1$ contém $[2L-\log2,2L]$ para $k$ grande, pois ali $|\sqrt\ell/2-k|=O(L^{-1/2})=o(\varepsilon)$. Portanto a cobertura de pequena medida pode conter todos os primos entre $e^{2L}/2$ e $e^{2L}$, uma fração positiva da contagem usual. A cota controla os encontros sujeitos à congruência indicada. A frequência com que a razão genuína satisfaz a congruência permanece em aberto.
