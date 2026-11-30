# Intervalos racionais para os logaritmos elípticos reais

Nas curvas \(E_k:y^2=(x+2k)(x+k)(x+2)\), tome \(G_9=(-16,14)\) e \(G_{10}=(-18,16)\). Com \(\Omega\) o período real positivo de \(\omega=dx/(2y)\), a escolha de \(\alpha_k=\log_{\mathbb R}([2]G_k)/\Omega\) em \((0,1/2)\) tem o intervalo racional \([A_k,A_k+1]/10^{270}\), onde

```text
A_9  = 262744544895414196046976007032839484770366332634812231188963094037572895792174184878966552421203463421148894141272896926919148196055149777739883321655366693941866821651063148672736979367695379611287872884699609784744272993682020945033269446483096115919539908679487683060
A_10 = 248375814927757251771394816861908301664152165914387801740329358378655951984166946451864884947121682522443654958680286651015330414365659203496106928167965891512460591345655937584300437243134566827479764418490871301718784164803805449091274781699697739077721287825424424618
```

Cada intervalo tem largura \(10^{-270}\). O código usa apenas inteiros, `Fraction` e `isqrt`. Parte dos pontos racionais especificados, calcula a duplicação e certifica ambas as extremidades por arredondamento para fora. A função `certified_interval(k, digits=270)` devolve a tripla de inteiros `(numerador_inferior, numerador_superior, denominador_comum)`. [Código e verificador](intervalos_reais.py)

## Período, duplicação e mudança de variável

A duplicação dá \([2]G_9=(7,-60)\) e \([2]G_{10}=(41/4,-693/8)\). A componente real da origem tem \(x\ge-2\) nas duas ramificações. Percorrer o ciclo inteiro soma duas integrais iguais de \(dx/(2\sqrt{(x+2k)(x+k)(x+2)})\), de \(-2\) a \(\infty\). Para o ponto duplicado, toma-se apenas a integral de sua coordenada \(x_2\) até \(\infty\). O sinal positivo corresponde a partir da origem na ramificação \(y<0\), com \(x\) decrescente. Inverter a orientação troca o sinal do logaritmo módulo \(\Omega\).

Ponha \(a=2k-2\), \(m=k/a\) e \(v=a/(x_2+2k)\). A mudança \(x=-2k+a/u^2\) transforma a integral de \(dx/(2\sqrt{(x+2k)(x+k)(x+2)})\) em
\[
-\frac{1}{\sqrt a}\frac{du}{\sqrt{(1-u^2)(1-mu^2)}}.
\]
O limite \(x=-2\) corresponde a \(u=1\), e \(x=x_2\) corresponde a \(u=\sqrt v\). Assim
\[
 \alpha_k=\frac{\displaystyle\int_0^{\sqrt v}
                    \frac{du}{\sqrt{(1-u^2)(1-mu^2)}}}
                 {\displaystyle 2\int_0^1
                    \frac{du}{\sqrt{(1-u^2)(1-mu^2)}}},
 \qquad
 (m,v)=(9/16,16/25),\ (5/9,72/121),
\]
respectivamente. O fator \(\sqrt a\) cancela nas duas integrais. [Conversão de períodos completos em integrais de Legendre, NIST DLMF §23.6](https://dlmf.nist.gov/23.6)

## Séries positivas e caudas geométricas

Escreva \(a_n=\binom{2n}{n}/4^n\), os coeficientes de \((1-z)^{-1/2}\). Com \(u=\sin\theta\), a integral completa é
\[
 \int_0^1\frac{du}{\sqrt{(1-u^2)(1-mu^2)}}
   =\frac{\pi}{2}\sum_{n\ge0}a_n^2m^n .
\]
Com efeito, \(0<m<1\) permite integrar a série de \((1-m\sin^2\theta)^{-1/2}\) termo a termo, e integração por partes dá \(\int_0^{\pi/2}\sin^{2n}\theta\,d\theta=\pi a_n/2\). Como \(0<a_n\le1\), a cauda da soma sem o fator \(\pi/2\), a partir do termo \(N\), está entre 0 e \(m^N/(1-m)\). [Expansão da integral completa, NIST DLMF 19.5.1](https://dlmf.nist.gov/19.5.E1)

Para a integral incompleta, defina \(c_n=[z^n]\,(1-z)^{-1/2}(1-mz)^{-1/2}\). São não negativos, e \(c_n\le1\) porque a convolução coeficiente a coeficiente só aumenta quando se substitui \(m\) por 1, caso em que o produto é \((1-z)^{-1}\). Diferenciar o produto dá a recorrência
\[
c_{-1}=0,\quad c_0=1,\qquad
 2(n+1)c_{n+1}=(1+m)(2n+1)c_n-2mn c_{n-1}.
\]
A integral incompleta é \(\sqrt v\sum_{n\ge0} c_n v^n/(2n+1)\). Essa expansão converge uniformemente em \(0\le u\le\sqrt v<1\). A cauda, sem o fator \(\sqrt v\), está entre 0 e \(v^N/((2N+1)(1-v))\). Logo, se \(S_c,S_i\) indicam as duas somas positivas, vale
\[
                       \alpha_k=\frac{\sqrt v\,S_i}{\pi S_c}.
\]

O código limita \(\pi\) pela identidade de Machin \(\pi=16\arctan(1/5)-4\arctan(1/239)\). Pela fórmula de adição da tangente, \(\tan(4\arctan(1/5))=120/119\) e \(\tan(4\arctan(1/5)-\arctan(1/239))=1\). O último ângulo está em \((0,\pi/2)\), logo é \(\pi/4\). A expansão alternada de cada arco tangente é limitada por duas somas parciais consecutivas. Para \(\sqrt v\), com escala inteira \(M\), usamos \(J=\operatorname{isqrt}(\lfloor M^2v\rfloor)\), que dá \(J/M\le\sqrt v<(J+1)/M\).

Todas as extremidades são racionais. O programa soma até obter caudas menores que \(10^{-290}\) na precisão padrão e combina as extremidades de modo monotônico, usando as cotas inferiores do denominador para limitar \(\alpha_k\) por cima e as superiores para limitá-lo por baixo. O arredondamento final é por pisos e tetos inteiros ao denominador \(10^{270}\).

```powershell
python -B intervalos_reais.py --digits 270
```
