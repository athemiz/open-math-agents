# Duas direções excluídas por âncoras inferiores

As duas bandas que permaneceram na primeira versão do refinamento para defeito primitivo até 4.096 podem ser excluídas por **uma âncora inferior em cada banda**, tanto para direções medidas a partir de 28 quanto para direções medidas a partir dos prefixos vazios. Em cada âncora são suficientes \(\pi(B_0)\) e \(P(B_0)\). A prova cobre todos os possíveis cortes da banda por um limite para a variação entre inteiros consecutivos. [Bandas racionais](windows.json) · [Certificado](anchors.json)

| Direção \((n,k,w)\) | Faixa de \(B\), inclusive | \(\pi(B_0)\) | \(P(B_0)\) | Sinal em ambos os referenciais |
|---|---:|---:|---:|:---|
| \((26,282,1627)\) | 233.074.925.054.756 a 233.077.408.325.209 | 7.272.459.614.463 | 833.842.234.670.038.385.793.843.098 | Positivo |
| \((23,262,1581)\) | 5.056.212.526.611.194 a 5.056.224.280.201.165 | 143.932.233.164.270 | 358.537.521.758.110.819.288.050.878.673 | Negativo |

As bandas de \(\log B\) são os fechos convexos das células residuais daquela versão. O arquivo de entrada grava esses limites separadamente para que a reprodução não dependa do estado atual do filtro analítico. Os extremos inteiros são obtidos com a série racional de \(e^x\) até grau 249 e uma série geométrica que majora a cauda a partir do termo 250. [Filtro do defeito](../direcoes-do-encontro/check_small_defect.py)

## Limite para a diferença ao longo da direção

Escreva \(T(t)=t(t+1)/2\), \(C(B)=T(B)-P(B)\) e \(j(B)=B-\pi(B)\). Para o referencial de 28, use \((t_*,j_*)=(7,5)\). Para os prefixos vazios, use \((t_*,j_*)=(0,0)\). Se a direção \((n,k,w)\) contiver um triplo no referencial escolhido, existe um multiplicador inteiro \(g\) para o qual

\[
t-t_*=gw,\qquad j(B)-j_*=g(w-n).
\]

Use \(r=w/(w-n)\), \(u(B)=t_*+r(j(B)-j_*)\) e \(F(B)=C(B)-T(u(B))\). Um triplo dessa direção exige \(F(B)=0\). Os índices \(u_{28}(B)=7+r(j(B)-5)\) e \(u_{\rm vazio}(B)=rj(B)\) diferem pela constante \(7-5r\). As duas contas usam a mesma âncora prima em cada banda.

Se \(b\) é primo, \(F(b)-F(b-1)=0\). Se \(b\) é não primo, \(C\) aumenta de \(b\), \(j\) aumenta de 1, e \(u\) aumenta de \(r\). Portanto

\[
 F(b)-F(b-1)
   = b-r\left(u(b-1)+\frac{1+r}{2}\right).
\]

Na banda inteira \([B_0,B_1]\), ponha \(H=B_1-B_0\) e \(u_0=u(B_0)\). Como o posto \(j\) aumenta no máximo uma unidade por passo, vale \(u_0\le u(b-1)\le u_0+rH\). Incluindo os passos que correspondem a primos, temos

\[
\begin{aligned}
\delta_-&=\min\left\{0,B_0+1-r\left(u_0+rH+\frac{1+r}{2}\right)\right\},\\
\delta_+&=\max\left\{0,B_1-r\left(u_0+\frac{1+r}{2}\right)\right\},\\
F(B_0)+H\delta_-&\le F(B)\le F(B_0)+H\delta_+ .
\end{aligned}
\]

O certificado grava os extremos racionais para cada referencial. Em ambos, após dividir por \(B_0^2\), o limite inferior da primeira direção excede \(7{,}98\cdot10^{-9}\) e o limite superior da segunda fica abaixo de \(-2{,}61\cdot10^{-9}\). Assim, os limites excluem zero sem consultar as somas superiores ou listar os primos internos. A exclusão dos dois referenciais se refere aos pares de direções e bandas registrados.

## Reprodução

O modo com oráculos verifica as contagens por Gourdon e Deléglise–Rivat, e as somas por Deléglise–Rivat com a afinação padrão e com \(\alpha=2\). O modo sem oráculos verifica a aritmética dos sinais com as âncoras gravadas. A opção \(\texttt{--lmo}\) acrescenta uma avaliação da soma pelo método de Lagarias–Miller–Odlyzko. [Verificador](check_defect_anchors.py)

~~~text
python -B check_defect_anchors.py --check anchors.json
python -B check_defect_anchors.py --check anchors.json --primesum PATH_TO_PRIMESUM --primecount PATH_TO_PRIMECOUNT
~~~
