# Quase toda fronteira divide uma parcela nos dois balanços ordenados

Escreva \(T(t)=t(t+1)/2\), \(P(x)=\sum_{q\le x,\ q\text{ primo}}q\) e \(C(x)=T(\lfloor x\rfloor)-P(x)\). Um encontro triplo dá dois balanços entre parcelas em ordem crescente:

\[
P(t)=C(B)-C(t),\qquad C(t)=P(p)-P(t).
\]

O primeiro vale sempre que \(C(B)=T(t)\), com \(B\) não primo. O segundo vale sempre que \(P(p)=T(t)\), com \(p\) primo. Denote por \(N\) a quantidade de não primos em \((t,B]\) e por \(K\) a quantidade de primos em \((t,p]\).

**Existe uma constante absoluta \(c>0\) tal que o primeiro balanço tem \(O(N e^{-c\sqrt{\log t}})\) somas parciais comuns interiores e o segundo tem \(O(K e^{-c\sqrt{\log t}})\).** As estimativas valem uniformemente nas alturas em que cada balanço é exato. Cada fronteira entre duas parcelas do lado direito que não cai numa soma comum divide uma parcela do lado esquerdo. Como toda parcela do lado direito excede \(t\), nenhuma parcela do lado esquerdo é dividida duas vezes. Assim um eventual triplo grande exige que quase toda fronteira divida uma parcela em cada transporte ordenado.

Para construir o transporte, represente cada lista de parcelas como uma partição da faixa de massa, com comprimentos inteiros e na ordem dada. A entrada da linha \(i\), coluna \(j\), é o comprimento da interseção dos dois intervalos. Esse transporte é o único sem cruzamentos de ordem. A primeira entrada deve ser o mínimo dos dois primeiros comprimentos, pois qualquer valor menor deixaria entradas positivas simultâneas à sua direita e abaixo dela. O mesmo argumento continua depois de retirar a primeira linha ou coluna esgotada. Uma soma parcial comum interior é precisamente uma fronteira de ambas as partições.

## Aproximações para as duas razões de parcelas

Ponha \(L=\log t\), \(F(x)=\operatorname{li}(x^2)\) e \(G(x)=x^2/2-F(x)\). Há uma constante absoluta \(a>0\) tal que, com \(\epsilon=e^{-a\sqrt L}\), uniformemente em \(t^{9/10}\le x\le t^2\),

\[
 P(x)=F(x)+O(x^2\epsilon),\qquad C(x)=G(x)+O(x^2\epsilon),\qquad
 F(x)=\frac{x^2}{2\log x}\left(1+\frac1{2\log x}+O((\log x)^{-2})\right).
\]

As mesmas estimativas e o teorema dos números primos dão \(B\sim t\), \(B-t\sim t/(2L)\), \(N\sim t/(2L)\) no balanço inferior. De fato, \((B-t)(B+t+1)=2P(B)\), e a diferença das aproximações para \(\pi(B),\pi(t)\) mostra que \(\pi(B)-\pi(t)=o(B-t)\). No superior, \(p\sim t\sqrt L\) e \(K\sim t/\sqrt L\). [Axler, equações (1.2)–(1.4)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Escolha \(\delta=\epsilon^{1/20}\). Para \(z\in[\delta,1]\), defina as razões suaves

\[
 R_-(z)=\frac{b(zt)}{zt},\quad G(b(q))=G(t)+F(q),\qquad
 R_+(z)=\frac{r(zt)}{zt},\quad F(r(s))=F(t)+G(s).
\]

Os inversos são tomados no ramo crescente, acima de \(t\). Temos \(t\le b(q)\le 2t\), \(t\le r(s)\le2t\sqrt L\) nas duas definições. No primeiro caso,

\[
 \frac{q b'(q)}{b(q)}
 =\frac{q^2}{b(q)^2\log q\,(1-1/\log b(q))}<\frac12
\]

para \(t\) suficientemente grande. Logo \(-R_-'(z)\ge R_-(z)/(2z)\ge1/2\).

Para o segundo inverso, escreva \(w=\log r(s)\) e \(v=\log s\). A expansão de \(F\) dá

\[
 \frac{r(s)^2}{w}-s^2\left(1-\frac1v\right)
 =2F(t)-\frac{F(r(s))}{w}+O(t^2/L^2)
 \ge (1/2+o(1))\,\frac{t^2}{L}.
\]

Aqui \(w\ge L\), \(v\sim L\) uniformemente e \(F(r(s))=F(t)+G(s)\le (1/2+o(1))t^2\). Derivar a equação de \(r(s)\) mostra que \(s r'(s)/r(s)=s^2(1-1/v)/(r(s)^2/w)\). Como \(r(s)^2/w\ll t^2\), segue \(1-s r'(s)/r(s)\gg 1/L\). Além disso \(F(r(s))\ge G(s)\gg s^2\), logo \(R_+(z)\gg\sqrt L\). Concluímos

\[
                         -R_+'(z)\gg 1/\sqrt L.
\]

As duas razões são, portanto, decrescentes, e seus valores são \(O(\sqrt L/\delta)\).

## Duas fronteiras próximas impõem uma razão racional

Em cada balanço, ordene as fronteiras comuns, incluindo a fronteira terminal. Para uma fronteira interior, chame \(j\) o número de parcelas do lado direito até ela e \(b\) o número de parcelas desse lado até a próxima fronteira comum. Ponha \(M=\lfloor1/\delta\rfloor\). Se \(b>M\), há no máximo \(N/M\) dessas fronteiras inferiores, ou \(K/M\) superiores, pois os intervalos de postos usados são disjuntos.

No inferior, a fronteira corresponde a \(P(q)=C(n)-C(t)\), com \(q\le t\) primo e \(t<n\le B\) não primo. No superior, corresponde a \(C(s)=P(u)-P(t)\), com \(s\le t\) não primo e \(t<u\le p\) primo. Se \(q<\delta t\) ou \(s<\delta t\), respectivamente, a massa até a fronteira é \(O(\delta^2t^2)\). Cada parcela da direita excede \(t\), logo esses casos dão \(j=O(\delta^2t)\), quantidade \(O(N\delta)\) ou \(O(K\delta)\).

Nos demais casos tome \(z=q/t\) ou \(z=s/t\), conforme o balanço. As aproximações e o teorema do valor médio dão \(|n-b(q)|=O(t\epsilon)\) e \(|u-r(s)|=O(tL^2\epsilon)\). No segundo caso o erro na equação das massas é \(O(t^2L\epsilon)\) e \(F'(x)\gg t/L\) entre os dois argumentos, ambos acima de \(t\).

Se \(b\le M\), seja \(d\) a quantidade de parcelas da esquerda entre as mesmas fronteiras. A igualdade das massas faz \(d/b\) igual à média das parcelas da direita dividida pela média das da esquerda. Como cada parcela da esquerda excede ou se iguala a \(\delta t\) nesse trecho, \(d\ll M\sqrt L/\delta\). Ponha \(\eta=\sqrt\epsilon=\delta^{10}\). Todo intervalo \((x,x(1+\eta)]\) com \(\delta t\le x\le 2t\sqrt L\) contém \(\gg x\eta/L\) primos a partir de altura suficiente. Com efeito, o incremento de \(F\) é \(\asymp x^2\eta/L\), o erro é \(O(x^2\epsilon)\), e cada parcela prima vale no máximo \(x(1+\eta)\). Essa quantidade supera \(M\sqrt L/\delta\). No lado não primo, a distância para avançar \(a_0\) não primos é no máximo \(2a_0+1\), pela presença dos pares. Portanto as médias das novas parcelas diferem dos seus cortes iniciais por um fator \(1+O(\eta)\), em ambos os balanços. Juntando o erro nas inversões obtemos

\[
                  |d/b-R_\pm(z)|\ll L^2\eta/\delta.              \tag{1}
\]

## Contagem das fronteiras

O número de frações \(d/b\) possíveis em (1), com \(1\le b\le M\), é \(O(\sqrt L\,\delta^{-3})\), somando os limites \(d\ll b\sqrt L/\delta\) para cada denominador. Para cada fração, as cotas de derivada e (1) confinam \(z\) a um intervalo de comprimento \(O(L^{5/2}\eta/\delta)\).

Em qualquer intervalo de comprimento \(w_0\) para \(z\), a diferença de massas entre duas fronteiras extremas é no máximo \(t^2 w_0\). Para ver isso, use a diferença de \(P(q)\) no caso inferior e de \(C(s)\) no superior. Cada nova parcela nesses prefixos vale no máximo \(t\) e os cortes diferem em no máximo \(t w_0\). O posto da direita aumenta em no máximo essa diferença de massas dividida por \(t\), pois cada parcela da direita excede \(t\). Logo há \(O(1+t w_0)\) fronteiras em cada intervalo.

O total que resta após os casos de postos longos e argumentos pequenos é, portanto,

\[
 O\!\left(\sqrt L\,\delta^{-3}+tL^3\eta\delta^{-4}\right)
   =O\!\left(\sqrt L\,\delta^{-3}+tL^3\delta^6\right),
\]

que é \(O(N\delta)\) no inferior e \(O(K\delta)\) no superior. Isso prova as duas estimativas com \(c=a/20\).

## Controles exatos

| Balanço | \(t\) | Corte | Massa | Fronteiras interiores da direita | Fronteiras comuns interiores |
|---|---:|---:|---:|---:|---:|
| Inferior | 7 | 9 | 17 | 1 | 0 |
| Superior | 7 | 11 | 11 | 0 | 0 |
| Inferior | 29.210 | 30.808 | 43.634.067 | 1.453 | 1 |
| Inferior | 2.345.107 | 2.432.340 | 194.227.210.781 | 81.309 | 0 |
| Superior | 516 | 1.327 | 110.838 | 119 | 1 |
| Superior | 328.777 | 1.207.429 | 49.611.946.720 | 65.141 | 0 |

O verificador recria as duas listas por Eratóstenes, confirma a triangularidade da soma pelo seu corte original e compara as somas parciais em ordem. Os dois balanços de valor 28 passam. Os controles maiores têm um dos dois balanços exatos e mostram que exigir uma fronteira comum interior já falha em cada lado isoladamente. O limite analítico também exclui uma descida que precise de uma proporção fixa de fronteiras comuns. A existência de outro triplo permanece em aberto. [Verificador](check_ordered_transports.py) · [Dados dos 16 balanços](controles.json) · [Estimativa anterior para transportes arbitrários](../balanca-dos-dois-cortes/SufixoDaBalanca.md#a-igualdade-inferior-não-admite-agrupamento-sem-divisões)
