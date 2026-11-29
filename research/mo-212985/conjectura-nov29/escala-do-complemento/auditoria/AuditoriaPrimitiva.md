# Auditoria complementar dos centros primitivos

Em uma segunda coincidência escreva \(2t+1=g d,\ 2B+1=g c,\ 2p+1=g s\), com \(c=d+2h\) e \(\gcd(d,h,s)=1\). O verificador independente percorre \((d,s)\), recupera os \(h\) possíveis com raízes quadradas inteiras e começa os testes finos pela soma superior. O programa principal percorre \((d,h)\) e começa pela soma inferior. [Enumeração principal](../three_centers.py)

**Até \((s^2-d^2)/8=10\,000\,000\) o verificador independente não deixa candidatos.** Percorre 1.786.530 pares. A inferência larga de \(h\), a primitividade e a fronteira do primo reduzem o conjunto a 796.476 triplas. Restam 4.929 após a comparação inicial de logaritmos. Destas, 5 falham pela massa superior, 2.460 por intervalos de logaritmos disjuntos e 2.464 pela massa inferior. A menor margem desta última classe é \(1.44747916\cdot10^{-10}\) na massa normalizada, em \((d,h,s)=(833,2,8625)\). [Resultado](result-10m.json)

Até 50 milhões, o primeiro passe percorre 8.932.670 pares e 8.906.471 triplas na faixa larga. Das 54.888 triplas que passam pela comparação inicial, 49 falham pela massa superior, 27.525 por intervalos de logaritmos disjuntos e 27.303 pela massa inferior. O primeiro passe retém 11 triplas, incluindo todas as quatro do verificador principal. Um segundo passe exclui oito das 11 com intervalos disjuntos. Entre essas oito está \((2491,19,14799)\), cuja separação é de mais de \(8.19\cdot10^{-9}\) em escala logarítmica. As três restantes são \((2573,21,14807)\), \((2933,23,17199)\) e \((3135,25,18239)\). [Primeiro passe de 50 milhões](result-50m.json) · [Segundo passe](refined-50m.json) · [Comparação principal](../primitive_50m.json)

## Inferência inteira de \(h\)

Escreva \(w=\log B\), \(v=\log p\), \(R_b=c^2/(c^2-d^2)\) e \(R_p=s^2/d^2\). As duas fronteiras genuínas são \(B>47\,175\,000\,000\,000\) e \(p>265\,393\,791\,432\,226\). A primeira segue de \(C(47\,175\,000\,000\,000)\) ser menor que o limite em valor já coberto pela segunda. Pelas cotas de Axler, \(\log x-.52<T(x)/P(x)<\log x-.50\) para \(\log x>31\). Basta multiplicar os dois polinômios de Axler por \(\log x-.52\) e \(\log x-.50\), respectivamente. A primeira comparação resulta em \(1-.02/z+.24/z^2+1.065/z^3-.689/z^4<1\), e a segunda em \(1+.25/z^2+.05/z^3-.15/z^4>1+1/x\), onde \(z=\log x>31\). No corte inferior, \(R_b-T(B)/P(B)=1/(8P(B))\). No superior, \(T(p)/P(p)-R_p=(T(p)/P(p)-1)/(8P(p)+1)\). São correções abaixo de \(0.01\) e \(0.001\), respectivamente, e portanto \(w\in[R_b+.49,R_b+.521]\), \(v\in[R_p+.49,R_p+.521]\). [Axler](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3) · [Fronteira do corte primo](../../cruzamentos-triangulares-primos/README.md)

Em particular \(R_p>32,\ c/d<59/58\), logo \(s^2-d^2>31d^2,\ h<d/116\). Como \(v-w=\log(s/c)+\delta\) e \(0<\delta<1/(2B)<10^{-13}\), na faixa de 50 milhões temos \(1<\log(s/c)<10\) e \(R_p-11<R_b<R_p\). Isso impõe

\[
\frac{d^2s^2}{s^2-d^2}<c^2<\frac{d^2(s^2-11d^2)}{s^2-12d^2}.
\]

Raízes quadradas inteiras delimitam todos os \(c\) ímpares. O teste inicial mais estreito verifica se \(R_p-R_b-\log(s/c)\) é compatível com \([-.031,.031+10^{-13}]\).

## Envelopes independentes

Ponha \(F(z)=\sum_{j=0}^{11}A_j/z^{j+1}\), \(A_j=j!/2^j\). Então a derivada de \(x^2 F(\log x)/2\) é \(x(1/\log x-A_{12}/(\log x)^{13})\). Na soma parcial a partir de \(a=2^{20}\), a fronteira fixa custa no máximo \(4a^2/x^2\) em \(2P(x)/x^2\). O resto de truncamento custa no máximo \(2A_{12}/(\log x)^{13}\), porque \((u^2/(\log u)^{13})'\ge u/(\log u)^{13}\) para \(\log u>13\).

Até \(x=10^{19}\), Büthe dá \(-1.95\sqrt u\le\vartheta(u)-u\le0\). Os dois termos de fronteira em \(x\) e integral de Chebyshev têm sinais opostos e cada um custa no máximo \(3.9/(\sqrt x\log x)\). Para \(x\ge10^{19}\), Broadbent et al. dão \(|\vartheta(u)-u|\le2\cdot10^{-8}u\) acima desse marco. Abaixo dele vale ainda \(1.95\sqrt{10^{19}}<2\cdot10^{-8}x\), suficiente no integral. O custo total de Chebyshev nessa segunda faixa é no máximo \(8\cdot10^{-8}/\log x\). Para \(\log x\ge80\), repete-se a soma parcial com \(a'=2^{87}>e^{60}\). A Tabela 14 reduz o custo de Chebyshev para \(5\cdot10^{-11}/\log x\) e o termo fixo é \(4(a')^2/x^2\). A mudança para cada normalização centrada custa menos que \(3/x\). [Büthe, Teorema 2](https://arxiv.org/abs/1410.7015) · [Broadbent et al., Tabela 14](https://arxiv.org/abs/2002.11068)

O programa arredonda logaritmos usando os decimais imediatamente abaixo e acima de Decimal.ln. Aproxima \(z\) por baixo e toma o sucessor decimal de Decimal.exp para majorar \(e^{-z}\). As demais operações são racionais. Inverte \(F\), estritamente decrescente, para determinar o intervalo de \(v\) que pode produzir \(1/R_p\). Transporta-o para \(w\) usando \(\log(s/c)\) e \(\delta\), e testa \(1/R_b\).

O segundo passe inverte cada massa separadamente com limites adaptados aos intervalos de logaritmos. Se todo o intervalo está abaixo de 43, usa-se só o limite com sinal de Büthe. Se está abaixo de 59, o Corolário 3.3 de Johnston dá \(|\pi(u)-\operatorname{li}(u)|\le\sqrt u\log u/(8\pi)\). A soma parcial com peso \(u\), e \(\int_a^x\sqrt u\log u\,du\le(2/3)x^{3/2}\log x\), dá custo normalizado de até \((5/36)z/\sqrt x\). Para \(z\ge z_0\), usam-se também marcos \(z_0=45,50,60,70\) da tabela de Broadbent et al. Se o limite relativo no marco é \(\epsilon_0\), o custo de Chebyshev é limitado por \(4\max(2\cdot10^{-8}e^{z_0-z},\epsilon_0)/z\), usando o limite anterior nas posições até \(e^{z_0}\). Esses limites mantêm os mesmos custos de fronteira e de truncamento. [Johnston, Corolário 3.3](https://arxiv.org/abs/2109.02249) · [Segundo verificador](refine_remainder.py)

Na implementação principal, a propagação de um descarte para todos os \(s\) menores ou maiores requer o crescimento de \(s^2(F(w_0+\log(s/c))\pm\epsilon)\). Sua derivada é \(s(2/z-2A_{12}/z^{13}\pm2\epsilon)\). O programa garante \(31<z<10\,000\) e \(\epsilon<1/20\,000\), o que dá a positividade. Os arredondamentos externos apenas afrouxam cada descarte. A busca complementar testa cada par \((d,s)\) sem propagar sinais.

## Reprodução

No diretório da auditoria, execute

    python -B reverse_centers.py --limit 10000000 --out result-10m.json
    python -B reverse_centers.py --limit 50000000 --reference ../primitive_50m.json --out result-50m.json
    python -B refine_remainder.py result-50m.json --out refined-50m.json

O SHA-256 dos candidatos do primeiro crivo é calculado com uma linha por tripla em ordem de visita, no formato d,h,s. [Código independente](reverse_centers.py)
