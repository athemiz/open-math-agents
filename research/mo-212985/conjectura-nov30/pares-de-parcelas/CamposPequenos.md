# Quantos campos pequenos estão disponíveis nos módulos do teste

Escreva \(\log_1 B=\log B,\ \log_{i+1}B=\log(\log_i B)\). Para \(B\) suficientemente grande, tome
\[
   H=64\,\log_3 B\,\log_4 B,\qquad
   \mathcal D=\{H<d\le2H:\ d\text{ primo},\ d\equiv1\bmod4\},\qquad
   k=|\mathcal D|.
\]
Então \(k\sim32\log_3 B\). Entre todos os primos ímpares \(\ell\le B^{2/5}\), excetuando um conjunto de soma recíproca \(o(1)\), a fração dos \(d\in\mathcal D\) com \((-d/\ell)=-1\) está em \([1/4,3/4]\). As exceções não dependem de \(X,U,V\).

Remova os \(\ell\in\mathcal D\), de massa \(O(1/\log H)\). Como \(d\equiv1\bmod4\), a reciprocidade transforma \((-d/\ell)\) em \((-1/\ell)(\ell/d)\). Basta controlar
\[
                       T(n)=\sum_{d\in\mathcal D}(n/d).
\]
Para \(\ell\le H^{1/3}\), aplique Bombieri–Vinogradov à contagem de \(d\in(H,2H]\) nas classes reduzidas módulo \(4\ell\). Os módulos \(4\ell\) com erro máximo maior que \(H/(20\varphi(4\ell)\log H)\) têm \(\sum 1/\ell=o(1)\). Em qualquer outro \(\ell\), as classes com \(d\equiv1\bmod4\) se dividem igualmente entre os dois sinais da reciprocidade. A cota de erro somada sobre as classes fornece a fração exigida. [Bombieri](https://doi.org/10.1112/S0025579300005313).

Para \(H^{1/3}\le L\le H^6\), o crivo quadrático de Heath-Brown, com índices ímpares livres de quadrados e coeficientes indicadores dos \(d\), dá
\[
       \sum_{\ell\ {\rm primo},\,L<\ell\le2L}|T(\ell)|^2
                 \ll_\epsilon (LH)^\epsilon (L+H)k .
\]
Por Markov, os primos dessa faixa com \(|T(\ell)|>k/2\) têm massa recíproca \(O_\epsilon((LH)^\epsilon(1+H/L)/k)\). Para \(\epsilon=1/100\), a soma sobre as \(O(\log H)\) faixas é \(o(1)\). [Heath-Brown, Teorema 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf).

Ponha \(M=\prod_{d\in\mathcal D}d\). Para \(H^6\le L<M^2\), expanda a quarta potência de \(T\) e some sobre todos os inteiros da faixa. Os \(O(k^2)\) produtos quadrados de quatro primos contribuem \(O(Lk^2)\). Cada produto não quadrado dá um caráter não principal de período no máximo \((2H)^4\), com soma nula no período e erro \(O(H^4)\) nos extremos. A massa recíproca excepcional em cada faixa é, assim, \(O(k^{-2}+H^4/L)\). Como \(\log M=O(k\log H)\), a soma é \(O(\log H/k+H^{-2})=o(1)\).

Para \(L\ge M^2\), os \(k\) sinais são independentes e uniformes nas classes invertíveis módulo \(M\), por restos chineses. A fração dessas classes com \(|T|>k/2\) é no máximo \(2e^{-k/8}\): a função geradora de cada sinal é \(\cosh u\le e^{u^2/2}\), e aplica-se Markov com \(u=1/2\) a cada cauda. Brun–Titchmarsh em cada classe reduzida, com \(\log(L/M)\ge\tfrac12\log L\), dá massa excepcional \(O(e^{-k/8}/\log L)\) por faixa. Somando as faixas diádicas até \(B^{2/5}\) o custo é
\[
                O(e^{-k/8}\log_2 B)=o(1).
\]
Faixas que cruzam um dos pontos de corte podem ser cobertas por uma faixa de fator dois a partir desse ponto, além das interiores, sem mudar as estimativas. Isso prova o lema utilizado no [teste de duas parcelas primas](ParcelasNasDuasSomas.md). [Montgomery e Vaughan](https://doi.org/10.1112/S0025579300004708).
