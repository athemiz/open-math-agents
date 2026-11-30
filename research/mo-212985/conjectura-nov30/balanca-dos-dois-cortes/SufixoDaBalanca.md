# A parcela terminal vista de um sufixo não primo

Escreva \(T(t)=t(t+1)/2\), \(P(z)=\sum_{\ell\le z,\ \ell\text{ primo}}\ell\) e \(C(z)=T(z)-P(z)\). Suponha \(Y=T(t)=C(B)\) e seja \(p>t\) o primeiro primo com \(P(p)\ge Y\). O balanço inferior e a definição do candidato terminal dão
\[
 P(t)=\sum_{\substack{t<n\le B\\n\text{ não primo}}}n,\qquad
 m:=Y-P(p-1)=C(t)-\bigl(P(p-1)-P(t)\bigr).
\]
O segundo balanço é exato quando \(m=p\): os primos em \((t,p]\) têm soma \(C(t)\). Assim o termo \(m\) fica isolado ao carregar os primos de \((t,p)\) na massa dos não primos até \(t\).

## Fatores visíveis num sufixo curto

Ponha \(c=P(p-1)-P(t)\) e escolha o menor \(s\ge0\) com \(C(s)\ge c\), incluindo \(C(0)=0\). Escreva
\[
 \eta=C(s)-c,\qquad u=t-s,\qquad J=t+s+1,\qquad R=P(t)-P(s).
\]
Temos \(0\le c<C(t)\), portanto \(s\le t\). Para \(s>0\) a minimalidade dá \(0\le\eta<s\); para \(s=0\) temos \(c=\eta=0\). A parcela restante é
\[
 m=C(t)-C(s)+\eta=\frac{uJ}{2}+\eta-R.                 \tag{1}
\]
**Se \(p>2t+1\), um triplo exige \(u>0\) e**
\[
                \gcd(uJ/2,\eta-R)=1.                 \tag{2}
\]
Se \(u=0\), \(m=\eta<t<p\). Se \(u>0\), cada divisor primo de \(uJ/2\) é no máximo \(2t+1<p\). Uma divisão comum em (2) também divide \(m\) pela identidade (1), descartando \(m=p\). Em particular, os fatores ímpares de \(t,t+1\) entram por
\[
 \gcd_{\rm ímpar}(t,u-1,\eta-R)=
 \gcd_{\rm ímpar}(t+1,u+1,\eta-R)=1
\]
num triplo: \(J=2t+1-u\), de modo que cada divisor ímpar indicado divide \(J\). Aqui \(\gcd_{\rm ímpar}\) denota a parte ímpar do máximo divisor comum.

Há uma segunda fatoração quando o momento centrado dos primos de \((s,t]\) é zero. Escreva \(k=\pi(t)-\pi(s)\). Se \(2R=kJ\), então
\[
                          m=\frac{(u-k)J}{2}+\eta.    \tag{3}
\]
A hipótese vale sempre que a palavra de primalidade em \((s,t]\) é simétrica pela reflexão \(n\mapsto J-n\), inclusive quando contém primos. Para \(p>5B\), **essa simetria juntamente com o alinhamento \(\eta=0\) exclui o triplo**. De fato \(m=p\) exigiria mais de cinco não primos no sufixo, pois cada um é no máximo \(t\le B\). Assim \(u-k>5\) e \(J\ge t+1\); pelo menos um fator é par, e ambos continuam maiores que 1 após dividir o fator par por 2. Para \(\eta>0\), basta um divisor comum \(d>1\) de \((u-k)J/2\) e \(\eta\) para excluir \(m=p\). O ramo prime-free com \(\eta=0\) recupera a impossibilidade anterior de \(P(p-1)=T(s)\); a reflexão com primos presentes e os fatores para \(\eta>0\) ampliam esse teste. [Descida pelo primo precedente](../../conjectura-nov29/reflexao-dos-primos/DescidaPorInversas.md)

Essas condições usam um alinhamento com o prefixo deslocado \(P(p-1)-P(t)\) e a palavra de primalidade local. O fato de \(Y=C(B)\) não impõe \(\eta=0\), nem força uma divisão em (2). Tampouco o crivo linear comum nos três cortes cria uma nova equação: suas parcelas em \(t\) cancelam ao somar os dois balanços de massas.

### Comprimento efetivo e controles

Na faixa \(L=\log B>31.4\), as cotas dos prefixos genuínos dão \(t>.98B\) e \(p<1.05B\sqrt L\). Temos \(m\le p\). Se \(s\le t/2\), somente os pares em \((t/2,t]\) já contribuiriam mais que \(t^2/16>p\) para \(C(t)-C(s)\), impossível. Aqui \(t>1000\sqrt L\) segue de \(t>.98e^L\), usando \(e^L>L^4/24\). Então os \(\lfloor u/2\rfloor\) pares do sufixo são não primos e excedem \(t/2\), dando \(u<4p/t+1<4.3\sqrt L+1\). Daí \(s>.99t\), e repetir a mesma estimativa com cada par maior que \(.99t\) dá
\[
                              u<2.2\sqrt L+1.
\]
O teste pode depender de um trecho tão curto sem supor qualquer repetição de partes livres de quadrados. [Cotas para os cortes](../divisores-nos-centros/DoisDivisoresNaTravessia.md)

- Em \(B=34\), \(t=29,p=59,s=27\). Temos \(u=2\), \(R=29\), \(\eta=26\), e \(3\mid t+1,u+1,\eta-R\). A identidade dá o fator 3 do candidato 54.
- Em \(B=2432340\), \(t=2345107,s=t-3\), o sufixo não contém primos e \(\eta=883245\). A soma dos três termos é \(3(t-1)\), e \(3\mid\eta\), logo o fator 3 também aparece no candidato.
- No maior corte arquivado, \(B=19124668901030\), \(t=18804014192964,s=t-3\). Novamente o sufixo é inteiramente não primo e \(3\mid\eta=10837077424314\). O fator 3 vem de (3), sem calcular uma nova soma prima em altura grande.
- Em \(28\), \(s=0,\eta=0\), mas os primos \(2,3,5,7\) em \((0,7]\) não são simétricos em torno de 4. A condição (2) vale, pois \(\gcd(28,17)=1\).

## A igualdade inferior não admite agrupamento sem divisões

Outro limite vem das próprias parcelas do balanço inferior. Ponha \(h=B-t\), seja \(N\) o número de não primos em \((t,B]\) e \(O\) o número de ímpares entre eles. Em um transporte inteiro, cada linha rotulada por um primo \(\ell\le t\) distribui massa total \(\ell\) entre colunas rotuladas pelos \(N\) não primos; cada coluna rotulada por \(n\) recebe massa total \(n\). A igualdade inferior garante que algum transporte não negativo inteiro existe, por alocação sucessiva de massas. Seja \(D\) seu número de entradas positivas menos \(\pi(t)\), isto é, a soma sobre as linhas de seu número de destinos menos um. Então
\[
                     2D\ \ge\ 2N+O-\pi(t)-1.        \tag{4}
\]
Cada destino é maior que qualquer fonte, logo requer ao menos duas entradas. Um destino ímpar com exatamente duas entradas requer uma entrada par. Cada linha prima ímpar tem ao menos uma entrada ímpar e, por conseguinte, no máximo seu número de destinos menos um de entradas pares. A linha de 2 permite no máximo uma entrada par adicional no total. Segue que ao máximo \(D+1\) dos \(O\) destinos ímpares podem ter só duas entradas. O número total de entradas positivas é pelo menos \(2N+O-(D+1)\), que dá (4).

Efetivamente, na mesma faixa \(L>31.4\), **todo transporte tem \(D>0.18h\)**. Com \(r=\pi(B)-\pi(t)\), temos \(N=h-r\) e \(O\ge(h-1)/2-r\). As cotas inferiores de Axler e \(h(B+t+1)=2P(B)\) dão \(h>B(1+1/(2L))/(2L)\). Pela cota superior de Dusart,
\[
 \pi(B)\le \frac B{L-1.1}
       < \frac{4L^2}{(L-1.1)(2L+1)}h < 2.05h .
\]
A última comparação equivale a \(0.1L^2-2.46L-2.255>0\). A cota inferior de Dusart e \(\log t\le L\) dão também
\[
 r\le \frac h{L-1}+\frac{0.1 B}{(L-1)(L-1.1)}
     <\frac{1}{L-1}\left(1+\frac{0.2L}{L-1.1}\right)h<0.04h .
\]
O último coeficiente decresce e já é abaixo de \(0.04\) em \(L=31.4\). Como \(\pi(t)=\pi(B)-r\), a direita de (4) excede \(0.37h-1.5\). Temos \(h>150\) pela cota inferior acima, dando o valor anunciado. Assintoticamente \(h\sim B/(2\log B)\), \(r=o(h)\), \(O\sim h/2\) e \(\pi(t)\sim2h\), portanto \(D\ge(1/4+o(1))h\). [Axler, Teorema 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf) · [Dusart, (6.6)](https://arxiv.org/pdf/1002.0442#page=9)

Em \(B=989,t=911\), os dois lados genuínos do balanço são \(64615\), com \(N=68,\ O=29,\ \pi(t)=156\). Pela cota (4), qualquer transporte já precisa de pelo menos quatro incidências adicionais. Em \(28\), ao contrário, é possível \(3+5=8\), \(2+7=9\); para o balanço superior, \(1+4+6=11\). Isso refuta a passagem da igualdade de massas para um agrupamento sem divisões, mas não exclui uma nova tripla que necessite das divisões. [Catálogo genuíno](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Verificador](check_terminal_suffix.py)
