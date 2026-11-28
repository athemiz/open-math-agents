# Classes quadráticas distintas em blocos polinomiais de primos

Escreva \(T(x)=x(x+1)/2\), \(P(x)=\sum_{p\le x}p\) e \(C(x)=T(x)-P(x)\) para \(x\) inteiro na última definição. Seja
\[
B(x)=\min\{b\in\mathbf N:C(b)\ge P(x)\},\qquad
D_1(x)=8P(x)+1,\quad D_2(x)=8(P(x)+P(B(x)))+1.
\]
Todas as classes aqui são as partes livres de quadrados positivas. O bloco inclui o primo inicial e os \(K\) primos seguintes.

Para qualquer \(0<\delta<1/5\), existe \(c=c(\delta)>0\) tal que, salvo \(O_\delta(X^{1-c}/\log X)\) primos iniciais \(p\in[X,2X]\), o bloco \(p=p_0,p_1,\ldots,p_K\), com \(K=\lfloor X^\delta\rfloor\), satisfaz as duas conclusões seguintes.

- Todos os \(D_1(p_i)\) têm classes distintas.
- Na grade \(F_{i,j}=8(P(p_i)+P(B(p_j)))+1\), as classes encontradas em duas linhas superiores distintas são disjuntas. Os cortes inferiores \(j\) podem variar livremente em cada linha.

A primeira afirmação isolada vale para qualquer \(0<\delta<1/4\). As constantes são independentes das classes. Para o tratamento das repetições dentro da mesma linha, veja a nota separada [NearbyMixedCutoffs.md](NearbyMixedCutoffs.md).

## A estimativa de intervalos curtos que será usada

Ponha \(L=\log X\). Para \(1/6<\theta<1\) fixo e \(\tau=X^{1-\theta}\) vezes qualquer potência fixa de \(L\), há um \(\mu=\mu(\theta)<1\) tal que, para qualquer \(A>0\) fixo,
\[
 \left|\left\{x\in[X,2X]:
        |\psi(x+x/\tau)-\psi(x)-x/\tau|>
                  (x/\tau)L^{-A}\right\}\right|
      \ll_{\theta,A} X^\mu. \tag{1}
\]
Pode-se multiplicar o limiar por uma constante positiva fixa. Na prova por Gafni–Tao, trunque a fórmula explícita em \(T\asymp \tau L^{A+5}\). A parcela perto de \(\operatorname{Re}\rho=1\), em uma faixa fixa de largura \(\eta_0>0\), é uniformemente menor que \((X/\tau)L^{-A-1}\) pelo Lema 2.1. Na faixa restante, use o Lema 2.3 e a densidade de Ingham–Huxley com \(A(\sigma)\le12/5\) para \(1/2\le\sigma<1\). Após dividir o segundo momento por \((X/\tau)^2\), o expoente para uma tira com base \(\sigma_-\) e topo \(\sigma_+\le1-\eta_0\) é
\[
 -\bigl[2-(1-\theta)12/5\bigr](1-\sigma_-)
       +2(\sigma_+-\sigma_-)+o(1).
\]
É negativo em um número fixo de tiras suficientemente finas. Para o trecho \(\sigma_+\le1/2\), basta o número total de zeros até \(T\), que dá expoente no máximo \(-\theta+o(1)\). O truncamento maior mantém \(T=X^{1-\theta+o(1)}\) e o custo de Markov para o limiar logarítmico é somente uma potência de \(L\). O argumento, portanto, dá (1) diretamente com limiar decrescente. Vale igualmente em qualquer faixa \([c_1X,c_2X]\) com constantes positivas fixas. [Gafni–Tao, fórmula (2.4), Lemas 2.1 e 2.3 e §3 para a densidade de Ingham–Huxley](https://arxiv.org/html/2505.24017v1)

Uma malha multiplicativa com passo \(x/\tau\) tem \(O(X^\mu L^{A+3}/(X/\tau))\) células irregulares para este limiar. Com efeito, se há uma violação no início de uma célula, deslocá-lo por \(O((x/\tau)L^{-A-3})\) conserva ao menos metade da violação. Cada termo na soma de Mangoldt é \(O(L)\), e apenas as duas pontas mudam. As pequenas vizinhanças das pontas esquerdas de células distintas são disjuntas. Aplica-se então (1) ao limiar pela metade. As perdas logarítmicas serão incluídas em \(X^\varepsilon\).

## Controle das razões nas duas escalas

Fixe \(\theta\) como acima e escreva \(Y=X^\theta\). Use uma malha principal de razão \(1+X^{\theta-1}\) numa faixa ligeiramente maior que \([X,2X]\). Cada célula tem largura \(\asymp Y\). Trate como irregulares as células em que (1) falha para \(A=12\). Uma célula regular de início \(x\) e largura \(w\) tem
\[
  P(x+w)-P(x)=\frac{xw}{\log x}\bigl(1+O(L^{-4})\bigr).
\]
De fato, retirar as potências primas da soma de Mangoldt custa \(O((1+w/\sqrt X)L^2)\), pela separação das potências de cada expoente. Os pesos \(t/\log t\) variam relativamente por \(O(Y/X)\) na célula.

Para a segunda família, use ainda na faixa \(B(x)\asymp X/\sqrt L\) uma malha inferior com razão \(1+X^{\theta-1}L^{-10}\). Uma célula inferior tem largura \(\asymp Y/(\sqrt L L^{10})\). A estimativa (1) aplica-se nessa escala, pois o parâmetro correspondente difere de \((X/\sqrt L)^{1-\theta}\) por uma potência fixa de \(L\). O número de células inferiores irregulares é \(O(X^{\mu-\theta+\varepsilon})\). Marque também uma célula principal regular quando sua imagem \([B(x),B(x+w)]\) toca uma célula inferior irregular. Cada imagem de célula principal regular tem comprimento \(\asymp Y/\sqrt L\), pela estimativa para \(\Delta P\), pelos erros de corte \(0\le C(B)-P(x)<B\) e pelo fato de pelo menos metade dos inteiros grandes em qualquer intervalo serem não primos, a um erro de um termo. Como \(B\) é não decrescente, os interiores dessas imagens são disjuntos. Uma célula inferior irregular toca \(O(1)\) imagens de células principais regulares. Assim o número de marcações permanece \(O(X^{\mu-\theta+\varepsilon})\).

Use as razões reais
\[
 a_1(x)=\frac{x}{v_1(x)},\qquad v_1(x)=\sqrt{2P(x)+\tfrac14},\qquad
 a_2(x)=\frac{x}{B(x)}.
\]
Para \(x,x'\) na faixa, a variação de \(P\) é \(O(X(|x'-x|+1))\). Logo a variação de \(v_1,B\) é \(O((|x'-x|+1)\sqrt L)\), usando os pares compostos para o limite de \(B\). Em particular, cada razão oscila \(O(YL^{3/2}/X)\) dentro de uma célula principal.

Em uma célula principal regular para a respectiva razão, a razão avança pela quantidade
\[
 \frac{a_i(x+w)-a_i(x)}{a_i(x)}
     =\frac wx\left(\frac{1}{2\log x}+O(L^{-2})\right). \tag{2}
\]
Para \(a_1\), o fator comparado com 1 é \(x^2/(v_1(x)^2\log x)\). A expansão de \(P(x)\) em dois termos dá \(1-1/(2\log x)+O(L^{-2})\) para esse fator.

Para \(a_2\), escreva \(B=B(x)\) e \(B'=B(x+w)\). Na malha inferior, somar as células inteiras e limitar trivialmente as duas pontas dá
\[
 C(B')-C(B)=B(B'-B)\left(1-\frac1{\log B}+O(L^{-4})\right).
\]
O erro nas duas pontas é absorvido porque sua largura é \(O(L^{-10})\) da largura da imagem. Os excessos dos cortes mudam \(P(x+w)-P(x)\) por \(O(B)\), que é menor que o erro de precisão logarítmica para larguras polinomiais. O fator comparado com 1 é, portanto, \(x^2/[B^2\log x(1-1/\log B)]\). A identidade do corte e o desenvolvimento de \(P(B)\) dão \(B^2(1-1/\log B)=2P(x)(1+O(L^{-2}))\), e o mesmo desenvolvimento de \(P(x)\) dá (2). Essa expansão cumulativa de dois termos segue do teorema dos números primos com erro e de somação parcial. [Bellotti, estimativa para \(\pi(x)-\operatorname{li}(x)\)](https://arxiv.org/pdf/2306.10680#page=3)

## Escolha de células conservadas

Além das células marcadas acima, marque a predecessora de cada uma. Isso assegura que a sucessora de qualquer célula conservada seja regular para a contagem de primos. Execute o procedimento seguinte separadamente para cada razão. Na sua escala, (2) dá \(s=c_0Y/(XL^2)>0\) como limite inferior para cada incremento regular. Todos os incrementos têm módulo no máximo \(Ms\), para \(M\) limitado por uma potência de \(L\). Percorra as células da esquerda para a direita e acumule uma dívida de \(2\lceil M\rceil+1\) por célula marcada. Remova toda marcada. Quando a dívida é positiva, remova uma célula não marcada e pague uma unidade. Conserve as restantes.

O número total de células removidas é \(O(X^{\mu-\theta+\varepsilon})\), aumentando \(\varepsilon\) para absorver as potências de \(L\). Em qualquer trecho inteiro removido entre células conservadas, o pagamento está completo. Se esse trecho contém \(B_*\) marcações e \(G_*\) pagamentos, então \(G_*=(2\lceil M\rceil+1)B_*\). O avanço líquido é pelo menos \((G_*-M B_*)s\ge (G_*+B_*)s/2\). Incluindo os incrementos das células conservadas, entre seus inícios a razão avança pelo menos \(s/2\) por posição da malha. Para qualquer valor real prescrito \(r\), os primos conservados com
\[
                   |a_i(p)-r|\ll YL^b/X \tag{3}
\]
ocupam \(O(L^{b'})\) células e são \(O(YL^{b'})\) inteiros, para constantes fixas \(b,b'\). Para ver isso, aumente a tolerância em (3) pelo limite de oscilação dentro da célula e conte os inícios conservados na faixa resultante, usando o avanço por posição. A remoção custa \(O(X^{\mu+\varepsilon})\) inteiros.

## Contagem dos blocos com repetição

Escolha \(\theta>\max(\delta,1/6)\). A sucessora regular de uma célula conservada contém \(\gg Y/L\gg X^\delta\) primos. Logo, para qualquer primo inicial \(p\) na célula conservada, todos os \(p_i\) com \(0\le i\le K\) ficam a distância \(O(Y)\). Isso também vale na borda superior de \([X,2X]\) pela extensão da malha principal.

Para uma dupla \(p_i<p_{i'}\) no bloco, ponha \(k=i'-i\). Na primeira família temos
\[
v_1(p_{i'})-v_1(p_i)=k a_1(p)+O(kYL^{3/2}/X). \tag{4}
\]
Com efeito, \(\Delta P=kp+O(kY)\), e a soma das duas raízes é \(2v_1(p)+O(Y\sqrt L)\). Isso dá (4) após racionalizar a diferença.

Para a grade, escreva \(v_{i,j}=\sqrt{F_{i,j}}/2\) e \(m=\pi(B(p_{j'}))-\pi(B(p_j))\), que pode ter qualquer sinal. Os cortes inferiores variam em \(O(K\sqrt L+1)\) em todo o bloco. Isso se deduz comparando \(\Delta C=\Delta P+O(B)\) com a contribuição dos pares compostos e usando \(\Delta P=O(KX)\). Logo \(|m|\ll K\sqrt L\) e
\(\Delta(P(B))=mB(p)+O(|m|K\sqrt L)\) entre os dois cortes, também para \(m<0\). Além disso \(v_{0,0}=B(p)+O(1)\) pelo erro do corte, e variar os dois prefixos muda \(F_{i,j}\) por \(O(KX)\). Assim, uniformemente em toda a grade, \(v_{i,j}=B(p)+O(K\sqrt L+1)\). Racionalizando a diferença de raízes obtemos
\[
     v_{i',j'}-v_{i,j}
         = k a_2(p)+m+O(KY L^{3/2}/X). \tag{5}
\]
De fato, o erro da soma superior contribui \(O(kY/B)\), o da soma inferior \(O(|m|K\sqrt L/B)\) e o do denominador \(O((k p/B+|m|)(K\sqrt L+1)/B)\). Como \(K\le Y\), todos cabem no erro em (5).

Quando os dois discriminantes têm a mesma classe, escreva-os como \(du^2,du'^2\). Os inteiros \(u,u'\) são ímpares, pois os discriminantes são \(1\bmod8\). O quadrado da diferença das raízes divididas por \(2\) é então \(N=d((u'-u)/2)^2\), inteiro. Na primeira família é positivo e \(N\ll k^2L\). Em (4), portanto, (3) vale com \(r=\sqrt N/k\). Somando \(N\) e \(k\), há \(O(K^3 L)\) valores para testar.

Na grade pode ocorrer \(N=0\) e pode haver qualquer sinal da diferença. Temos \(0\le N\ll K^2 L\) e, para cada \(k\), há \(O(K^3 L^{3/2})\) escolhas de \(m,N\) e sinal. Por (5), o valor prescrito é \(r=(\pm\sqrt N-m)/k\) com tolerância \(O((K/k)YL^{3/2}/X)\). O avanço da razão por célula conservada limita o custo de cada um desses valores a \(O((K/k)YL^b)\) inícios, para um \(b\) fixo. Somando em \(k\), obtém-se \(O(YK^4L^{b'}\log(2K))\) inícios. A união das exceções, incluindo a remoção das células, tem assim
\[
 O(X^{\mu+\varepsilon}+X^{\theta+\varepsilon}K^3)
 \quad\text{ou}\quad
 O(X^{\mu+\varepsilon}+X^{\theta+\varepsilon}K^4)
\]
inícios inteiros, respectivamente. Para a conclusão conjunta tome a união. Pode-se escolher \(\theta+4\delta<1\) quando \(\delta<1/5\), ou \(\theta+3\delta<1\) quando \(\delta<1/4\) para a primeira família. Por (1), \(\mu<1\). Dividir pelo número de primos da faixa dá uma proporção excepcional \(O(X^{-c})\) para qualquer \(0<c<\min(1-\mu,1-\theta-r\delta)\), com \(r=3\) ou \(4\) conforme a afirmação.

Em particular a grade inclui \(8(P(q)+P(B(p)))+1\) e \(8(P(p)+P(B(p)))+1\) quando o bloco contém o par de primos consecutivos \(q,p\). Tomar \(q\) como início e depois passar de \(q\) a \(p\) conserva a mesma cota para a quantidade de exceções, pois esse mapa é injetivo e muda em no máximo dois os termos na fronteira da oitava.

## Classes até uma altura polinomial

Para \(D\le X^\alpha\), considere apenas repetições de classes \(d\le D\). O número de inteiros \(N\le C k^2L\) possíveis com parte livre de quadrados até \(D\) é
\[
       O\!\left(\sum_{d\le D} k\sqrt{L/d}\right)
           =O(k\sqrt{LD}).
\]
A contribuição conservada para os inícios excepcionais desce assim para \(O(X^{\theta+\varepsilon} K^2\sqrt D)\) na primeira família. Na grade, para cada \(k\), conte \(O(K\sqrt{LD})\) escolhas não nulas de \(N\) e acrescente \(N=0\). Contar \(m\) e usar a tolerância com o fator \(K/k\) dá \(O(X^{\theta+\varepsilon}K^3\sqrt D)\) inícios. Entre os demais inícios primos de uma mesma classe, dois devem estar separados por pelo menos \(K\) posições na lista dos primos. Na segunda família, use as entradas diagonais \(F_{i,i}=D_2(p_i)\) para essa contagem. Somando sobre \(d\le D\), são no máximo \(O(D(1+X/(KL)))\) inícios. Também somamos \(O(X^{\mu+\varepsilon})\) pelas remoções.

Escolha \(\delta>\alpha\) e \(\theta>\max(\delta,1/6)\). Daí a quantidade de \(p\) com classe até \(X^\alpha\) tem uma economia de potência relativamente a \(X/\log X\) quando \(\theta+2\delta+\alpha/2<1\) na primeira família ou \(\theta+3\delta+\alpha/2<1\) na segunda. Isso permite todo \(\alpha<2/7\) na primeira e todo \(\alpha<2/9\) na segunda. Estas contagens permitem um acerto isolado.
