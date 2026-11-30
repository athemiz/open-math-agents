# A lacuna em torno de um múltiplo do bloco primo que começa em 28

Escreva \(P(z)=\sum_{\ell\le z,\ \ell\text{ primo}}\ell\), \(T(z)=z(z+1)/2\), \(C(z)=T(z)-P(z)\). Em um possível encontro \(Y=P(p)=C(B)=T(t)\) acima da cobertura finita, ponha
\[
        U=P(B),\quad A=U-17,\quad M=Y-28,\quad L=\log B>31.4.
\]
Os valores de referência são genuínos no encontro conhecido, pois \(P(7)=17,\ P(11)=T(7)=C(9)=28\). Para cada inteiro \(k\ge1\), defina \(s=M-kA\). 

**Se \(|s|\le k\), então \(k\ge607\) e**
\[
                         s\in\{0,\ 108,\ 125-k\}.
\]
Assim, um único encontro posterior não pode ter sequer o resto \(1\) ou \(-1\) entre os dois blocos. Mais geralmente, se \(|s|<k-125\), os únicos valores permitidos são 0 e 108. Os testes valem também quando partimos de \(Y=C(B)=T(t)\) sem exigir a soma superior de primos.

## Descida com o resto variável

Para \(h=B-t,\ J=B+t+1\) temos \(hJ=2U\), \((J-h)^2=8Y+1\). Ponha \(n=4k+2\). Segue
\[
                h^2+J^2-nhJ=293-34n+8s.
\]
A troca \((u,v)\mapsto(u,nu-v)\) e a permutação das coordenadas preservam a equação. A troca também preserva a paridade das coordenadas, pois \(n\) é par. A relação \((T(B)-45-s)/(U-17)=k+1\) dá \(k\ge30\) na faixa indicada, pela estimativa de altura abaixo. O lado direito da equação é negativo, porque \(|s|\le k\). Para \(0<u\le v\), a outra raiz \(nu-v=(u^2-(293-34n+8s))/v\) é positiva. Enquanto \(nu-v<u\), trocamos \(v\) por esse inteiro e reordenamos. A menor coordenada diminui a cada passo. Quando as duas raízes restantes são pelo menos \(u\), escolha a menor delas para a segunda coordenada. Obtemos uma semente \((a,b)\), com \(1\le a<b\le na/2\) e paridades opostas. Assim
\[
   (n/2-1)ab\le 34n-293-8s\le34n-293+8k<36(n-2).
\]
Logo \(ab<72\). A equação da semente, sem aproximação, lê-se
\[
                s=\frac{34-ab}{2}k+\frac{(b-a)^2-225}{8}.             \tag{1}
\]
O segundo termo é um inteiro entre \(-28\) e 567, pois \(ab\le70\). Para \(k\ge600\), se \(ab\le30\), o primeiro termo é pelo menos \(2k\); se \(ab\ge38\), é no máximo \(-2k\). Sob \(|s|\le k\), restam os produtos pares \(32,34,36\). Para 32 a única semente de paridades opostas é \((1,32)\), que dá \(s=k+92\). Para 34, \((2,17)\) e \((1,34)\) dão \(0,108\). Para 36, \((1,36),(3,12),(4,9)\) dão \(125-k,-k-18,-k-25\). Obtém-se a lista anunciada.

As três possibilidades remanescentes também têm uma interpretação exata. São \(Y-28=k(U-17)\), \(Y-136=k(U-17)\) e \(Y-153=k(U-18)\), respectivamente. Os números \(28,136,153\) são \(T(7),T(16),T(17)\). Apenas o primeiro deles foi usado como encontro triplo na derivação.

Em Lean, o teorema \(\texttt{centered_window}\) parte dos \(h,J\) originais e verifica a descida e a lista de restos para \(k\ge600\). O intervalo de altura que decorre da soma dos primos e a verificação finita da transição são tratados separadamente abaixo. [Prova Lean](CenteredWindow.lean).

## Exclusão da transição \(30\le k<600\)

Seja \(Z=T(B)/U\). Usamos \(U>B^2/(2L)\) e \(\left|Z-(L-1/2-1/(4L))\right|<1.01/L^2\). [Dedução a partir das cotas de Axler](../diagonal-das-somas/PassosEmPostosDistintos.md#as-médias-dos-blocos-primos). Como \(|s|\le k\) e \(U>36\), a relação de altura dá \(k+1\le T(B)/(U-18)<2Z\). Além disso
\[
   |k+1-Z|=\left|\frac{17Z-45-s}{U-17}\right|<.01/L^2 .
\]
Para a última desigualdade basta usar \(Z<L,\ k<2L,\ U>e^{2L}/(2L)\); o quociente \(e^{2L}/L^4\) cresce para \(L>31.4\). Com \(w=k+3/2\), segue \(|L-w-1/(4L)|<1.02/L^2\), portanto \(L>w\), \(0<L-w<.284/w\), \(k\ge30\). No último passo também se pode usar diretamente \(k+1>Z-.01/L^2>L-.53\). Desenvolvendo a exponencial, obtemos
\[
     e^w(1+1/(4w)-2/w^2) < B < e^w(1+1/(4w)+2/w^2).
\]
Com efeito, trocar \(L\) por \(w\) no denominador custa menos que \(.071/w^3\); o resto quadrático na exponencial é menor que \(.05/w^2\).

O verificador percorre \(30\le k<600\), \(a<b,\ ab\le72,\ 2b\le na\), paridades opostas e \(|s|\le k\) pela equação (1). Há 1844 pares de parâmetro e semente. Cada semente inicia os dois raios \((a,b)\) e \((a,na-b)\), nos quais se itera \((u,v)\mapsto(v,nv-u)\). Essas são todas as soluções da órbita até permutação, pois cada par possui apenas a continuação e a volta nas duas involuções. A soma \(2B+1=u+v\) cresce estritamente ao longo de cada raio. As exponenciais nos limites são encerradas entre racionais por séries de Taylor com cauda geométrica e multiplicações com arredondamento inteiro para fora. Nenhum corte dos dois raios pertence à janela de altura. [Verificador](check_centered_window.py).

## Todos os restos fixos entre −481 e 481

Em toda altura acima da cobertura, se \(|s|\le481\), então **\(s=0\) ou \(s=108\)**, mesmo sem supor \(|s|\le k\). Para ver isso, permita \(|s|\le r=\max(481,k)\). A prova da janela de altura acima continua válida: para \(s\) na faixa fixa acrescentam-se no máximo \(481/(U-17)\) ao erro, e \(k+1<2Z\) segue de \(T(B)\gg481\) e \(U>36\) na faixa em aberto. Mais explicitamente, \((17Z+45+k+481)/(U-17)<.01/L^2\). Portanto \(k\ge30\). Para \(30\le k\le606\), vale \(293-34n+8r<0\) e basta usar na enumeração
\[
                ab\le\left\lfloor\frac{2(34n-293+8r)}{n-2}\right\rfloor .
\]
Há 7217 pares de parâmetro e semente. Nenhum dos respectivos cortes cai na janela. Para \(k\ge607\), já vale \(r=k\), e \(125-k<-481\). Juntando a cobertura finita dos três prefixos, todo outro resto fixo nesse intervalo está excluído para um novo encontro em qualquer altura. [Fronteira finita](../../conjectura-nov29/cruzamentos-triangulares-primos/Range2684.md).

Há ainda uma redução finita para **cada** inteiro fixo \(s\notin\{0,108\}\). Se \(|s|>k\), o próprio \(|s|\) limita \(k\). Nos demais casos, a classificação limita \(k\) por \(\max(599,|s|+125)\). Se \(U\le |s|+45\), então \(B<U\le |s|+45\) na faixa aberta. Caso contrário,
\[
                 Z=k+1+\frac{s+45-17(k+1)}U< k+2 ,
\]
e \(L<k+2.52\). Isso dá um limite efetivo de busca para cada resto fora das duas exceções, incluindo os que não foram enumerados aqui.

Se permitirmos também inteiros \(k\le0\), então \(M-kA\ge M>481\) acima da cobertura. Portanto o resultado para a faixa fixa inclui todos os inteiros \(k\).

O resto de menor valor absoluto pode ser grande em coincidências genuínas de duas das três sequências. Para \(C(83961758)=P(357198967)\), o inteiro mais próximo de \(M/A\) é 17 e o resto é \(-53441925524970\). Para \(C(19124668901030)=T(18804014192964)\), o mais próximo é 29 e o resto é \(446318214529630862026380\). Assim, obter um limite pequeno para o resto de todo encontro triplo exigiria explorar uma informação adicional às igualdades de cada exemplo. [Catálogo de somas primas e não primas](../../conjectura-nov29/intersecoes-distantes/certificate.json) · [Catálogo de somas triangulares e não primas](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json).

Nos três ramos, a massa inferior traduzida tem de possuir pelo menos quatro fatores primos distintos, dois deles crescentes com a altura. A contagem assintótica cobre também muitos restos que crescem com a altura. [Divisores nos três ramos](FatoresDosTresRamos.md) · [Contagem dos restos pequenos](ContagemPorDeterminantes.md).
