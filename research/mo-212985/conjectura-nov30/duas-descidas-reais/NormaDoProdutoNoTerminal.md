# O produto dos discriminantes no corte primo

Seja \(P(n)\) a soma dos primos até \(n\), e seja \(T(n)=n(n+1)/2\). Escreva \(S=P(p)\), \(U=P(B)\), \(X=8S+1\), \(V=X+8U\). Uma diagonal genuína das duas somas satisfaz \(S=T(B)-U\), logo \(V=(2B+1)^2\). Um encontro triplo exige também que \(X\) seja quadrado.

Os discriminantes do prefixo anterior são \(A=X-8p\) e \(D=V-8p\). Além de exigir que \(8p\) seja norma nos campos de \(A\) e \(D\), **um encontro triplo exige a solubilidade racional de**
\[
 R^2-AD H^2=8pM Z^2,\qquad M=X+V-8p.                       \tag{1}
\]
A identidade \(XV-AD=8pM\) dá a solução \((R,H,Z)=(\sqrt{XV},1,1)\) num encontro. Em \(28\), os dados são \((p,B,S,U)=(11,9,28,17)\), \((A,D,M)=(137,273,498)\) e \(R=285\). A norma no campo de \(AD\) usa os dois discriminantes e a parcela prima terminal. Sua exigência distingue condições que passam simultaneamente nos dois campos separados. [Normas individuais do prefixo anterior](../classe-biquadratica/ClassesBiquadraticas.md)

## Restrições nos primos de \(M\) e \(D\)

Numa diagonal genuína, seja \(\ell\) um primo ímpar com \(\ell\nmid pV\) e \((X/\ell)=-1\). Qualquer uma das seguintes condições exclui um encontro triplo nessa diagonal, em qualquer altura.

- \(v_\ell(M)\) é ímpar. Então \(AD\equiv XV\bmod\ell\) é uma unidade não quadrada e \(8pM\) tem valoração ímpar. A norma de um elemento no campo quadrático local não ramificado tem valoração par. Neste lugar, as duas normas separadas de \(8p\) são solúveis: \(A,D,8p\) são unidades e a norma de unidades é sobrejetiva, também no caso decomposto.
- \(v_\ell(D)\) é ímpar. Então \(8p\equiv V\bmod\ell\), \(A\equiv X-V\bmod\ell\). Se ainda \(\ell\nmid A\), o lado direito de (1), sem o quadrado \(Z^2\), é uma unidade congruente a \(VX\). No lado esquerdo as ordens de \(R^2\) e \(AD H^2\) têm paridades distintas. Como a ordem da norma é par, o termo \(R^2\) teria ordem menor e a unidade da norma seria quadrada. As duas normas separadas passam nesse lugar porque \(8p\) é uma unidade quadrada.

Por exemplo, as condições \(B\equiv8\), \(p\equiv17\), \(P(B)\equiv19\pmod{25}\) garantem \(AD\equiv3\pmod5\) e \(M\equiv15\pmod{25}\) em qualquer diagonal genuína. Em \(B=83\,961\,758\), \(p=357\,198\,967\), temos \(S=3\,325\,997\,869\,054\,417\) e \(U=198\,790\,576\,151\,744\). **As duas cônicas individuais têm pontos racionais globais**, dados pelas coordenadas \((R,H,Z)\)
\[
\begin{array}{c|r r r}
\text{coeficiente}&R&H&Z\\ \hline
A&-3045254562641&13435&-39554439\\
D&167923517&1&1.
\end{array}
\]
Ambos têm norma homogênea \(8p Z^2\). Já (1) falha em \(\mathbb Q_5\). As duas normas individuais também têm soluções integrais locais para a norma \(2p\) na ordem maximal. Nos lugares sobre 2 e \(p\) os campos se decompõem, logo se podem escolher as duas imagens \(1,2p\). Nos lugares que não dividem \(2p\), uma solução racional de norma unidade já é integral no caso de campo, e se podem escolher novamente \(1,2p\) no caso decomposto.

Ponha \(J=M/2=(X+D)/2\). Há um teste que garante dois testemunhos sem fatorar os discriminantes. Como \(X,D\equiv1\pmod8\), \(J\equiv1\pmod4\), \(2J\equiv D\pmod X\) e \(D\equiv8(U-p)\pmod X\), a reciprocidade dá a igualdade de símbolos de Jacobi
\[
 \left(\frac{X}{D}\right)=\left(\frac{X}{J}\right)=\left(\frac{U-p}{X}\right).
\]
Se o símbolo vale \(-1\) e \(\gcd(D,pU)=\gcd(J,pV)=1\), então há um primo de valoração ímpar em \(D\) e outro em \(J\), ambos com \((X/\ell)=-1\). Eles são distintos porque \(\gcd(D,J)=\gcd(D,X)=1\). No primeiro, \(D\equiv0\) e \(A\equiv -8U\not\equiv0\pmod\ell\), logo vale o segundo critério acima. No outro vale o primeiro critério. A condição sem fatoração certifica os cortes \(B=164637,4031808,77569266495,499848655087\).

Na lista das 13 diagonais genuínas arquivadas, as 12 diferentes de 28 falham em (1). Na ordem de \(B\), os testemunhos ímpares são \(17,13,5,5,561199,5,3,37,5,37,7,37\). A mesma equação exclui separadamente os 19 cruzamentos falsos que partem de \(T(t)=T(B)-P(B)\) e os nove que partem de \(T(t)=P(p)\). Nos três casos o verificador lê os prefixos arquivados. Para cada \(\ell\), se \(AD=\ell^i u\) e \(8pM=\ell^j v\) com \(u,v\) unidades, o teste usado é \(\big( (-1)^{ij}u^j v^i/\ell\big)=-1\). Com \(i\) par, o único impedimento é \(j\) ímpar no campo não ramificado. Com \(i\) ímpar, retire a norma da potência \(j\) do uniformizador \(\sqrt{\ell u}\). A unidade restante tem classe \(v/(-u)^j\), que deve reduzir a um quadrado, pois conjugação é trivial no corpo residual do campo ramificado. [Diagonais](../../auditoria_normas_a154587.json) · [Cruzamentos inferiores](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Cruzamentos superiores](../../upper-level-audit/results.json)

## Uma cobertura marcada com os dois prefixos no interior do bloco

Para qualquer escolha de dois primos distintos \(v_1,v_2\) diferentes de \(p\), ponha \(W_i=P(v_i)\) e
\[
 F_i=(8W_i+1)(8(W_i+U)+1),\qquad c_i=F_i-XV .
\]
O encontro triplo fornece \(R=\sqrt{XV}\) e \(H=Z_1=Z_2=1\) na cobertura
\[
 \mathcal C:\quad R^2+c_1H^2=F_1Z_1^2,\qquad
 R^2+c_2H^2=F_2Z_2^2 .                                      \tag{2}
\]
O caso \(v_1\) imediatamente anterior a \(p\), na primeira equação, recupera (1). Com \(d=\operatorname{sf}(F_1F_2)\), a cobertura (2) pertence à classe de 2-descida \((d,F_2,F_1)\) da curva
\[
 E_d:\quad y^2=x(x+dc_1)(x+dc_2).
\]
Para ver a identificação, ponha \(r=R/H\) e \(z_i=Z_i/H\). A abscissa correspondente é \(x=dr^2\), com \(x+dc_i=dF_i z_i^2\). Como \(dF_1\) tem classe quadrada \(F_2\) e \(dF_2\) tem classe \(F_1\), estas são precisamente as três equações de Kummer, com a convenção habitual nos pontos de 2-torção. [Divisão por 2 em curvas com 2-torção racional](https://arxiv.org/abs/1702.02255)

O ponto de um triplo teria ordem infinita em toda escolha de \(v_1,v_2\). Sua abscissa \(x=dXV\) é ímpar, assim como \(x+dc_1\) e \(x+dc_2\). Como os coeficientes \(a=dc_1,b=dc_2\) são pares, a fórmula
\[
 x(2Q)=\frac{(x(Q)^2-ab)^2}{4x(Q)(x(Q)+a)(x(Q)+b)}
\]
dá \(v_2(x(2Q))=-2\). A partir de uma abscissa de valoração negativa, cada nova duplicação subtrai 2 nessa valoração. Em 28, por exemplo, os prefixos em 7 e 13 dão \(F_1=37401,F_2=152985\), com \((R,H,Z_1,Z_2)=(285,1,1,1)\).

**Em \(B=423\), os dois prefixos \(v_1=887\) e \(v_2=953\) no bloco \((B,p)\) dão uma cobertura solúvel em todos os completamentos e insolúvel sobre \(\mathbb Q\).** A peneira até \(p=983\) dá \(S=74\,139\), \(U=15\,537\), \(W_1=62\,797\) e \(W_2=70\,241\). As massas verificam \(S+U=T(B)\) e produzem
\[
\begin{array}{r|r r}
 i&F_i&c_i\\ \hline
 1&314826101721&-110678502496\\
 2&385609728025&-39894876192.
\end{array}
\]
Em cada um dos 19 primos que dividem \(2F_1F_2c_1c_2(c_2-c_1)\), a tabela do verificador dá \(r\) inteiro para o qual os dois quocientes \((r^2+c_i)/F_i\) são quadrados locais não nulos. Por exemplo, \(r=1\) serve em 2, \(r=7\) em 3 e \(r=39\) em 5. Sobre \(\mathbb R\) tome \(r=10^6\). Fora desse conjunto, a redução de (2) é lisa pelo jacobiano das duas quádricas. Sobre o fecho algébrico, os dois radicandos em \(r\) têm raízes simples e disjuntas. A extensão do corpo de funções de \(\mathbb P^1\) é biquadrática, com quatro pontos de ramificação de índice 2. Riemann–Hurwitz dá gênero um, e a cota de Hasse seguida de Hensel dá o ponto local.

Aqui \(d=539555588710247975249\). O PARI devolve \([0,0,2,[]]\) no comando `ellrank`, com limite superior incondicional zero. Escreva \(a=dc_1<b=dc_2<0\). Os pontos de 2-torção de abscissas \(0,-b\) têm alguma coordenada de Kummer negativa, e em \(-a\) a primeira coordenada \(-a\) tem valoração 5 em 2. Assim nenhum dos três é divisível por 2. A classe marcada tem as três coordenadas positivas, primeira coordenada de valoração par em 2 e \(d\) não quadrado. Ela difere das três classes de 2-torção e da classe da identidade. Toda torção de ordem ímpar é divisível por 2, então posto zero exclui a classe da imagem de Mordell–Weil. Portanto (2) representa uma classe não nula em \(\Sha(E_d)[2]\). [Manual de PARI, função `ellrank`](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank)

Para reproduzir os certificados locais e a cota de posto, execute a partir desta pasta, indicando o caminho do executável de PARI/GP. [Verificador](check_terminal_product.py)

~~~sh
python -B check_terminal_product.py --gp /caminho/para/gp
~~~

As obstruções acima usam apenas os cortes arquivados e as famílias locais descritas. A existência de um primo testemunha ou de um par de prefixos que dê uma obstrução global em toda nova diagonal continua em aberto.
