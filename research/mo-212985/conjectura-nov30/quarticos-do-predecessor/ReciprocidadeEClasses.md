# Reciprocidade quártica nos discriminantes do prefixo anterior

Seja \(Y=T(t)=C(B)>0\) um encontro inferior genuíno, \(U=P(B)\), \(h=B-t\), \(J=B+t+1\), \(x=2t+1=J-h\) e \(y=2B+1=J+h\). Seja \(p\) o primeiro primo com \(P(p)\ge Y\), e ponha
\[
      A_1=8P(p-1)+1,\qquad A_2=A_1+8U .
\]
Em um triplo, \(A_1=x^2-8p\) e \(A_2=y^2-8p\). As condições abaixo usam esses dois discriminantes genuínos. Na faixa em aberto, \(\log B>31.4\), \(0<x,y<p\), \(p\) é ímpar e \(A_i>1\). As estimativas para \(p\), \(x\) e \(y\) também valem para o cruzamento canônico com excesso. [Cotas canônicas](../divisores-nos-centros/DoisDivisoresNaTravessia.md)

## A identidade quártica para cada discriminante

Use \((A,z)=(A_1,x)\) ou \((A_2,y)\). Separe \(A=A_+A_-\), onde \(A_+\) contém as potências dos primos \(1\bmod4\) e \(A_-\) contém as potências dos primos \(3\bmod4\). Temos \(A\equiv1\bmod8\) e \(A_-\equiv1\bmod4\). Para uma base \(a\) que seja resíduo quadrático não nulo no primo \(\ell\equiv1\bmod4\), defina \((a/\ell)_4\) como o sinal de \(a^{(\ell-1)/4}\bmod\ell\). Em \(A_+\), use o produto desses sinais com suas multiplicidades.

Primeiro exija os testes quadráticos \((A/p)=1\), \((2p/\ell)=1\) para cada primo \(\ell\mid A\) e \(\gcd(z,A)=1\). Todos são necessários, pois \(A=z^2-8p\) e \(0<z<p\). Satisfeitos esses testes, ponha
\[
       L(A,z;p)=\left(\frac{2p}{A_+}\right)_4
                \left(\frac2{A_+}\right)
                \left(\frac{A_-}{z}\right),
\]
onde os dois últimos símbolos são de Jacobi. A condição adicional para um triplo é
\[
 \boxed{
 \begin{cases}
 L(A,z;p)\left(\dfrac A p\right)_4
            =\left(\dfrac{-2}{z}\right),& p\equiv1\bmod4,\\[6pt]
 L(A,z;p)=\left(\dfrac2z\right)\left(\dfrac z p\right),&p\equiv3\bmod4.
 \end{cases}}                                                   \tag{1}
\]
Em particular, se \(A\) é primo, \(L(A,z;p)=(2p/A)_4\). A forma geral inclui discriminantes livres de quadrados cujos fatores são grandes e admite fatores \(3\bmod4\).

Para provar (1), observe que \(z^2\equiv8p\bmod \ell\) em todo primo \(\ell\mid A_+\). Logo
\[
 \left(\frac{z}{A_+}\right)
       =\left(\frac{8p}{A_+}\right)_4
       =\left(\frac{2p}{A_+}\right)_4\left(\frac2{A_+}\right).
\]
Como \(A_-\equiv1\bmod4\), temos \((A_-/z)=(z/A_-)\). Portanto \(L=(z/A)=(A/z)=(-2p/z)\), pela reciprocidade e \(A\equiv-8p\bmod z\). Se \(p\equiv1\bmod4\), \((p/z)=(z/p)=(A/p)_4\). Se \(p\equiv3\bmod4\), \((p/z)=(-1/z)(z/p)\). Isso dá (1).

Quando \(p\equiv1\bmod4\), o produto dos testes para \(A_1,A_2\) fornece o sinal do terceiro radicando \(D=A_1A_2\):
\[
 L(A_1,x;p)L(A_2,y;p)\left(\frac{D}{p}\right)_4
       =\left(\frac{-2}{xy}\right)
       =(-1)^{\lfloor t/2\rfloor+\lfloor B/2\rfloor}.             \tag{2}
\]
No ramo dos dois discriminantes primos, o lado esquerdo é
\((2p/A_1)_4(2p/A_2)_4(D/p)_4\). Assim, para \(p\equiv1\bmod4\), os sinais do lado esquerdo dependem somente dos três primos e o lado direito usa apenas \(x,y\bmod 8\). Para \(p\equiv3\bmod4\), o produto dos dois \(L\)'s é \((2/(xy))(xy/p)=(-1)^U(xy/p)\), e cada identidade individual usa o sinal \((z/p)\) e \(z\bmod8\).

Na versão com fatores \(3\bmod4\), o termo \((A_-/z)=(z/A_-)\) conserva os sinais da raiz prescrita nos fatores de \(A_-\). De fato, trocar uma raiz por seu oposto em um primo \(3\bmod4\) troca seu símbolo de Legendre. Quando os sinais são não nulos, a comparação com o teste quadrático direto no módulo \(z\) é exata:
\[
       \frac{L(A,z;p)}{(A/z)}
          =\frac{(8p/A_+)_4}{(z/A_+)}.
\]
Em particular, se \(p\equiv3\bmod4\) e esse quociente vale 1, (1) equivale a \((A/z)=(-8p/z)\). Os testes quárticos podem ainda distinguir sinais após os testes quadráticos de decomposição em \(p\) e nos fatores de \(A\) passarem.

## Um controle com o segundo discriminante genuíno

No maior corte do catálogo existente,
\[
\begin{gathered}
 B=19\,124\,668\,901\,030,\quad t=18\,804\,014\,192\,964,\quad
 p=106\,016\,100\,865\,679,\quad y=38\,249\,337\,802\,061,\\
 P(p-1)=176\,795\,474\,884\,537\,929\,000\,645\,927,\qquad
 U=6\,081\,005\,402\,416\,398\,181\,331\,835,\\
 A_2=1\,463\,011\,842\,295\,634\,617\,455\,822\,097
       =41\cdot1\,878\,752\,791\,159\cdot18\,993\,034\,013\,663 .
\end{gathered}
\]
Os três fatores são primos distintos. Os dois últimos são \(3\bmod4\), de modo que \(A_+=41\) e \(A_-=1\,878\,752\,791\,159\cdot18\,993\,034\,013\,663\). Os símbolos \((A_2/p)\) e \((2p/\ell)\) nos três fatores são todos \(+1\), e \(\gcd(y,A_2)=1\). Contudo \((2p/41)_4=(2/41)=1\) e \((A_-/y)=-1\), de modo que \(L=-1\). Como \(p\equiv3\bmod4\), o lado direito de (1) é \((2/y)(y/p)=(-1)(-1)=+1\). O teste quártico falha depois de os testes de decomposição passarem. Aqui \(y\equiv2\bmod41\), portanto \((y/41)=1=(8p/41)_4\). O teste direto no módulo \(y\) também falha, com \((A_2/y)=-1\) e \((-8p/y)=+1\). O controle usa o ramo livre de quadrados com três fatores. O verificador prova a primalidade dos fatores por divisão até a raiz e recalcula os símbolos por congruências exatas. [Catálogo genuíno](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Verificador](check_quartic.py)

~~~text
python -B check_quartic.py
~~~

## Uma condição de classe estreita no terceiro campo

Suponha agora que \(A_1,A_2\) sejam coprimos e livres de quadrados. Essa hipótese inclui dois discriminantes primos distintos. Ponha \(D=A_1A_2\), \(K=\mathbb Q(\sqrt D)\) e \(\omega=(1+\sqrt D)/2\). O discriminante fundamental \(D\equiv1\bmod8\) faz 2 decompor em \(K\).

A condição usa ideais orientados, definidos antes de verificar a igualdade da massa. Para o primo acima de 2 tome
\[
 \mathfrak t=(2,\omega-\epsilon),\qquad
     \epsilon\equiv(1-xy)/2\pmod2 .
\]
Para os fatores ímpares dos dois intervalos, defina os ideais
\[
\begin{aligned}
 \mathfrak h&=\mathfrak t^{v_2(h)}
     \prod_{\substack{\ell\mid h\\\ell\ {\rm primo},\,\ell\ne2}}
          (\ell,\sqrt D+A_1)^{v_\ell(h)},\\
 \mathfrak j&=\mathfrak t^{v_2(J)}
     \prod_{\substack{\ell\mid J\\\ell\ {\rm primo},\,\ell\ne2}}
          (\ell,\sqrt D-A_1)^{v_\ell(J)} .
\end{aligned}
\]
As normas são \(h,J\). Com efeito \(A_2-A_1=4hJ\), e a coprimalidade dos discriminantes garante que todo \(\ell\mid hJ\) é primo ao discriminante e que as duas raízes \(\pm A_1\) definem os dois ideais distintos para \(\ell\) ímpar.

**Num triplo, um dos ideais \(\mathfrak p\) sobre \(p\) tem de satisfazer**
\[
 [\mathfrak p]\,[\mathfrak t]^3[\mathfrak h]^2
       =[\mathfrak p]\,[\mathfrak t]^3[\mathfrak j]^2=1
                     \quad \text{em }\mathrm{Cl}^+(K).         \tag{3}
\]
Aqui \(\mathrm{Cl}^+\) é o grupo de classes estreito, com os geradores totalmente positivos para os ideais principais. A condição testa a classe de \(p\) além da sua decomposição em \(\mathbb Q(\sqrt{A_1},\sqrt{A_2})\).

Para verificar (3), suponha a tripla e escreva
\[
 \alpha_-=\frac{xy-8p+\sqrt D}{2},\qquad
 \alpha_+=\frac{xy+8p+\sqrt D}{2}.
\]
São inteiros algébricos e
\[
 N_{K/\mathbb Q}(\alpha_-)=8p h^2,\qquad
 N_{K/\mathbb Q}(\alpha_+)=8p J^2 .
\]
Isso segue de \((xy\mp8p)^2-D=8p(y\mp x)^2\). Seus traços são positivos na faixa indicada, pois \(xy>8p\), e as normas são positivas. Logo são totalmente positivos. Também \(p>5B>h,J\), e \(p\nmid D\) pois \(A_1,A_2\) reduzem a \(x^2,y^2\) não nulos módulo \(p\).

- O mesmo ideal \(\mathfrak p\) divide ambos os \(\alpha\)'s, que diferem por \(8p\). Cada norma tem valoração 1 em \(p\). Como \(p\nmid D\), o primo está decomposto e nenhum outro ideal sobre \(p\) entra.
- Acima de 2, \(\alpha_\pm=\omega+(xy\pm8p-1)/2\) selecionam exatamente a raiz \(\epsilon\). As valorações das normas são \(3+2v_2(h)\) e \(3+2v_2(J)\), inteiramente no mesmo ideal \(\mathfrak t\).
- Para \(\ell\) ímpar dividindo \(h\), temos \(xy-8p\equiv A_1\bmod\ell\). Toda a valoração \(2v_\ell(h)\) de \(N(\alpha_-)\) vai ao ideal com \(\sqrt D\equiv-A_1\bmod\ell\). Para \(\ell\mid J\), temos \(xy+8p\equiv-A_1\bmod\ell\), e a valoração \(2v_\ell(J)\) de \(N(\alpha_+)\) vai à raiz oposta. As raízes são distintas, inclusive quando \(\ell\) divide os dois intervalos.

As fatorações resultantes são \((\alpha_-)=\mathfrak p\mathfrak t^3\mathfrak h^2\) e \((\alpha_+)=\mathfrak p\mathfrak t^3\mathfrak j^2\). Isso prova (3).

A igualdade \([\mathfrak h]^2=[\mathfrak j]^2\) já decorre da diferença dos discriminantes. De fato, \(\gamma=(A_1+\sqrt D)/2\) tem norma \(-A_1hJ\) e fatoração \((\gamma)=\mathfrak a_1\mathfrak h\overline{\mathfrak j}\), onde \(\mathfrak a_1\) é o produto dos ideais ramificados sobre os fatores primos de \(A_1\). Nos fatores de \(hJ\), a raiz selecionada é \(-A_1\), e acima de 2 é \(\omega\equiv0\). Essa raiz dyádica é a de \(\mathfrak h\) quando \(h\) é par, ou a de \(\overline{\mathfrak j}\) quando \(J\) é par. Como \(\gamma^2\) é totalmente positivo, \(\mathfrak a_1^2=(A_1)\) e \(\overline{\mathfrak j}\mathfrak j=(J)\), as classes quadradas de \(\mathfrak h\) e \(\mathfrak j\) coincidem. O conteúdo de (3) é a relação dessa classe quadrada com os ideais acima de \(p\) e 2.

Quando \(A_1=q,A_2=r\) são primos e \((q/r)=1\), os ranks estreitos em 2 e em 4 são ambos 1. Pela teoria de gêneros, o caráter quadrático não trivial é \(\chi_2(\mathfrak a)=(N\mathfrak a/q)\) em ideais primos a \(D\). A matriz de Rédei é zero nesse caso, de modo que \(\chi_2\) tem uma raiz \(\chi_4\) de ordem quatro no grupo de caracteres de \(\mathrm{Cl}^+(K)\). Como \((2/q)=(p/q)=1\) em um triplo, \(\chi_4(\mathfrak p)\) e \(\chi_4(\mathfrak t)\) são sinais e não dependem da escolha entre os ideais conjugados. Segue de (3) a condição explícita de classes
\[
              \chi_4(\mathfrak p)\chi_4(\mathfrak t)
                 =\left(\frac hq\right)
                 =\left(\frac Jq\right).                       \tag{4}
\]
A igualdade dos dois símbolos à direita vem de \((hJ/q)=(r/q)=1\). O caráter pode ser avaliado no quociente de ordem quatro do grupo de classes estreito ou no campo de classes cíclico quártico correspondente. [Stevenhagen, §§2–3 e Teorema 3.1](https://arxiv.org/abs/1806.06250)

As valorações e orientações de (3) também podem ser conferidas no encontro conhecido 28. Temos \(A_1=137\), \(A_2=273=3\cdot7\cdot13\), \(D=37\,401\), \(h=2\), \(J=17\), \(p=11\). Embora \(p<J\), vale \(p\nmid D h J\), que é a condição usada nas valorações. As duas normas são \(2^5\cdot11\) e \(2^3\cdot11\cdot17^2\). Os dois elementos escolhem \(\omega\equiv0\bmod2\) e \(\sqrt D\equiv1\bmod11\), enquanto o segundo escolhe \(\sqrt D\equiv1\bmod17\). O elemento \((137+\sqrt D)/2\) escolhe a raiz oposta em 17. O verificador confere diretamente essas congruências. Esse controle também está no ramo coprimo livre de quadrados.

Os testes (1) e (3) são condições necessárias sobre o candidato e as duas somas observadas. A condição (3) tem escopo mais amplo que o ramo especial (4). Falta demonstrar que alguma dessas condições falha em toda altura restante.
