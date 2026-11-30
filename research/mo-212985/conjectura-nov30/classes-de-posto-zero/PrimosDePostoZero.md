# Uma família de classes primas excluída pela segunda descida

Seja \(d\) um primo com
\[
d\equiv1\pmod8,\qquad
\left(\frac3d\right)=\left(\frac5d\right)=1,\qquad
\left(\frac7d\right)=-1 .\tag{1}
\]
Escolha \(\xi^2\equiv3\) e \(\eta^2\equiv10\pmod d\). Se
\[
\left(\frac{(1+\xi)(3+\eta)}d\right)=-1,\tag{2}
\]
então \(E_1(d):v^2=u(u+7d)(u+27d)\) tem posto zero. A escolha de cada raiz deixa o símbolo inalterado. Os primos que satisfazem (1) e (2) têm densidade \(1/64\) no conjunto dos primos. Essa família passa pelos testes locais em \(C_d\) e fica fora da família já excluída pela divisão dos três fatores em [CincoTermos](../cinco-termos-reais/CincoTermos.md). O posto zero em \(E_1(d)\) exclui essas classes em toda altura. [Quocientes elípticos e torção](../cinco-termos-reais/AlturasPorClasse.md)

## O fator marcado e a 2-descida local

Para \(a,b\) primitivos ímpares com \(1<b/a<\sqrt2\), ponha \(A=2a^2-b^2\), \(C=2b^2-a^2\) e \(H=9b^2-8a^2\). O máximo divisor comum de \(A,C\) divide 3, de \(A,H\) divide 10, e de \(C,H\) divide 7. O primeiro é 1 porque 3 não divide a soma de dois quadrados primitivos não nulos módulo 3. O segundo é 1 porque as formas são ímpares e 2 é não resíduo módulo 5. Cada parte livre de quadrados vale 1 módulo 8. Portanto o possível fator comum 7 não entra em nenhuma das partes livres quando o produto tem classe prima \(d\equiv1\pmod8\). Um único fator recebe \(d\).

O fator \(H\) fica excluído porque nesse caso \(A,a^2,b^2,C\) seriam quatro quadrados distintos em progressão aritmética. Se \(C\) recebesse \(d\), teríamos \(a^2\equiv2b^2\pmod d\) e \(H\equiv-7b^2\pmod d\), impossível para um quadrado porque \((-7/d)=-1\) e \(d\nmid b\). Logo \(A\) tem classe \(d\) e \(C,H\) são quadrados. Para o ponto de \(E_1(d)\) vindo de \(b/a\), as classes das três coordenadas \((u,u+7d,u+27d)\) são
\[
\Lambda=(-d,-2d,2).
\]
Sua cobertura pode ser escrita com coordenadas \((h,r,s,t)\) por
\[
s^2+d t^2=10h^2,\qquad r^2+2d t^2=27h^2,\qquad r^2-2s^2=7h^2,\tag{3}
\]
onde a terceira equação é combinação das duas primeiras. De fato o ponto procurado teria \(u=-dr^2/h^2\), \(u+7d=-2ds^2/h^2\), \(u+27d=2d^2t^2/h^2\).

A classe \(\Theta=(d,d,1)\) tem cobertura \(z_1^2-z_0^2=7h^2\), \(z_2^2=d(z_0^2+27h^2)\). As duas classes são localmente solúveis em toda a família (1). Nos lugares \(2,3,5,\infty\), \(d\) é quadrado. Para (3), tome \(h=1,t=1/\sqrt d,s=3,r=5\). Para \(\Theta\), tome \(h=0,z_0=z_1=1,z_2=\sqrt d\). Em 7, use em (3) \(h=0,t=1\), com \(s^2=-d\), \(r^2=-2d\), ambos quadrados. Para \(\Theta\) em 7, use \(h=1,z_0=2,z_1^2=11,z_2^2=31d\), e as unidades 11 e \(31d\) são quadrados. Em \(d\), (3) admite \(h=1,t=0,s^2=10,r^2=27\), e \(\Theta\) admite \(h=1,z_2=0,z_0^2=-27,z_1^2=-20\). Fora de \(2\cdot3\cdot5\cdot7d\), as coberturas têm redução lisa de gênero 1. Hasse–Weil e Hensel dão os pontos restantes.

Esses primos também satisfazem a solubilidade local da curva original \(C_d\), independentemente da cobertura de \(E_1(d)\). Em \(2,3,5\), use \(r=1\) no sextico \((2-r^2)(2r^2-1)(9r^2-8)\). Em 7 e \(d\), use a raiz local \(r=\sqrt2\); a raiz é simples. Nos lugares 11 e 13, além do valor quadrado em \(r=1\), os valores em \(r=4\) e \(r=2\), respectivamente, são unidades não quadradas. Para os demais primos há boa redução de gênero 2, e \(\ell+1-4\sqrt\ell>0\) quando \(\ell\ge17\). A faixa real \(1<r<\sqrt2\) dá valores positivos. Em (1) temos \((10/d)=1\), então a família não satisfaz a hipótese da exclusão anterior. [Solubilidade local já usada para o sextico](../cinco-termos-reais/CincoTermos.md)

## A cota de dimensão pura

Na isogenia que toma o núcleo gerado por \((0,0)\) em \(E_1(d)\), a curva isógena é
\[
v^2=u(u^2-68d u+400d^2).
\]
Um dos dois grupos de Selmer da isogenia é limitado pelas 16 classes geradas por \(-1,3,7,d\), vindas do termo \(189d^2\) do modelo original. No outro grupo, o termo \(400d^2\) deixa as classes \(k\) geradas por \(-1,2,5,d\), testadas pela quártica
\[
w^2=k z^4-68d z^2t^2+(400d^2/k)t^4 .\tag{4}
\]
As classes negativas falham no lugar real. Se \(k=cd\), com \(c\in\{1,2,5,10\}\), módulo \(d\) após retirar o fator \(d\) seria preciso uma raiz do polinômio \(x^2-68x+400\). Os casos em que só \(z\) ou só \(t\) é unidade têm termo não nulo, portanto também falham. O discriminante \(16\cdot189\) é não resíduo porque \((21/d)=-1\). Para \(k=2,10\), a quártica em 2 dá 2 ou 6 módulo 8 se \(z\) é ímpar, e valoração 3 se \(z\) é par e \(t\) ímpar. Para \(k=5\), módulo 5 as duas unidades \(z,t\) dariam \(2d\) vezes um quadrado, não resíduo. Se uma não é unidade, a valoração é 1. Resta só \(k=1\).

A sequência exata das duas isogenias limita a dimensão do grupo de Selmer por 2 a 4. Logo a dimensão após retirar a imagem da 2-torção é no máximo 2. A classe de torsão em \(u=-27d\) é \((-3d,-5d,15)\). Multiplicá-la por \(\Lambda\) dá a classe constante \(F=(3,10,30)\), e \(\Lambda\Theta\) dá \(F'=(-1,-2,2)\). As duas geram classes independentes após a retirada da torção. São constantes e não triviais, como é seu produto, enquanto as três classes não triviais de 2-torção têm \(d\) em duas coordenadas.

## Calibração do emparelhamento em 241

O emparelhamento de \(F,F'\) é o de \(\Lambda,\Theta\) por bilinearidade, alternância e porque a torção está no radical. Como \(\Theta=(d,d,1)\), só entram as duas primeiras tangentes de (3), com segundo argumento \(d\) em cada símbolo de Hilbert. Em \(d=241\), os pontos racionais das duas cônicas são \((s,t,h)=(3,1,5)\) e \((r,t,h)=(29,1,7)\). As tangentes podem ser tomadas como
\[
L_0=3s+241t-50h,\qquad L_1=29r+482t-189h .
\]
Em 2, 3, 5 e no infinito o segundo argumento é quadrado. Em 7, use \(h=0,t=1,s\equiv2,r\equiv-1\pmod7\); as duas tangentes valem 2 e 5 módulo 7, logo os símbolos são triviais. Em \(241\), tome \(h=1,t=0,s\equiv-3/5,r\equiv-29/7\). As tangentes dão \(-100,-378\) módulo 241, e o símbolo do produto é \((35/241)=-1\).

Fora desses lugares, as duas cônicas têm redução lisa e as coordenadas de cada cônica são primitivas em um ponto integral primitivo da cobertura. A reta tangente tem divisor horizontal igual ao dobro do ponto de tangência. Seus coeficientes são primitivos no lugar considerado e a cônica tem redução lisa, de modo que o divisor no modelo integral não contém a fibra como componente. A valoração em um ponto primitivo é, portanto, zero ou par quando o valor é não nulo. Se preciso, pode-se afastar o ponto local dos zeros da tangente. Como 241 é unidade nesse lugar, os símbolos são triviais. O produto global é \(-1\). [Cassels, *Second descents for elliptic curves*](https://doi.org/10.1515/CRLL.1998.001)

## O corpo que governa a família completa

Para \(F,F'\) o corpo mínimo de trivialização é
\[
K=\mathbb Q(\sqrt3,\sqrt{10},\sqrt{-1},\sqrt{-2}),\qquad [K:\mathbb Q]=16.
\]
O modelo \(E_1(d)\) é o twist quadrático de \(E_1(1)\) pela mudança \(u=d x, v=d\sqrt d\,y\). As quatro classes das raízes são independentes. Há um automorfismo que muda os sinais apenas de \(\sqrt3\) e \(\sqrt{-2}\) nos quatro geradores escritos. O pareamento de Weil dos dois valores dos cociclos nesse automorfismo vale \(-1\), de modo que o produto cup não é alternado. Na construção de Smith, tomando multiplicador comum 2, as três equações de norma têm soluções
\[
1+\sqrt3,\quad6+2\sqrt{10},\quad22+4\sqrt{30},
\]
com normas \(-2,-4,4\). O produto é equivalente módulo quadrados em \(K\) a \(\alpha=(1+\sqrt3)(3+\sqrt{10})\). De fato o fator 2 é quadrado em \(K\), e \(11+2\sqrt{30}=(\sqrt6+\sqrt5)^2\). O corpo governante é \(L=K(\sqrt\alpha)\). Como \(\alpha\) é unidade fora de 2, \(L\) é não ramificado fora de 2, 3 e 5. [Smith, Teorema 3.2 e fórmula (3.4)](https://arxiv.org/pdf/1607.07860#page=13) · [Construção explícita](https://arxiv.org/pdf/1607.07860#page=18) · [Versão especializada de Kazalicki, Teorema 4.1 e Lema 4.3](https://web.math.pmf.unizg.hr/~mkazal/reprints/twists.pdf#page=12)

Em toda a família (1), \(d/241\) é quadrado em \(\mathbb R,\mathbb Q_2,\mathbb Q_3,\mathbb Q_5,\mathbb Q_7\), que incluem todos os lugares exigidos para o modelo original. As duas classes constantes estão em Selmer em ambos os membros. O conjunto de lugares contém os primos de má redução, o lugar real e 2. A condição adicional de gerar o grupo de classes de \(\mathbb Q\) módulo 2 é automática. Logo o teorema de Smith aplica-se em toda a família. Os primos \(d,241\) cindem completamente em \(K\). Escolha um ideal primo acima de cada um. Ambos os ideais são coprimos ao condutor de \(L/K\), pois nenhum dos primos racionais divide \(2\cdot3\cdot5\). Seu produto tem norma \(d\cdot241\), que difere de \(d/241\) por um quadrado. O símbolo de Artin no corpo \(L/K\) mede a diferença dos dois emparelhamentos. Em 241 pode-se usar \(\xi=56,\eta=97\), e \((1+56)(3+97)\equiv157\) é não resíduo, tal como o emparelhamento calculado. Portanto em toda (1) o emparelhamento é exatamente o símbolo em (2). A troca de sinal de \(\xi\) muda \(\alpha\) por \(-2\) vezes um quadrado, e a de \(\eta\) por \(-1\) vezes um quadrado. Ambos são quadrados módulo \(d\).

Em (2) o emparelhamento em dimensão pura no máximo 2 é não degenerado. A imagem de Mordell–Weil fica no radical, logo o posto é zero. O ponto de \(E_1(d)\) que viria de uma direção com \(1<b/a<\sqrt2\) teria segunda coordenada não nula e ordem infinita pela determinação da torção. Consequentemente, nenhum encontro triplo tem essa classe. [Determinação da torção](../cinco-termos-reais/AlturasPorClasse.md)

Por fim, a redução não quadrada em 241 prova que \(L/K\) é quadrático. Os dois possíveis sinais de cada raiz preservam a classe de \(\alpha\) em \(K\), logo \(L/\mathbb Q\) é galoisiano. Como \(L\) é não ramificado em 7, \(L(\sqrt7)\) tem grau 64 sobre \(\mathbb Q\). Os primos da família são exatamente os que têm Frobenius trivial em \(K\), não trivial em \(L/K\) e não trivial em \(\mathbb Q(\sqrt7)\). Esse elemento é central, pois determinado por restrições a extensões normais e por automorfismos de grupos de ordem 2. Chebotarev dá densidade \(1/64\), sem hipótese de Riemann. A densidade é no conjunto dos primos \(d\), e não na sequência de classes efetivamente realizadas pela diagonal das duas somas.

O verificador confere as contas do emparelhamento em 241 e da construção de campo. Até 4000, 15 primos satisfazem (1), dos quais nove satisfazem (2), a saber \(241,409,601,1249,1321,2089,2281,3001,3769\). PARI retornou, como controle independente, os dois limites de posto iguais a zero em todos os nove. [Verificador](conferir_classe.py)

~~~sh
python -B conferir_classe.py --gp PATH_TO_PARI_GP
~~~
