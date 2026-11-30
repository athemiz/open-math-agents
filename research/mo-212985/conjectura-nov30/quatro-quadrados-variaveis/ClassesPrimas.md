# Nenhuma classe prima até \(\log B=10^{259}\)

Para uma coincidência \(S=P(p)=C(B)=T(t)\), seja \(d\) a parte livre de quadrados de \((X-8U)(X+16U)(X+72U)\), onde \(X=8S+1\) e \(U=P(B)\). **Se \(B\le\exp(10^{259})\), então \(d\) não pode ser primo** na faixa \(X>8U\). De fato, em \(31{,}4<\log B\le10^{259}\) basta a igualdade inferior \(C(B)=T(t)\). Abaixo dela o certificado geral para a igualdade tripla deixa apenas 28, cuja classe é \(23\cdot71\cdot89\). A conclusão abrange de uma só vez todos os possíveis primos \(d\), sem limite no primo além do que decorre da altura. [Definições e coprimalidade](../cinco-termos-reais/CincoTermos.md) · [Certificado geral na faixa inicial](../fronteira-328/FronteiraContinua.md)

O mesmo certificado mostra algo mais sobre classes compostas. Para \(100\le\log B\le10^{259}\), pelo menos duas das três formas primitivas abaixo devem ser não quadrados. Na faixa completa \(31{,}4<\log B\le10^{259}\), a única direção com duas formas quadradas que sobrevive aos limites de altura é \((883119105289,888388693921)\). Sua ocorrência nas somas genuínas permanece indeterminada. A abscissa nessa direção é maior que \(6/25\), logo \(x<24/L\) exige \(L<100\). Em particular a classe \(d=7q\) com \(q\) primo distinto de 7 também é impossível na faixa completa. De fato, cada parte livre vale 1 módulo 8, e ambos os primos 7 e \(q\equiv7\bmod8\) têm de pertencer à mesma forma. O 7 não pode aparecer com expoente ímpar nas duas formas que compartilham o 7, pois nesse caso sairia do produto. A direção excepcional tem valoração ímpar nos dois primos 23 e 2521, ambos diferentes de 7.

## Da coincidência ao ponto elíptico

Use \(L=\log B>31{,}4\), \(a=(2t+1)/g,\ b=(2B+1)/g\), com \(g\) o máximo divisor comum. Ponha \(D=b^2-a^2>0\) e \(A=a^2-D,\ C=a^2+2D,\ H=a^2+9D\). As três formas positivas valem 1 módulo 8 e suas partes livres de quadrados têm produto de classe \(d\). Só o primo 7 pode ocorrer em duas dessas partes ao mesmo tempo. Para \(d\) primo temos \(d\equiv1\bmod8\), e o fator 7 adicional faria a parte correspondente valer 7 módulo 8. Logo duas das três formas são quadrados. Se forem \(A,C\), haveria quatro quadrados distintos em progressão aritmética nos lugares \(-1,0,1,2\), impossíveis pelo teorema de Fermat. Restam duas progressões de quatro quadrados \(s_i^2=s_0^2+iD\), com \(i=0,1,2,k\).

| \(k\) | Quatro quadrados em ordem | Forma que recebe \(d\) |
|---|---|---|
| 9 | \(a^2,b^2,C,H\) | \(A\) |
| 10 | \(A,a^2,b^2,H\) | \(C\) |

Tome as raízes positivas. O ponto \(Q=(x,y)\) com
\[
 x=2kD/s_0^2,\qquad y=2k\,s_1s_2s_k/s_0^3
\]
pertence à curva \(E_k:y^2=(x+2k)(x+k)(x+2)\). Quando \(D/s_0^2\to0\), o ponto tende a \(Q_0=(0,2k)\). As tabelas de Cremona e a mudança explícita de modelo dão \(Q=nG_k+T\), com \(n\in\mathbb Z\), \(T\) um dos quatro pontos de 2-torção e \(G_9=(-16,14),G_{10}=(-18,16)\). A lei de grupo dá \(Q_0=G_k+(-k,0)\). [Geradores e alturas verificadas](AlturasDosGeradores.md) · [Progressões e grupos de torção](PostosEJanelas.md)

Das estimativas para o prefixo genuíno vem \(0<(b-a)/a<26/(49L)\). Assim \(z=D/a^2<1{,}08/L\). Para \(k=9\) temos \(x=18z\), e para \(k=10\) temos \(x=20z/(1-z)\). Em ambos os casos
\[
 0<x<24/L,\qquad h(x)\le2L+\log180.
\]
Na segunda desigualdade \(h\) é o logaritmo do maior dos valores absolutos do numerador e denominador reduzidos. Basta usar \(a,b\le2B+1\le3B\) na fração de \(x\). A cota para a altura canônica dá
\[
             0{,}7\,n^2 \le 2\widehat h(Q)\le2L+\log180+10/3.
\]
[Estimativas para os centros genuínos](../altura-da-direcao/AlturaPorParesDePell.md) · [Comparação das alturas](AlturasDosGeradores.md)

## Índices pequenos

Para \(|n|\le200\), calcule \(nG_k+T\) exatamente. O sinal de \(n\) preserva as abscissas porque \(T=-T\). Se \(e=\lfloor h(x)/\log 2\rfloor\), então \(L>\max(31,e/3-3)\) usando \(\log 2>2/3\), \(\log180<6\). Aplique \(x\max(31,e/3-3)<24\) e os três testes de quadrados racionais \(1+x/(2k),1+x/k,1+x/2\). Na curva \(k=9\) não sobra nenhum ponto. Na outra curva sobra só uma abscissa, com \(a=883119105289,\ b=888388693921\). O fator \(C=2b^2-a^2\) tem valoração 1 nos primos distintos 23 e 2521. Sua parte livre de quadrados é composta. [Enumeração exata em PARI/GP](indices_pequenos.gp)

## Índices grandes

Seja \(\Omega_k=\int_{-2}^{\infty}du/\sqrt{(u+2k)(u+k)(u+2)}\) o período real positivo. Na componente da origem, seja \(\alpha_k\) o logaritmo real de \(2G_k\) dividido por \(\Omega_k\), até sinal, tomado em \((0,1/2)\). A distância ao inteiro mais próximo é denotada por \(\|\cdot\|\). O parâmetro real da curva é obtido integrando \(du/(2y)\). Como \(2(Q-Q_0)=2(n-1)G_k\), os pontos \(Q,Q_0\) estão na parte positiva e \(y(u)\ge2k\) para \(0\le u\le x\), temos
\[
 \|(n-1)\alpha_k\|\le
   \frac{1}{\Omega_k}\int_0^x\frac{du}{\sqrt{(u+2k)(u+k)(u+2)}}
   \le\frac{x}{2k\Omega_k}<\frac{3}{L}.
\]
De fato, \(\Omega_k\ge\int_0^\infty (u+2k)^{-3/2}\,du=2/\sqrt{2k}\), donde \(2k\Omega_k>8\). Para \(|n|>200\), a desigualdade de alturas dá \(m^2<3L\) com \(m=|n-1|\), pois \(0{,}05|n|^2-2|n|-1-\tfrac32(\log180+10/3)>0\). Se \(L\le10^{259}\), segue
\[
             200\le m\le10^{130},\qquad m^2\|m\alpha_k\|<9. \tag{1}
\]

Os dois números \(\alpha_k\) são irracionais, pois \(G_k\) tem ordem infinita. O certificado usa intervalos **racionais** de largura \(10^{-270}\), calculados por séries de integrais elípticas com restos explícitos. Seja \(p'/m\) a aproximação que aparece em (1). Quando escrita na forma reduzida \(p/q\), sua distância a \(\alpha_k\) é inferior a \(9/m^3<1/(2q^2)\). Portanto \(p/q\) é um convergente. Se o convergente seguinte tem denominador \(q'\), então \(|q\alpha_k-p|>1/(q+q')\). Escrevendo \(m=j q\), resta apenas testar os múltiplos com
\[
                        j^3 q^2 < 9(q+q').
\]
O algoritmo verifica que os extremos de cada intervalo racional têm os mesmos quocientes parciais até passar de \(10^{130}\). Para \(k=9\) são 253 convergentes, e um único múltiplo na faixa exige usar diretamente o intervalo certificado. Para \(k=10\) são 253 e nenhum exige esse passo. Nenhum satisfaz (1). [Intervalos e caudas das séries](IntervalosReais.md) · [Certificado das frações contínuas](conferir_convergentes.py)

## Alturas além do certificado

Em qualquer altura grande \(D/s_0^2\asymp1/L\) pela estimativa do prefixo, e o integrando real é estritamente positivo e contínuo em \(x=0\). Como a integral tende a zero, a distância ao inteiro mais próximo também é limitada **por baixo** por \(c/L\), para uma constante absoluta \(c>0\). Cada candidato deve satisfazer \(m^2\ll L\) e \(\|m\alpha_k\|\asymp 1/L\). O lema dos convergentes mostra que, na variável \(v=\log\log B\), as janelas possíveis das duas curvas juntas ocupam no máximo \(2V/3+O(\log V)\) em \([1,V]\). Há intervalos de comprimento proporcional a \(V\) em \([V/4,V]\) onde nenhuma classe prima pode ocorrer. Permanecem possíveis janelas além do certificado e classes compostas fora das exclusões conhecidas. [Lema das janelas e tratamento dos múltiplos](PostosEJanelas.md)
