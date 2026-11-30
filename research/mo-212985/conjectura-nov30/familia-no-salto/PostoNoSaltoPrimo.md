# Um critério de posto para o salto primo de um encontro inferior

Seja \(P(a)\) a soma dos primos até \(a\), \(T(t)=t(t+1)/2\) e \(C(B)=T(B)-P(B)\). Parta de um encontro inferior positivo \(Y=T(t)=C(B)\), no último não primo \(B\). Tome o primeiro primo \(p\) com \(S=P(p)\ge Y\) e escreva \(E=S-Y\). O problema é decidir se \(E=0\).

Ponha \(X=8S+1\) e \(V=X+8(t+1)\). A família de curvas elípticas
\[
       {\cal E}_s:\quad z^2=w(w+Xs-1)(w+Vs-1)
\]
tem **posto um sobre \(\mathbb Q(s)\) exatamente quando \(E=0\)**. Nos demais casos, seu posto sobre \(\mathbb Q(s)\) é zero. O posto conta pontos racionais independentes de ordem infinita; aqui as suas coordenadas são funções racionais do parâmetro \(s\). Em todo encontro exato, cada prefixo primo anterior fornece ainda uma curva sobre \(\mathbb Q\) com um ponto explícito de ordem infinita. Uma só dessas curvas com posto zero exclui o candidato.

Nos 19 encontros inferiores catalogados depois de 28, há uma curva de posto zero em cada um. Bastou usar a soma imediatamente anterior ao salto ou a soma dos primos até um dos cinco primos \(2,3,5,7,11\). A prova sobre funções racionais vale em qualquer altura. A lista finita de escolhas para os 19 casos é experimental. [Entradas auditadas](../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json) · [Curvas escolhidas](fibras.json) · [Verificador](conferir_fibras.py).

## Por que o posto detecta também um excesso de uma única unidade

Escreva \(x=2t+1,\ y=x+2\). Temos \(X=x^2+8E\), \(V=y^2+8E\) e
\[
                XV=(xy+8E)^2+32E .
\]
Se \(0<E\) e \(8E\le xy\), o produto está estritamente entre \((xy+8E)^2\) e \((xy+8E+1)^2\). Se \(E=0\), o produto é \((xy)^2\). A hipótese de tamanho vale em todo salto considerado. Para \(n\ge2\), vale \(P(n)\ge n\). De fato, após os casos 2 e 3, tome \(m=\lfloor n/2\rfloor\); por Bertrand, um primo em \((m,2m]\) fornece \(P(n)\ge P(m)+m+1\ge n\). Assim \(p\le Y\) para \(Y\ge2\), \(E<p\), e \(xy=8Y+4t+3>8E\). Em \(Y=1\), temos \(E=1\) e \(xy=15\). A separação entre os dois quadrados e as identidades da curva especializada constam do [arquivo Lean](CertificadoDaFibra.lean).

## A descida sobre o corpo de funções

Mais geralmente, para quaisquer \(X,V\) racionais positivos distintos o posto sobre \(\overline{\mathbb Q}(s)\) é 1. Sobre \(\mathbb Q(s)\) é 1 se \(XV\) for quadrado racional, ou 0 se não for. Para demonstrar isso, trabalhe primeiro com constantes algebricamente fechadas e ponha \(f=Xs-1,\ g=Vs-1\). A descida por 2 para uma cúbica cindida manda um ponto para as classes quadradas de \(w,w+f,w+g\). Seu núcleo é \(2{\cal E}\); na raiz da cúbica substitui-se o fator zero pelo produto dos outros dois, e a identidade tem três classes triviais. [Critério de divisão por dois de Bekker e Zarhin](https://arxiv.org/abs/1702.02255).

Num polo finito de \(w\) a ordem de \(w\) é par, porque os três fatores têm a mesma ordem negativa e seu produto é quadrado. Em um lugar finito onde as três raízes são distintas, no máximo um fator tem ordem positiva e esta também é par. Restam três colisões simples, nos zeros de \(f,g,s\). Em cada uma só o par que colide pode ter ordem ímpar e os dois membros têm a mesma paridade. As classes quadradas em \(\overline{\mathbb Q}(s)\) são determinadas pelas ordens nos lugares finitos: a ordem no infinito é forçada e todas as constantes são quadrados. Portanto bastam três bits para a imagem da descida.

Na ordem \(f,g,s\) dos bits, a 2-torção de abscissa zero tem classe \(110\), e a de abscissa \(-f\) tem classe \(101\). A seção \(D=(1,s\sqrt{XV})\) tem classe \(001\). Os três vetores são independentes. Nenhuma 2-torção não nula é divisível por dois, de modo que a parte 2-primária da torção já é toda a 2-torção exibida. A torção de ordem ímpar é divisível por dois. Segue que \(D\) tem ordem infinita. O invariante \(j\) não é constante, pois \((Vs-1)/(Xs-1)\) é um parâmetro de Legendre não constante. Pela geração finita de Lang–Néron, a dimensão três do quociente por dois, descontadas as duas dimensões de torção, dá posto exatamente um. [Lang e Néron, *Rational points of abelian varieties over function fields*](https://m.mathnet.ru/php/archive.phtml?jrnid=mat&option_lang=eng&paperid=199&wshow=paper).

Se \(XV\) é quadrado, \(D\) já é racional sobre \(\mathbb Q(s)\). Caso contrário, um automorfismo das constantes troca \(D\) por \(-D\). Como \(D\) gera a única reta do grupo geométrico após tensorar com \(\mathbb Q\), não resta nenhuma reta racional fixa. Isso prova as duas possibilidades de posto.

## Um certificado a partir de qualquer prefixo primo de referência

Escolha uma soma genuína \(W=P(v)\ne S\), ponha \(m=S-W\) e escreva \(A=X-8m,\ C=V-8m\). Em particular, quando \(v\) é o primo imediatamente anterior a \(p\), temos \(m=p,\ A=8P(p-1)+1,\ C=A+8(t+1)\). A fibra em \(s=1/(8m)\), após multiplicar as coordenadas por \((4m)^2,(4m)^3\), tem modelo inteiro
\[
             z^2=w(w+2mA)(w+2mC).
\]
Aqui \(A=8W+1\), \(C=A+8(t+1)\), ambos ímpares positivos e distintos, e a fibra é lisa. Se \(XV=H^2\), a seção fornece
\[
       D_m=(16m^2,\,8m^2H),\qquad
       w(2D_m)=\frac{(64m^2-AC)^2}{16XV}.
\]
A valoração 2-ádica de \(w(2D_m)\) é exatamente \(-4\). Em qualquer modelo \(z^2=w(w+a)(w+b)\) com \(a,b\) inteiros, se \(v_2(w)<0\), a fórmula de duplicação tem numerador \((w^2-ab)^2\) e denominador \(4w(w+a)(w+b)\); portanto \(v_2(w(2Q))=v_2(w(Q))-2\). As duplicações seguintes têm abscissas distintas, provando ordem infinita em **cada** uma dessas fibras. Este argumento evita supor que uma especialização arbitrária de uma seção de ordem infinita preserve essa ordem.

O mesmo método aplica-se diretamente a uma diagonal genuína das duas somas \(S=P(p)=C(B)\), sem começar por um encontro inferior. Basta tomar \(V=X+8P(B)=(2B+1)^2\), de modo que \(XV\) seja quadrado exatamente quando \(S\) é triangular. Entre os 13 valores de A154587 auditados, os doze diferentes de 28 têm pelo menos uma fibra de posto zero proveniente de um prefixo primo. O arquivo de controles também verifica a escolha \(V=X+8P(B)\) nos 19 saltos inferiores como condição necessária. [Dados das diagonais](../../auditoria_normas_a154587.json) · [Certificado anterior por um único primo](../duas-alturas-primas/TrezeValores.lean).

Por exemplo, em \(B=34,\ t=29\), o alvo é 435 e o salto vai de \(P(53)=381\) a \(P(59)=440\). Com os centros adjacentes e \(W=381\), a curva tem \(m=59,\ A=3049,\ C=3289\). A 2-descida e o pareamento de Cassels em PARI dão limite superior zero para o posto. No maior controle, \(B=19124668901030\), a própria fibra anterior com \(m=p=106016100865679\) também dá limite superior zero. Em 28 a seção explícita tem ordem infinita. O verificador usa a segunda entrada de \(\texttt{ellrank}\), um limite superior incondicional. [Documentação do PARI](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank).

Há um segundo teste na diagonal genuína. A soma \(U=P(B)\) determina a área \(U(8S+4U+1)\). Quando o encontro é triangular, essa área é a de um triângulo retângulo com lados racionais. Uma descida por dois exclui quatro diagonais da lista e uma família infinita de partes livres de quadrados em qualquer altura. [Matriz da área e demonstração](MatrizDaArea.md).

### Uma fibra de posto positivo em um salto que falha

O posto pode aumentar na especialização. No mesmo \(B=34,\ t=29,\ p=59\), use agora o parâmetro das somas \(V=X+8P(B)\) e a referência \(W=P(13)=41\). Temos \(X=3521,\ V=4801\) e \(4111^2<XV<4112^2\), de modo que o posto genérico é zero. A fibra \(z^2=w(w+262542)(w+1283982)\) tem o ponto racional \((-271472,49543640)\); a duplicação tem abscissa de valoração \(-4\) em 2. Logo essa fibra tem posto positivo. O verificador confere o ponto e a valoração por aritmética inteira.

Para uma prova da conjectura, basta produzir uma fibra de posto zero em **cada** encontro inferior posterior a 28, usando as somas genuínas. A classificação sobre o corpo de funções identifica o que é preciso excluir, mas não assegura que um dos prefixos escolhidos produza essa fibra. Uma alternativa exige apenas a ausência local da classe esperada e funciona até em fibras de posto positivo. As referências anteriores \(v=2,3,5\) bastam para esse teste nos 19 saltos documentados. [Teste local da classe marcada](CoberturaPorPrefixos.md) · [Distâncias exatas a todos os triangulares desses saltos](../dois-erros-terminais/DistanciasNoSaltoGenuino.md).
