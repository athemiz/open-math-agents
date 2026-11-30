# As duas progressões têm posto um e impõem janelas de altura

Escreva os quatro quadrados de índices \(0,1,2,k\) como \(s_0^2+iD\), com \(s_0\ne0\), e ponha \(r=D/s_0^2\). Assim \(1+r\), \(1+2r\) e \(1+kr\) são quadrados racionais. O ponto
\[
x=2kr,\qquad y=2k\frac{s_1s_2s_k}{s_0^3}
\]
está na curva \(E_k:y^2=(x+2k)(x+k)(x+2)\). Para \(k=9\), os termos são \((a^2,b^2,C,H)\). Para \(k=10\), são \((A,a^2,b^2,H)\). A aplicação da aproximação real à classe prima está em [ClassesPrimas.md](ClassesPrimas.md).

O PARI/GP certifica posto exatamente 1 e torção \((\mathbb Z/2)^2\) nas duas curvas. Os limites inferior e superior de `ellrank` coincidem.

| \(k\) | Modelo \([a_1,a_2,a_3,a_4,a_6]\) | Ponto de ordem infinita devolvido por `ellrank` |
|---:|---|---|
| 9 | \((0,29,0,216,324)\) | \((-16,14)\) |
| 10 | \((0,32,0,260,400)\) | \((-18,16)\) |

O produto dos três fatores, sozinho, admite pontos cujas três razões individuais ainda não são quadrados. Para verificar progressões de verdade, use \(P_0=(0,2k)\) e os pontos \(P_0+2mG\) com o \(G\) da tabela. O mapa de descida por 2 preserva nesse cosseno as classes quadradas de \(x+2k,x+k,x+2\). Logo \(1+r=(x+2k)/(2k)\), \(1+2r=(x+k)/k\), \(1+kr=(x+2)/2\) são quadrados sempre que os três fatores são não nulos. O programa testa diretamente cada condição nos exemplos.

Para \(k=9\), em \(m=18\) resulta uma direção ímpar e primitiva, com \(a\) de 222 algarismos e \(b/a\approx1.007819832\). Para \(k=10\), em \(m=3\) temos \((a,b)=(883119105289,888388693921)\), ambos ímpares e primitivos, com \(b/a\approx1.005967019\). O exemplo menor \(m=1\) de \(k=10\) dá raízes \((41,85,113,239)\). Nesse caso \(C=2\cdot113^2-85^2=18313\) é primo, embora a direção \(113/85\) esteja longe da janela assintótica de um encontro real. Os dois exemplos próximos de uma direção unitária certificam as progressões e a paridade. Eles não afirmam que a forma restante seja um primo vezes um quadrado. [Verificador PARI/GP](conferir_progressao.gp)

Uma lista finita de condições locais apenas nessas progressões não exclui a direção estreita. Em cada primo fixado, exija que \(2mG\) esteja numa vizinhança suficientemente pequena da origem. A compacidade do grupo local permite impor todas essas exigências tornando \(m\) múltiplo de um só inteiro. No grupo real de componente conexa, os múltiplos de um ponto de ordem infinita são densos, mesmo após essa restrição. Assim há pontos da forma \(P_0+2mG\) com \(x>0\) arbitrariamente pequeno, com as três razões próximas de 1 também nos primos fixados. Isso permite manter \(a,b\) ímpares, e manter a forma restante como unidade quadrada nas primas fixadas. A condição global de que a forma restante tenha parte livre de quadrados prima continua adicional.

## Medida das janelas produzidas por uma aproximação cúbica

Fixe um irracional real \(\alpha\). Suponha que, para uma altura admissível \(B\), existe um inteiro \(m>0\) tal que, com constantes fixas positivas,
\[
u=\log B,\qquad \|m\alpha\|\asymp 1/u,\qquad m^2\ll u .
\tag{1}
\]
Aqui \(\|\cdot\|\) é a distância ao inteiro mais próximo. As alturas de (1) ficam, na variável \(v=\log u\), dentro de janelas cuja união tem medida no máximo \(V/3+O(\log V)\) até \(v=V\). A cota conta a medida ocupada mesmo quando vários \(m\) produzem a mesma fração racional reduzida.

Tome \(n\) como o inteiro mais próximo de \(m\alpha\), escreva \(m=jd\), \(n=ja\), com \(a/d\) reduzida. De (1), \(|\alpha-a/d|\ll m^{-3}\ll d^{-3}\). Ao longo de alturas não limitadas tanto \(m\) como \(d\) crescem. De fato, se \(m\) estiver limitado há uma distância positiva mínima \(\|m\alpha\|\). Se \(d\) estiver limitado, há apenas finitas frações reduzidas próximas de \(\alpha\) com esse denominador, de modo que a aproximação tampouco pode tender a zero. Pelo critério de Legendre, \(a/d\) é convergente em altura grande. Se \(Q\) é o denominador do convergente seguinte, então \((Q+d)^{-1}<|d\alpha-a|<Q^{-1}\). Como \(\|m\alpha\|=j|d\alpha-a|\), temos
\[
                  u\asymp Q/j,\qquad j^3\ll Q/d^2 .
\]
Em particular \(Q\gg d^2\). Tomando logaritmos, a janela necessária de \(v\) para esse convergente fica em
\[
        \left[\tfrac23(\log d+\log Q)-O(1),\ \log Q+O(1)\right].
\tag{2}
\]
As constantes podem ser substituídas por uma única constante fixa para todos os convergentes. Assim a lista de janelas depende apenas de \(\alpha\) e das constantes de (1).

Liste os convergentes com \(Q_i\gg d_i^2\) em ordem de denominadores e escreva \(v_i=\log Q_i\). Entre dois consecutivos nessa lista, \(d_i\ge Q_{i-1}\). Logo \(v_i\ge2v_{i-1}-O(1)\), e o início da janela \(i\) é pelo menos \(\tfrac23(v_i+v_{i-1})-O(1)\). Sua largura é no máximo \((v_i-2v_{i-1})/3+O(1)\). A soma das larguras completas até \(i\) é, por telescopagem, no máximo \(v_i/3+O(i)\). Há \(O(\log V)\) janelas completas até \(V\), e no máximo uma janela adicional que intersecta \([0,V]\), pois o início da janela seguinte é pelo menos \(2v_i-O(1)\). Na janela truncada, \(v_i\ge V-O(1)\), então a parte anterior a \(V\) tem comprimento no máximo \(V/3-2v_{i-1}/3+O(1)\) quando essa parte é não vazia. Com a soma das janelas anteriores obtemos \(V/3+O(\log V)\).

Para dois irracionais fixos, a união das duas famílias ocupa no máximo \(2V/3+O(\log V)\) até \(V\). A parte excluída só em \([V/4,V]\) tem comprimento pelo menos \(V/12-O(\log V)\). Cada família tem apenas \(O(1)\) janelas nesse trecho, pois os \(v_i\) crescem por um fator próximo de pelo menos 2 e ficam entre \(V/4-O(1)\) e \(3V/2+O(1)\) se a janela intersecta o trecho. Portanto existe, nesse trecho, um intervalo inteiro de alturas \(v\) de comprimento \(\gg V\) fora das duas famílias. A conclusão garante faixas arbitrariamente altas excluídas pela redução aos dois logaritmos elípticos. A prova não determina um limiar numérico para as constantes em (1).
