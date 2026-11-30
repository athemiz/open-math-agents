# A altura no ramo \(P\ge50.000.001\) da exceção 31

Considere um encontro genuíno \(Y=T(t)=C(B)=P(p)\) na faixa aberta. Na exceção \(V_0=31\), \(R=31/16\) do teste quadrático aplicado a um dos dois vizinhos primos, escreva
\[
 h=B-t=gP,\quad J=B+t+1=gQ,\quad g=\gcd(h,J),\quad
 r=ca_0^2,\quad s=(62/c)b_0^2,\quad g=a_0b_0 .
\]
Aqui \(c\in\{1,2,31,62\}\), \(r<s\), \(\gcd(r,s)=1\), e \(a_0,b_0\) são ímpares. **O ramo \(P\ge50.000.001\) é impossível para os dois vizinhos.** O certificado usa as somas genuínas somente por meio das envoltórias explícitas de seus erros. [Redução da norma](../norma-do-candidato/CofatorDaNorma.md) · [Convenção e janela inicial](../norma-excepcional/NormaExcepcional31.md)

## Altura para uma razão conhecida

Escreva \(\rho=(s-r)^2/(4rs)\), \(L=\log B\), \(M=\log m\), com \(m\) o primo do passo, e \(k_0=32/31\). A envoltória fina dá
\[
 63.94541367<\rho<63.94541379,\qquad
 |Z(B)-Z_0(L)|<645\cdot10^{-12},\qquad
 |Z(m)-Z_0(M)|<543\cdot10^{-12}.
\]
Usamos \(Z(n)=T(n)/P(n)\) e \(Z_0\) o recíproco do polinômio de 24 termos em \(1/\log n\). A verificação racional desses erros usa as cotas explícitas de Fiori, Kadiri e Swidinsky. [Derivação e verificador da faixa fina](../intervalo-da-excecao/intervalo_da_excecao.py) · [Fiori, Kadiri e Swidinsky, Tabela 2 do suplemento](https://arxiv.org/src/2206.12557v1/anc/PrimeCountingTables.pdf#page=3)

Seja \(I\) a inversa de \(Z_0\) em \([64,70]\), \(e_B=645\cdot10^{-12}+10^{-20}\), \(e_m=543\cdot10^{-12}+2\cdot10^{-20}\) e \(e=10^{-20}\). As identidades da exceção fornecem, nos dois sinais,
\[
 |Z(B)-(\rho+1)|<e,\qquad |Z(m)-k_0(\rho+1)|<2e,
 \qquad |M-L-\tfrac12\log(k_0\rho)|<e.
\]
Para \(\rho\in[\rho_-,\rho_+]\), isso coloca \(L\) na interseção de
\[
\begin{aligned}
 &[I(\rho_-+1-e_B),\ I(\rho_++1+e_B)],\\
 &[I(k_0(\rho_-+1)-e_m)-\tfrac12\log(k_0\rho_+)-e,\
   I(k_0(\rho_++1)+e_m)-\tfrac12\log(k_0\rho_-)+e].
\end{aligned}
\]
Aplicamos bisseção racional à inversa, e a série logarítmica com resto geométrico ao logaritmo. Para exponenciar a interseção, calculamos \(e^{65.44932405}\) por Taylor com resto geométrico. Escrevendo \(L=65.44932405+d\), usamos \(1+d\le e^d\le1+d+d^2\) para \(|d|<10^{-3}\). Isso dá um intervalo inteiro de possíveis \(B\).

Para cada par fixo, a própria \(\rho\) é uma fração exata. Os quatro pares registrados na primeira análise, inclusive o de cofator 8139, dão interseções vazias com as margens finas. Com a margem mais larga de \(2.65\cdot10^{-9}\) nos dois cortes, três pares já deixam vazias ambas as progressões do determinante. O quarto, \((c,a_0,b_0)=(31,4401,278189)\), dá um ponto por sinal. Um viola a paridade de \(P+Q\), e o outro dá \(sQ-rP\equiv7\pmod{31}\). [Registro dos quatro pares](first-pairs.json)

Para \(g\) grande, cada progressão tem no máximo um ponto admissível por sinal. De fato, com \(r,s\) fixos, os pares da progressão variam por \((r,s)k\). A paridade fixa \(k\) módulo 2 e \(31\mid sQ-rP\) fixa \(k\) módulo 31, pois exatamente um de \(r,s\) é múltiplo de 31. A distância em \(B\) entre esses pontos é \(31g(r+s)>3906g^2\), usando \(rs=62g^2\) e \(s/r>257\). Para \(\rho\) fixa, a primeira envoltória dá largura em \(\log B\) menor que \(2e_B/.999<1.3\cdot10^{-9}\). Como \(B<2.66\cdot10^{28}\), a largura em \(B\) é menor que \(3.5\cdot10^{19}\). Assim, já para \(g\ge10^8\), nenhum sinal pode ter dois pontos que passem pelas duas congruências.

## Enumeração inteira por células da razão

Defina \(w=b_0/(c a_0)\), de modo que \(s/r=62w^2\). O programa gera células fechadas numa grade racional de passo \(10^{-17}\), cobrindo os \(w\) decorrentes da faixa de \(\rho\). A cada célula aplica a inversão acima. A relação exata entre \(Q/P\) e \(\rho\) tem o mesmo formato que a relação entre \(s/r\) e \(\rho\), com \(\rho\) substituído por \(\rho\pm m/U\), onde \(m/U<10^{-20}\). De fato
\[
 \frac{(Q-P)^2}{4PQ}=\frac{(2t+1)^2}{8U}=\rho\pm\frac mU.
\]
A inversa \(z\mapsto(\sqrt{z+1}+\sqrt z)^2\) tem derivada menor que 5 nessa faixa. Assim, em \(w\in[w_-,w_+]\), basta majorar \(Q/P\) entre \(62w_-^2-5\cdot10^{-20}\) e \(62w_+^2+5\cdot10^{-20}\). A identidade \(2B+1=g(P+Q)\) converte a célula em limites inteiros \(h_-\le h=gP\le h_+\).

Seja \(H\) o maior \(h_+\) nas células. Como \(P\ge P_*=50.000.001\), \(g=a_0b_0=c w a_0^2\le H/P_*\). Isso dá, em ordem \(c=1,2,31,62\), os tetos inteiros \(1.419.035.335\), \(1.003.409.508\), \(254.866.270\), \(180.217.667\) na malha de 64 células. Para cada \(a_0\) ímpar até o teto, os limites de \(b_0\) ímpar são obtidos por divisão inteira nos extremos globais de \(w\). Para cada par, o teste começa por \(\lceil h_-/g\rceil\le P\le\lfloor h_+/g\rfloor\) na célula própria, combinado com \(P\ge P_*\). A contagem de pares ímpares é reproduzida separadamente por somas de pisos e o algoritmo de Euclides.

O determinante e o primo do passo satisfazem
\[
 rQ-sP=16\varepsilon,\qquad sQ-rP=31m,
 \qquad \varepsilon\in\{-1,1\}.
\]
Para ambos os sinais, o programa inverte \(s\) módulo \(r\). A classe \(P\equiv-16\varepsilon s^{-1}\pmod r\) contém exatamente os \(P\) que dão \(Q\) inteiro. Nos pontos dessa progressão ainda exigimos paridade oposta de \(P,Q\), \(31\mid sQ-rP\) e \(m>0\) ímpar. Vale também \(D=PQ/62\equiv1\pmod8\), com \(\gcd(D,g)=1\) porque qualquer primo comum dividiria o passo primo \(m>B\) e o índice \(g\le B\). O uso de 128 bits nas divisões é exato. Casos com quociente maior do que 64 bits seriam registrados para reverificação com inteiros arbitrários.

## Resultado e reprodução

As duas malhas percorreram 1.428.764.391 denominadores ímpares e 1.911.417.797 pares ímpares. A classificação de cada malha ficou assim.

| Células | Janela inteira de \(P\) | Coprimos após esse teste | Pontos da progressão | Restantes |
|---:|---:|---:|---:|---:|
| 64 | 710.825.915 | 558.177.827 | 3 | 0 |
| 32 | 1.045.963.938 | 821.322.998 | 4 | 0 |

Em cada malha, todos os pontos da progressão tiveram \(P,Q\) pares, salvo o mesmo ponto que falhou módulo 31. Nenhuma malha precisou da reverificação para quocientes maiores que 64 bits. A segunda execução calcula cada limite de \(b_0\) por uma nova divisão. A primeira usa recorrência de quociente e resto. A reprodução em Python do primeiro milhão de raízes usa inteiros sem limite, inversão modular nativa e divisão direta. Ela confere também todas as rejeições das duas execuções completas. [Varredura de 64 células](full.json) · [Varredura de 32 células](full-32.json) · [Reprodução em Python](pilot-million.json)

~~~sh
python -B check_height.py --check first-pairs.json
python -B check_height.py --cells 64 --check cells.json
python -B check_height.py --cells 32 --check cells-32.json
go build -trimpath -o scan_height.exe scan_height.go
./scan_height.exe --cells cells.json --workers 4 > local-64.json
./scan_height.exe --cells cells-32.json --direct --workers 4 > local-32.json
python -B check_height.py --audit-scan cells.json local-64.json
python -B check_height.py --audit-scan cells-32.json local-32.json
python -B check_height.py --reference 1 1000000 --check pilot-million.json
~~~

O tratamento complementar de \(P\le50.000.000\) completa a cobertura da exceção 31. O resultado depende da condição quadrática no vizinho que define a exceção. [Certificado do ramo complementar](../centros-primitivos/CentrosPrimitivos.md)
