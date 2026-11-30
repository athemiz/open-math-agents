# Uma janela mais estreita para o possível cofator 31

No caso excepcional dos prefixos anterior ou posterior, as duas somas primas fixam a razão \(\rho=u^2/(8V)\) no intervalo

\[
 63.94541367<\rho<63.94541379 .
\]

A classe dos candidatos e a definição de \(Z_0\) são as do certificado anterior. A melhoria usa estimativas numéricas incondicionais de \(\vartheta\) nas alturas dos dois índices. [Redução e estimativa anterior](../norma-excepcional/NormaExcepcional31.md) · [Fiori, Kadiri e Swidinsky, definição 5](https://arxiv.org/pdf/2206.12557#page=5) · [Tabela suplementar 2](https://www.cs.uleth.ca/~fiori/Docs/PrimeCountingTables.pdf#page=3)

Escreva \(Z(n)=T(n)/P(n)\), \(L=\log B\), \(M=\log m\) e \(k=32/31\). A estimativa anterior coloca \(65.44932<L<65.44933\) e \(\lvert M-L-\frac12\log(k\rho)\rvert<10^{-20}\), portanto \(67.54<M<67.56\). Para limitar \(Z-Z_0\) em cada janela, repita a soma parcial desde \(e^{45}\), agora subdividida nos logaritmos inteiros indicados no programa. No último segmento de \(e^j\) a \(e^z\) há uma melhoria simples. A estimativa por integração de \(s/\log s\) dá a parcela

\[
 \frac{2\epsilon_j}{(2-1/j)z}\big(1-e^{-2(z-j)}z/j\big)
\]

no erro da soma prima normalizada \(2P(e^z)e^{-2z}\). Para \(l\le z\le h\), o fator entre parênteses é no máximo \(1-(1-(h-j)/10)^{20}l/j\). Isto segue de \(e^{-2d}\ge(1-d/10)^{20}\) para \(0\le d<10\). Nos segmentos completos bastam os mesmos limites superiores do certificado anterior com as constantes da nova tabela.

Ao inverter a soma normalizada, o erro de \(Z\) é menor que \(645\cdot10^{-12}\) no índice inferior e \(543\cdot10^{-12}\) no superior. A soma dos erros de inversão de \(Z_0\), incluindo as correções dos índices, é menor que \(1189\cdot10^{-12}\). As avaliações racionais nos extremos propostos para \(\rho\) ultrapassam esse raio, uma de cada lado de zero. [Cálculo com arredondamentos para fora](intervalo_da_excecao.py)
