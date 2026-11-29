# Certificados por contagens e somas nos extremos

A verificação por âncoras confirma que 28 é o único valor positivo comum às três sequências até **1.076.827.466.918.224.266.822.406.709**, inclusive. Usa duas âncoras superiores e cinco inferiores além da verificação prévia até 1.076.827.307.225.469.958.184.320.139. Uma âncora guarda o corte inteiro \(x\), a contagem \(\pi(x)\) e a soma prima \(P(x)\). A verificação usa aritmética inteira e não gera a lista dos primos ou dos não primos internos. Duas varreduras encontraram zero somas primas triangulares numa faixa maior que contém os dois blocos abaixo. [Cobertura anterior](../cruzamentos-triangulares-primos/README.md) · [Varreduras](../cruzamentos-triangulares-primos/continuation-267.json) · [Certificado](certificate.json) · [Verificador](check_chords.py)

| Faixa superior | Prefixos | Pares na faixa com paridade | Pares na envoltória superior | Restantes |
|---|---:|---:|---:|---:|
| \((265393791432226,265393793432226]\) | 59.969 | 0 | 0 | 0 |
| \((265393791432226,265393811432226]\) | 601.720 | 18.486 | 9.183 | 0 |

O primeiro certificado exclui a própria triangularidade superior. No segundo, as quatro faixas inferiores induzidas pelas cinco âncoras bastam para excluir os 9.183 pares que passam no teste superior. O último valor primo do intervalo maior é \(1\,076\,827\,466\,918\,188\,237\,418\,480\,527\). O próximo triangular é \(T(46407487906979)\), que o excede por 36.029.403.926.183. A cobertura termina imediatamente antes desse triangular.

## Faixa afim obtida de dois extremos

Sejam \(T(t)=t(t+1)/2\) e \(C(B)=T(B)-P(B)\). Em um bloco de \(N\) parcelas crescentes numa progressão de passo \(w\), escreva a parcela de posição \(i=0,\ldots,N-1\) como \(L+w(i+z_i)\), com \(0\le z_0\le\cdots\le z_{N-1}\le R\). Aqui \(R\) é o número de posições livres na progressão. As somas inicial e final \(S_0,S_N\) determinam \(Z=\sum_i z_i\). Para um corte interno de posto \(k\), sejam \(S_k\) a soma até o corte e \(\bar z_-,\bar z_+\) as médias de \(z_i\) à esquerda e à direita. A diferença entre a corda das somas e a soma no corte é

\[
 S_0+\frac{k}{N}(S_N-S_0)-S_k
 =wk(N-k)\left(\frac12+\frac{\bar z_+-\bar z_-}{N}\right).
\]

Escreva \(r_j=T^{-1}(S_j)\), \(s=(r_N-r_0)/N\) e \(a(k)=r_0+sk\). O caráter quadrático de \(T\) dá exatamente

\[
 S_k-T(a(k))=k(N-k)
 \left(\frac{s^2-w}{2}-\frac{w(\bar z_+-\bar z_-)}{N}\right).
\]

Como \(0\le\bar z_+-\bar z_-\le R\), essa expressão pertence a um intervalo determinado só por \(k,N,R,w,r_0,r_N\). O mesmo vale em \(k=0,N\) com diferença zero. Para obter uma faixa de largura constante, usamos \(k(N-k)\le\lfloor N^2/4\rfloor\) e dividimos a diferença em massa por \((r_k+a(k)+1)/2\ge r_0+1/2\), mantendo o sinal de cada extremidade. No verificador, as duas raízes dos extremos são arredondadas para baixo com erro menor que \(2^{-81}\). O erro entre a corda exata e a arredondada está em \([0,2^{-81}]\). As cotas resultantes são racionais e orientadas para fora.

Para primos maiores que 2, use todas as posições ímpares admissíveis entre os cortes, isto é, \(w=2\). Se \(S_k=T(t)\), vale \(T(t)\equiv S_0+k\pmod2\). Em cada classe \(t\equiv r\pmod4\), a congruência fixa a paridade de \(k\). Assim basta contar pontos inteiros em quatro faixas afins, após substituir \(t=r+4v\) e \(k=2j+e\).

Para limites afins \(f(j)\le v\le g(j)\), o número exato de pontos é \(\sum_j(\lfloor g(j)\rfloor+\lfloor-f(j)\rfloor+1)\). Uma soma de pisos racionais usa o algoritmo de Euclides. Depois de tirar os quocientes do numerador de \(\sum_{i=0}^{n-1}\lfloor(ai+b)/m\rfloor\), suponha \(0\le a,b<m\) e escreva \(an+b=my+r\). Contar os pares \((i,j)\) com \(1\le j\le (ai+b)/m\) na ordem inversa dá \(\sum_{j=0}^{y-1}\lfloor(mj+r)/a\rfloor\). A soma vale zero se \(y=0\), inclusive quando \(a=0\). O custo de certificar uma faixa sem pontos é logarítmico no denominador das funções afins, em operações inteiras. Quando sobram pontos, bissecção no posto permite enumerá-los a partir da mesma contagem, sem percorrer cada posto do bloco.

## Paridade em duas retas e teste inferior

Na faixa menor, a faixa racional dá apenas dois valores possíveis de \(8378k-1465t\), \(-67986964742512940\) e \(-67986964742512939\). As duas retas possuem, respectivamente, os pontos inteiros \((765,46407484470254)\) e \((24237,46407484604485)\). Em ambos os pontos, \(S_0+k\) é par e \(T(t)\) é ímpar. A translação geradora \((1465,8378)\) muda simultaneamente as duas paridades. A exclusão vale, portanto, para toda a reta em cada caso. O verificador confere também esse certificado curto.

Para refinar os candidatos da faixa maior, o resíduo parcial \(z=\sum_{i<k}z_i\) obedece, com \(v=N-k\) e \(Z=Na+b\), a

\[
 \max(0,Z-vR)\le z\le ka+\max(0,b-v).
\]

As envoltórias de massa assim obtidas são crescentes no posto. Aplicamos ambas aos candidatos superiores. Para testar um valor \(Y=T(t)\) restante na faixa inferior, escolhemos o subbloco cujas somas extremas envolvem \(Y\). Nessa faixa usam-se \(w=1\), posto \(B-\pi(B)\) e soma \(C(B)\). Seja \(k\) o primeiro posto cuja envoltória superior \(U_k\) chega a \(Y\). Se \(Y<L_k\) para a envoltória inferior \(L_k\), todo prefixo inferior está a distância pelo menos \(\min(Y-U_{k-1},L_k-Y)\). As massas dos subblocos anteriores e seguintes estão fora dos dois extremos do subbloco selecionado, logo a mesma cota vale nelas. No bloco maior, os 9.183 candidatos ficam a pelo menos **89.893.936** de qualquer prefixo não primo. [Prova das envoltórias para progressões](../../ExactPrefixEnvelopes.md)

Os testes excluem blocos concretos uma vez fornecidas as somas e contagens exatas nas âncoras. Uma faixa mais larga pode conservar candidatos ou exigir novas âncoras. O resultado não decide a unicidade em altura ilimitada.

## Reprodução

```text
python -B test_chords.py
python -B check_chords.py certificate.json
python -B check_chords.py certificate.json --primesum PATH_TO_PRIMESUM --primecount PATH_TO_PRIMECOUNT
```

A primeira execução verifica 47.610 somas de pisos com coeficientes de ambos os sinais, 323 faixas afins e 1.020 modelos de subconjuntos ordenados. Ela verifica também que o cruzamento triangular primo 10 é excluído no lado inferior e que 28 é preservado. A segunda reproduziu os dois certificados em cerca de 3,5 segundos com Python 3.12 no Windows, a partir das âncoras gravadas. A terceira conferiu cada âncora pelas contagens de Gourdon e Deléglise–Rivat e pelas somas de Deléglise–Rivat e Lagarias–Miller–Odlyzko. São oito âncoras distintas entre os dois blocos, totalizando 16 avaliações de \(\pi\) e 16 de \(P\). Não há outras consultas na reprodução.
