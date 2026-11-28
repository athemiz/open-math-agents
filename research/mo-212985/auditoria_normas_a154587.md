# Normas dos 13 encontros positivos do verbete A154587

Conferi os 13 valores positivos registrados no verbete e seus extremos \(Y=P(p)=C(B)\), onde \(B\) é o primeiro índice que atinge \(Y\). Deléglise–Rivat e Lagarias–Miller–Odlyzko deram as mesmas somas \(P(p)\) e \(U=P(B)\). Deléglise–Rivat também conferiu \(P(p-1)=Y-p\) e \(P(B-1)=U\). O PARI certificou a primalidade de \(p\), a composição de \(B\) e todos os fatores das normas. [Registro oficial de A154587](https://github.com/oeis/oeisdata/blob/main/seq/A154/A154587.seq), [Dados conferidos](auditoria_normas_a154587.json)

Com \(S=Y-U\) e \(N=8S+1\), **nove normas não admitem representação integral**, três admitem representações que erram o corte real, e 28 recupera exatamente \((t,B)=(7,9)\). A tabela dá um primo inerte de valoração ímpar como testemunha em cada caso sem representação.

| \(Y\) | \(p\) | \(B\) | Resultado ou testemunha na norma |
|---:|---:|---:|:---|
| 5 | 3 | 4 | Uma classe, corte mais próximo 3 |
| 28 | 11 | 9 | Duas classes, corte 9 atingido |
| 71.208 | 967 | 414 | \(11^1\) |
| 74.139 | 983 | 423 | Duas classes, corte mais próximo 575 |
| 9.260.197.734 | 482.593 | 142.511 | \(11^1\) |
| 12.374.540.078 | 561.199 | 164.637 | \(5^5\) |
| 7.574.780.746.329 | 15.592.813 | 4.031.808 | \(323509^1\) |
| 11.101.148.723.618 | 18.991.039 | 4.878.612 | \(3^1\) |
| 102.581.905.748.236 | 59.735.051 | 14.793.444 | \(229^1\) |
| 3.325.997.869.054.417 | 357.198.967 | 83.961.758 | \(5^1\) |
| 2.886.018.916.559.052.244.845 | 388.702.976.989 | 77.569.266.495 | Quatro classes, corte mais próximo 109.106.376.935 |
| 46.437.379.006.448.216.748.610 | 1.600.816.664.717 | 310.800.308.114 | \(13^1\) |
| 120.197.329.614.203.475.099.994 | 2.597.969.646.739 | 499.848.655.087 | \(3^1\) |

## Representações e distância até o corte

O PARI certificou a ordem máxima de \(\mathbb Q(\sqrt2)\) com `bnfcertify` e achou as classes de soluções de \(u^2-2z^2=N\) com `bnfisintnorm`. Um fator inerte \(\ell\equiv3,5\pmod8\) de valoração ímpar impede a norma. Na ausência desse fator, o número de classes é \(\prod(1+v_\ell(N))\) sobre os primos decompostos, pois o número de classes de ideais é um. Os resultados devolvidos pelo PARI foram conferidos com esse produto e com a normalização que exige \(u>0\) e \(0\le3z<2u\).

Cada corte positivo com \(t'<B'\) tem \(z>0\); como \(u^2>2z^2\) e \(u+z=2t'+1>0\), também tem \(u>0\). Essas soluções vêm das representações normalizadas multiplicadas por potências não negativas de \(3+2\sqrt2\), descartando \(z=0\). A paridade vem de \(N\equiv1\pmod8\). As fórmulas
\[
 t'=(u+z-1)/2,\qquad B'=(u+2z-1)/2,
 \qquad 2T(t')-T(B')=S
\]
dão cortes estritamente crescentes em cada órbita. Para a distância exata, bastou passar pelo último corte anterior a \(B\) e pelo primeiro posterior em cada órbita. Para 5, 74.139 e 2.886.018.916.559.052.244.845, as menores distâncias são respectivamente 1, 152 e 31.537.110.440. Em 5, a norma é 1 e o representante reduzido \((1,0)\) começa com corte degenerado. A primeira translação admissível dá \((t',B')=(2,3)\). Em 28, a representação \((u,z)=(11,4)\) dá \((t',B')=(7,9)\) de saída.

Como \(T(B)=Y+U\), um corte com \(B'=B\) satisfaz \(2T(t')=S+T(B)=2Y\). A igualdade do corte é, portanto, equivalente ao teste triangular exato. A enumeração mede a perda de informação na condição mais fraca de existência da norma.

## Teste pelas estimativas na faixa em que valem

Para cada corte de norma \(b=B'\ge905238547\), verifiquei se a soma imposta \(\widetilde U=T(b)-T(t')=(T(b)-S)/2\) pode satisfazer as duas cotas polinomiais de Axler para \(P(b)\). Com \(w=\log b\), essas cotas são \(F_{3/10}(w)<2\widetilde U/b^2<F_{53/40}(w)\), onde \(F_c(w)=w^{-1}+(2w^2)^{-1}+(2w^3)^{-1}+cw^{-4}\). O logaritmo é limitado por frações racionais. Como \(F_{53/40}(20)<1/4\) e \(w>20\) na faixa, necessariamente \(\widetilde U/T(b)<1/4\), isto é, \(T(b)<2S\). Isso rejeita toda a cauda das órbitas acima de um teto inteiro. [Axler, teoremas 1.1 e 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf)

Entre os três erros de corte, apenas o maior tem \(B\) na faixa das duas estimativas. As quatro órbitas começam em \(B'=109106376935,190592929764,231748507455,385774190948\). Todas começam acima do teto \(105138808834\), embora o corte real \(77569266495\) passe as duas cotas. Isso elimina a norma como aproximação ao corte nesse exemplo, mesmo ao permitir qualquer soma inferior compatível com Axler. Para os cortes reais de 5 e 74.139, o teste decisivo foi a distância inteira.

## Reprodução

Com Python 3.10 ou posterior, `primesum` e PARI/GP, execute `python auditoria_normas_a154587.py --primesum CAMINHO_PRIMESUM --gp CAMINHO_GP`. O auxiliar `auditoria_normas_diadicas.py` fornece a normalização exata e as cotas racionais de logaritmo. [Fonte do verificador](auditoria_normas_a154587.py), [Auxiliar](auditoria_normas_diadicas.py)
