# Representações da soma dos primos extremos

Use os índices de um possível segundo acerto \(P(p)=C(B)=T(t)\). Seja
\(r\) o primeiro primo depois de \(B\), e ponha \(N=p+r\),
\(m=\pi(p)-\pi(B)\), \(S=P(p)-P(B)\) e \(K=mN/2-S\). Escreva
\(g=\gcd(S,m)\), \(A=S/g\), \(k=K/g\) e \(d=m/g\).
Assim \(dN=2(A+k)\) e \(\gcd(A,d)=1\).
Se \(a,b\) são primos distintos do bloco \((B,p]\), com \(a\mid K\) e
\(b\mid S\), então \(a,b>m\) e as mesmas divisibilidades valem para \(k,A\).
Em particular \(\gcd(d,ab)=1\). [Cotas para o bloco](MediaNoIntervaloPrimo.md)

## Rigidez e o teste exato

Para \(\ell\ge1\) e \(h_\ell=\gcd(d,2\ell)\), suponha
\[
2\ell\max(A,k)<ab h_\ell.
\tag{1}
\]
Então \(\ell N=bc+ae\) com inteiros \(c,e\ge0\) existe se e somente se
\(d\mid2\ell\). Quando existe, a única representação é estritamente positiva:
\[
c=\frac{2\ell}{d}\frac{A}{b},\qquad e=\frac{2\ell}{d}\frac{k}{a}.
\tag{2}
\]
De fato, qualquer representação dá
\(D=d bc-2\ell A=2\ell k-d ae\). O inteiro \(D\) é múltiplo de \(a\), de
\(b\) e de \(h_\ell\), logo é múltiplo de \(ab h_\ell\). Como
\(-2\ell A\le D\le2\ell k\), a condição (1) implica \(D=0\).
De \(d\mid2\ell A\) resulta \(d\mid2\ell\). Reciprocamente (2) sempre
produz uma representação quando \(d\mid2\ell\), inclusive fora da faixa.
A versão mais curta troca \(h_\ell\) por 1 e dispensa \(\gcd(d,ab)=1\).

Também há teste exato fora de (1). Ponha \(u=A/b\), \(v=k/a\). Cada
representação equivale a um inteiro assinado \(j\) com
\[
-2\ell A\le jab\le2\ell k,\qquad ja\equiv-2\ell u\pmod d.
\tag{3}
\]
As coordenadas são \(c=(2\ell u+ja)/d\) e \(e=(2\ell v-jb)/d\).
A primeira congruência garante a segunda: somando os numeradores com
pesos \(b,a\), obtém-se \(2\ell(A+k)=d\ell N\), e \(a\) é invertível
módulo \(d\).

## Consequências para os prefixos reais

Num eventual segundo acerto, \(S=T(B)-2P(B)\) dá
\(2S=B^2+B-4P(B)<B^2\), pois \(z_B=T(B)/P(B)<\log B\) dá \(4P(B)>B\).
Também \(2K<B^2\): da prova das cotas, \(m<1.01p/w\) e
\(K/m<0.8p/w\), onde \(w=\log B>31\) e \(p<1.05B\sqrt w\).
Como \(ab>B^2\), temos \(2g\max(A,k)<ab\). Além disso,
\(0<k/d=K/m<r/2\le a/2\), e \(k\ge a\), logo \(d>2\).
Em particular \(N\) fica fora do semigrupo \(b\mathbb N+a\mathbb N\).

O teste vale para **todo divisor positivo \(\ell\) de \(m\)**. Com efeito,
\(\ell\mid gd\) e \(\ell\mid g\ell\) dão
\(\ell\mid g\gcd(d,\ell)\mid gh_\ell\), provando (1) pela cota de
\(2g\max(A,k)\). Outra prova: em \(mN=2S+2K\), a representação
\((2S/b,2K/a)\) tem coordenadas menores que \(a,b\), respectivamente,
e é única por redução módulo \(a,b\). Cada representação de \(\ell N\)
escala por \(m/\ell\) para essa representação e força (2).
O menor divisor positivo de \(m\) cujo múltiplo de \(N\) é representável
é \(d/\gcd(d,2)\). Fora dos divisores de \(m\), pode haver um múltiplo
representável mais cedo, como mostra o primeiro controle abaixo.

O módulo Lean verifica a rigidez, o teste de existência e a unicidade
com positividade, nas duas faixas. Também verifica o teste para todos os
divisores da contagem e a exclusão de \(N\) dadas as desigualdades acima.
[Prova Lean](RigidezDaRepresentacaoDaMedia.lean)

## Controles em blocos reais

Nos onze pares exatos auditados \(P(p)=C(B)\) com duas pontas distintas,
o único caso em que \(K\) tem fator primo no bloco é \(B=83\,961\,758\),
com fator \(252\,072\,809\). O único caso em que \(S\) tem fator primo
no bloco é \(B=499\,848\,655\,087\), com fator \(2\,412\,520\,078\,763\).
Esses casos são distintos. [Auditoria](audit_prime_block_divisors.py) ·
[Fatorações](prime_block_divisors.json)

Um crivo de Eratóstenes até \(p=100\,000\) encontrou 113 ocorrências de
pares \((a,b)\), com \(a\ne b\), em cortes canônicos inexatos que satisfazem os testes de tamanho
\(m<r<p\) e \(p/2<\mu<(p+r)/2\). Dois controles completos:

| \(B\) | \(r\) | \(p\) | \(m\) | \(A\) | \(k\) | \(d\) | \(a\) | \(b\) | \(P(p)\) | \(C(B)\) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 395 | 397 | 911 | 79 | 51125 | 541 | 79 | 541 | 409 | 64615 | 64720 |
| 5629 | 5639 | 15959 | 1120 | 750109 | 5821 | 70 | 5821 | 14153 | 13921570 | 13925809 |

- Para \(p=911\), o limite sem \(h_\ell\) cobre \(\ell\le2\). A primeira
  representação vem em \(\ell=23\), quando \(d\nmid2\ell\), fora também da
  faixa ampliada. Temos \(23\cdot1308=18\cdot409+42\cdot541\). O primeiro
  múltiplo compatível com \(d\mid2\ell\) é \(79\cdot1308=250\cdot409+2\cdot541\),
  único pela faixa ampliada.
- Para \(p=15959\), o limite sem \(h_\ell\) cobre \(\ell\le54\). A primeira
  representação é \(35\cdot21598=53\cdot14153+5821\). O valor em \(\ell=70\)
  está só na faixa ampliada e duplica os coeficientes. A primeira
  representação com \(d\nmid2\ell\) é em \(\ell=127\), fora de ambas as faixas,
  com coeficientes \((26,408)\).

Os representantes foram também enumerados diretamente para cada evento
acima, testando todos os valores possíveis de \(c\). Nos dois controles, as
somas das pontas também foram recompostas por Deleglise–Rivat e LMO, e as
contagens por Gourdon e Deleglise–Rivat.
[Verificador](verificar_rigidez_da_media.py) ·
[Resultados](rigidez_da_media_controles.json)
