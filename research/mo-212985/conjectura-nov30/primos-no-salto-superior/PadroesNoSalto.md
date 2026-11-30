# Um primo da soma distingue todos os alvos de um salto

Seja \(p\) primo, \(W=P(p-1)\) e \(S=P(p)=W+p\), onde \(P\) é a soma dos primos até o argumento. Considere **todos** os índices \(t\) com \(W<T(t)\le S\), para \(T(t)=t(t+1)/2\). Tome o primeiro inteiro não primo \(B\) com \(C(B)\ge S\), contando 1 entre os não primos. Ponha \(U=P(B)\), \(A=8W+1,\ D=A+8U\), \(x_t=2t+1,\ y=2B+1\). Use os polinômios
\[
              F_t(r)=r^2+2x_t r+A,\qquad G(r)=r^2+2yr+D .
\]

Para cada \(p\) suficientemente grande, **uma só parcela prima \(r\) pode testemunhar simultaneamente todas as igualdades que falham no salto**. Para cada \(t\) com \(T(t)<S\) ela dá \((F_t(r)/p)=-1\). Se \(C(B)>S\), dá também \((G(r)/p)=-1\). Nas igualdades que realmente ocorrem os valores podem ser exigidos resíduos não nulos. Há muitas escolhas para \(r\), tanto entre os primos do prefixo inferior como entre as parcelas de \(P(p)\) depois de \(B\).

Mais precisamente, marque com um sinal arbitrário cada um dos \(m\) polinômios correspondentes às igualdades que falham, e exija sinal positivo para os demais. O número de primos \(r\in I\) com o padrão prescrito é
\[
                     (1+o(1))\,2^{-m}\#\{r\in I:r\ {\rm primo}\}.
\]
O erro relativo tende a zero uniformemente nos sinais, à medida que \(p\) cresce. Pode-se usar \(I=(B,2B]\) ou \(I=(p^{3/4+\epsilon},2p^{3/4+\epsilon}]\) para qualquer \(0<\epsilon<1/4\) fixo. O segundo intervalo está inteiramente abaixo de \(B\) em altura suficiente. Este critério usa o próprio módulo primo \(p\), e a escolha de uma parcela simultânea dispensa deslocamentos individuais dos polinômios.

## Aritmética do salto

A soma dos primos até \(p\) é assintótica a \(p^2/(2\log p)\). Todos os \(t\) acima são assintóticos a \(p/\sqrt{\log p}\), e o comprimento \(p\) do salto acomoda \(O(\sqrt{\log p})\) deles. Também \(B\sim p/\sqrt{\log p}\), pois \(C(B)\sim B^2/2\) e \(0\le C(B)-S<B\). Se \(t_*\) é o maior alvo, \(S-T(t_*)=O(t_*)\), enquanto \(T(B)-S=U+O(B)\) com \(U\sim B^2/(2\log B)\). Assim \(B>t_*\). Em particular, para todo par de alvos e em altura suficiente,
\[
                 0<x_t<y<p,\qquad y<x_t+x_{t'}<p.
\]
[Axler, expansão da soma dos primos](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

Módulo \(p\), \(F_t=(r+x_t)^2+8(S-T(t))\) e \(G=(r+y)^2+8(S-C(B))\). Cada diferença tem valor absoluto menor que \(p\). Portanto a redução do respectivo polinômio é um quadrado exatamente quando a igualdade inteira ocorre. Num encontro triplo existe também a identidade inteira \(F_t(r)=N(r+x_t+2\sqrt{2p})\) e a análoga para \(G\), com a norma tomada em \(\mathbb Q(\sqrt{2p})\). [Outras normas no mesmo salto](../formas-do-passo-terminal/NormasNoPrimoTerminal.md)

## Independência das raízes para todos os alvos

Retire os quadrados. Sobre o fecho algébrico de \(\mathbb F_p\), cada polinômio restante tem duas raízes simples. Para todo produto não vazio desses polinômios, alguma raiz **finita e não nula** tem multiplicidade ímpar. Basta mostrar que os conjuntos das raízes não nulas são linearmente independentes sob diferença simétrica.

Se \(A\ne0\), os \(F_t\) restantes têm pares disjuntos de raízes não nulas. Uma raiz comum anularia a diferença \(2(x_t-x_{t'})r\). Se \(D\ne0\), o par de \(G\) só poderia coincidir com a união de alguns desses pares se coincidisse com um único deles. Os polinômios mônicos seriam idênticos, impossível pois \(y\ne x_t\bmod p\). Para \(D=0\), \(G\) tem apenas uma raiz não nula e uma união desses pares tem tamanho par.

Se \(A=0\), cada \(F_t\) contribui apenas a raiz não nula \(-2x_t\). Para \(D=0\), a raiz \(-2y\) é diferente de todas elas. Para \(D\ne0\), as duas raízes de \(G\) não podem ser ambas dessas formas, pois pela soma das raízes seria necessário \(y\equiv x_t+x_{t'}\bmod p\). As desigualdades anteriores excluem isso. Os mesmos argumentos cobrem o caso em que \(G\) foi retirado por ser quadrado.

## Primos com um padrão prescrito

Para um produto não vazio \(H\) dos polinômios restantes, a raiz de multiplicidade ímpar fora de \(0,\infty\) impede que \(H(r)=c r^j h(r)^2\) como função racional sobre \(\mathbb F_p\). A estimativa de Fouvry, Kowalski e Michel para o caráter quadrático nos argumentos primos dá, para qualquer \(\eta<1/24\) positivo,
\[
 \left|\sum_{r\le Z,\ r\ {\rm primo}}\left(\frac{H(r)}p\right)\right|
    \ll_\eta (1+m)^{C_\eta} Z(1+p/Z)^{1/12}p^{-\eta/2}.
\]
O condutor é \(O(1+m)\); zeros de multiplicidade par eventualmente removidos alteram a soma por \(O(m)\) para \(Z<p\). A dependência em potência do condutor é importante quando o número de alvos cresce. [Fouvry–Kowalski–Michel, Teorema 1.5, Corolário 1.12 e Observação 1.4](https://people.math.ethz.ch/~kowalski/weights-over-primes.pdf)

Para \(Z=p^{3/4+\epsilon}\), tome \(\eta\) suficientemente próximo de \(1/24\). Então a estimativa poupa uma potência de \(p\) em relação a \(Z\), e para \(Z=B\) vale a mesma conclusão. Subtraia a soma até \(Z\) da soma até \(2Z\). Fora das raízes, o indicador do padrão é o produto de \((1+\sigma_H(H(r)/p))/2\) sobre os polinômios individuais. A soma dos módulos dos coeficientes da expansão é 1. O termo constante dá a massa de primos dividida por \(2^m\). Todos os demais termos juntos custam \(O_\epsilon(Zp^{-\delta_\epsilon}(1+m)^{C_\epsilon})\) para algum \(\delta_\epsilon>0\). Os \(O(1+m)\) primos que zeram algum polinômio custam \(O(1+m)\), incluindo as reduções quadradas retiradas. Como \(m=O(\sqrt{\log p})\), a economia em potência domina \(2^m\) e o logaritmo da contagem de primos. Isso prova a fórmula.

## Controles nas somas genuínas

O verificador percorre 22 saltos distintos dos dois catálogos. Em cada um dos 19 com \(B\ge100\) encontra tanto uma parcela abaixo de \(B\) como outra em \((B,2B]\) com o padrão completo. Por exemplo, para \(p=983,\ B=423\), nenhum dos dois alvos triangulares termina no salto, e a soma não prima coincide com \(P(983)\). Entre os 64 primos em \((423,846]\), 16 dão simultaneamente os sinais \((-1,-1,+1)\), incluindo 457. No controle \(p=1327\), a soma prima é triangular e o corte inferior passa dela; 9 dos 85 primos no intervalo dão o padrão \((-1,-1,+1,-1)\). [Verificador](conferir_padroes.py) · [Diagonais das duas somas](../../auditoria_normas_a154587.json) · [Cortes nos prefixos primos triangulares](../../upper-level-audit/results.json)

O argumento determina o comportamento dos testes, inclusive quando uma igualdade é exata. Para resolver a conjectura seria preciso obter uma obstrução em todo salto onde \(P(p)=C(B)\), sem pressupor que o último alvo triangular falha. [Padrões em blocos de cortes inferiores](BlocosDeCortes.md)
