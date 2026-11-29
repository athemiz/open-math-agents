# Auditoria inversa das direções até 8.000

Para $\epsilon=10^{-8}$, o verificador enumera primeiro $(s,a)$ com $5a<s\le 8000$. Em seguida recupera o intervalo de inteiros $b$ por raízes inteiras, usando a comparação dos dois recíprocos. A execução lê a lista de referência para comparar o resultado final. Para cada sobrevivente, verifica que o seu intervalo inteiro para $B$ fica contido na janela já varrida das somas primas genuínas. [Verificador](reverse_grid.py) · [Resultado](reverse-8000.json) · [Janelas verificadas](../windows.json)

A varredura enumerou 5.955.980 pares $(s,a)$. A faixa por raízes e a primitividade deixaram 4.334.101 triplas, das quais 24.534 passaram pelo crivo logarítmico de largura $.032$. A inversão com `bounded_error` deixou exatamente as seis direções da lista de referência. O segundo teste preservou as seis e verificou que os intervalos inteiros auditados são subintervalos estritos das respectivas janelas já verificadas.

## Faixa segura antes do filtro analítico

Escreva $u=b-a$ e $\tau=\epsilon/(1-2\epsilon)$. Nas coordenadas reais escaladas do alvo e do corte inferior temos $a_0=a+\alpha$, $b_0=b+\beta$, com $|\alpha|,|\beta|\le\tau u$. A desigualdade $(t+1/2)/(B-t)>58$ vem de $Y/P(B)>29$ e de $Y/P(B)<(2t+1)/(4(B-t))$. Então $a+\tau u\ge a_0>58(b_0-a_0)\ge58(1-2\tau)u$. Usamos $a\ge57u$ e, como $u\ge1$, $a\ge57$. A condição $5a<s$ vem da separação superior $p/B>\sqrt{28}$, com margem para o erro de grade. [Cotas das duas somas genuínas](../../../PrimitiveCofactor.md)

Ponha $K_p=a_0^2/s^2$, $K_B=1-a_0^2/b_0^2$, $R_p=s^2/a^2$ e $R_B=b^2/(b^2-a^2)$. Para $d=\tau/57$, o erro relativo em $R_p$ é no máximo $3d$. Como $s\le8000$ e $a\ge57$, seu erro absoluto é menor que $10^{-4}$. Para o outro recíproco, fatoramos $b_0^2-a_0^2=(b_0-a_0)(b_0+a_0)$. Os erros relativos dos dois fatores são no máximo $2\tau,d$. O erro relativo de $K_B^{-1}/R_B$ fica limitado por

\[
 \frac{2\tau+(3+d+2\tau)d}{(1-2\tau)(1-d)}<3\tau.
\]

Como $R_B<b/u\le a+1<1601$, segue $|K_B^{-1}-R_B|<10^{-4}$. O programa verifica as duas comparações com frações exatas.

As cotas para os recíprocos deslocam os dois logaritmos em $[.49,.521]$. A razão dos centros dá $\log(p/B)=\log(s/b_0)+e$ com $0\le e<10^{-13}$. Como $|\log(b_0/b)|\le2d$, temos

\[
 |R_p-R_B-\log(s/b)|<.031+2\cdot10^{-4}+2d+10^{-13}<.032.
\]

Também $b<s\le8000<e^{10}$, portanto $R_p-11<R_B<R_p+1$. Essas desigualdades se invertem em

\[
 \frac{a^2(s^2+a^2)}{s^2}< b^2 <
 \frac{a^2(s^2-11a^2)}{s^2-12a^2}.
\]

O crivo aplica os extremos estritos por `isqrt`, a primitividade e a faixa $|R_p-R_B-\log(s/b)|<.032$ por uma grade inteira de logaritmos.

## Comparação numérica

A etapa de precisão reutiliza `bounded_error` e a inversão da auditoria de escala para os intervalos de $K_p,K_B$. O segundo teste também usa a cota `error(low,high)` das escalas e intersecta os recintos válidos para $\log B$. Para conferir a cobertura pelas janelas já varridas, o programa usa exponenciais decimais com recintos exteriores. As varreduras de soma prima do estudo principal são um certificado separado. [Auditoria de escala anterior](../../escala-do-complemento/auditoria/AuditoriaPrimitiva.md)

A partir desta pasta, `python -B reverse_grid.py --out reverse-8000.json` refaz a comparação. A lista `../directions.json` e as janelas `../windows.json` são as referências padrão.
