#!/usr/bin/env python3
"""Confere a correção na tangente e a cota da roda para a faixa omitida."""

from bisect import bisect_right
from decimal import Decimal, localcontext
from itertools import accumulate
import json
from math import gcd, isqrt
from pathlib import Path

from conferir_camada import deficiencia, primos_ate, soma_segmentada


PRIMOS_DA_RODA = (2, 3, 5, 7)
RAIZ = Path(__file__).resolve().parents[2]
CATALOGO = RAIZ / "conjectura-nov29/niveis-do-deficit/catalogo/catalog.json"


def limiar(B, p):
    with localcontext() as contexto:
        contexto.prec = 50
        logp = Decimal(p).ln()
        h = int(((3 * logp + 4 * logp.ln()) / 10).exp() / 5)
    z = max(2, isqrt(B - 1) + 1, isqrt(p) - h)
    while z**3 < p:
        z += 1
    assert z <= B and z**2 >= B and z**3 >= p
    return z


def primos_segmentados(inicio, fim):
    if fim < inicio:
        return []
    marcados = bytearray(b"\1") * (fim - inicio + 1)
    for primo in primos_ate(isqrt(fim)):
        primeiro = max(primo**2, ((inicio + primo - 1) // primo) * primo)
        if primeiro <= fim:
            marcados[primeiro - inicio::primo] = bytes((fim - primeiro) // primo + 1)
    return [inicio + i for i, marcado in enumerate(marcados) if marcado]


def deficiencia_linear(primos, p, tangente):
    acumuladas = list(accumulate(primos, initial=0))
    soma = 0
    for i, a in enumerate(primos):
        fim = bisect_right(primos, tangente - a)
        if fim <= i:
            break
        soma += (fim - i) * p - a * (acumuladas[fim] - acumuladas[i])
    return soma


def deficiencia_omitida(fatores, p, tangente):
    acumuladas = list(accumulate(fatores, initial=0))
    soma = 0
    for i, a in enumerate(fatores):
        fim = bisect_right(fatores, (p - 1) // a)
        if fim <= i:
            break
        inicio = max(i, bisect_right(fatores, tangente - a))
        if inicio < fim:
            soma += (fim - inicio) * p - a * (acumuladas[fim] - acumuladas[inicio])
    return soma


def conferir(linha):
    B, t, p, E = (linha[chave] for chave in ("B", "t", "p", "E"))
    Y = t * (t + 1) // 2
    U = int(linha["P_B"])
    D = Y - U
    assert B * (B + 1) // 2 - U == Y
    assert int(linha["P_p"]) == Y + E and 0 <= E < p
    assert int(linha["preceding_prime_sum"]) == Y + E - p < Y
    assert p > B and p % 2 == 1

    z = limiar(B, p)
    tangente = isqrt(4 * p)
    ultimo_fator = (p - 1) // (z + 1)
    primos = primos_segmentados(z + 1, ultimo_fator)
    candidatos = [a for a in range(z + 1, ultimo_fator + 1)
                  if gcd(a, 210) == 1 or a in PRIMOS_DA_RODA]
    assert set(primos) <= set(candidatos)

    Vlin = deficiencia_linear(primos, p, tangente)
    Vfora = deficiencia_omitida(primos, p, tangente)
    K = deficiencia_omitida(candidatos, p, tangente)
    Ktotal = deficiencia(candidatos, p)
    assert 0 <= Vfora <= K <= Ktotal and Vfora + Vlin == deficiencia(primos, p)
    assert Vlin % 2 == Vfora % 2 == 0

    if p <= 50_000:
        pares = [(a, b) for i, a in enumerate(primos) for b in primos[i:] if a*b < p]
        assert Vlin == sum(p - a*b for a, b in pares if a + b <= tangente)
        assert Vfora == sum(p - a*b for a, b in pares if a + b > tangente)
    R = (Vfora - E) % p
    direto = p <= 10**7
    if direto:
        W = soma_segmentada(B, p, z)
        assert (W + D - Vlin) % p == R
    excluido = K < p and (R % 2 != 0 or R > K)
    print(f"B={B} p={p} z={z} H_int={isqrt(p) - z} V_lin={Vlin} V_omit={Vfora} "
          f"K_total={Ktotal} K_omit={K} R={R} excluido={int(excluido)} direto={int(direto)}")
    return excluido, direto, Vlin, Vfora, K, Ktotal, p


def main():
    if not __debug__:
        raise RuntimeError("Execute com as asserções habilitadas.")
    linhas = json.loads(CATALOGO.read_text(encoding="utf-8"))["rows"]
    resultados = [conferir(linha) for linha in linhas]
    assert len(resultados) == 20
    assert all(r[0] == (linha["E"] != 0) for linha, r in zip(linhas, resultados))
    print(f"{sum(r[0] for r in resultados)} exclusões | {sum(r[1] for r in resultados)} crivos diretos")
    print(f"V_lin > 0 em {sum(r[2] > 0 for r in resultados)} | V_omit > 0 em {sum(r[3] > 0 for r in resultados)}")
    print(f"roda reduzida em {sum(r[4] < r[5] for r in resultados)} | "
          f"K_total >= p > K_omit em {sum(r[5] >= r[6] > r[4] for r in resultados)} | "
          f"K_omit <= p/20 em {sum(20*r[4] <= r[6] for r in resultados)}")


if __name__ == "__main__":
    main()
