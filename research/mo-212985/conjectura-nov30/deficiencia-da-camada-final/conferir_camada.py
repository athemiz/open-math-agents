#!/usr/bin/env python3
"""Confere a obstrução de crivo truncado nos cortes genuínos arquivados."""

import json
from bisect import bisect_right
from itertools import accumulate
from math import gcd, isqrt, prod
from pathlib import Path


def primos_ate(limite):
    mascara = bytearray(b'\1') * (limite + 1)
    mascara[:2] = b'\0\0'
    for primo in range(2, isqrt(limite) + 1):
        if mascara[primo]:
            inicio = primo**2
            mascara[inicio::primo] = bytes((limite - inicio) // primo + 1)
    return [n for n, marcado in enumerate(mascara) if marcado]


def soma_segmentada(B, x, z):
    length = x - B - 1
    marcados = bytearray(b'\1') * length
    for primo in primos_ate(z):
        inicio = (-(B + 1)) % primo
        if inicio < length:
            marcados[inicio::primo] = bytes((length - 1 - inicio) // primo + 1)
    return sum(length - i for i, marcado in enumerate(marcados) if marcado)


def fator_candidato(z, maximo):
    roda = prod(p for p in (2, 3, 5, 7) if p <= z)
    return [a for a in range(z + 1, maximo + 1) if gcd(a, roda) == 1]


def deficiencia(fatores, x):
    acumuladas = list(accumulate(fatores, initial=0))
    soma = 0
    for i, a in enumerate(fatores):
        fim = bisect_right(fatores, (x - 1) // a)
        if fim <= i:
            break
        soma += (fim - i) * x - a * (acumuladas[fim] - acumuladas[i])
    return soma


def limiar(p):
    if p == 11:
        return 3
    faixa_sexta = p * (p.bit_length() - 1)**4 // 10**7
    h = 1
    while (h + 1)**6 <= faixa_sexta:
        h += 1
    return isqrt(p) - h


def conferir_linha(linha, vizinhos):
    B, t, p = (linha[chave] for chave in ('B', 't', 'p'))
    Y = t * (t + 1) // 2
    soma_inferior = int(linha['P_B'])
    E = linha['E']
    assert B * (B + 1) // 2 - soma_inferior == Y
    assert int(linha['P_p']) == Y + E
    assert int(linha['preceding_prime_sum']) == Y + E - p < Y
    D = Y - soma_inferior
    z = limiar(p)

    externos = {vizinho['lag']: vizinho for vizinho in vizinhos}
    u, v = (externos[lag]['q'] for lag in (-1, 1))
    assert u < p < v
    assert int(externos[-1]['prime_mass']) == Y + E - p
    assert int(externos[1]['prime_mass']) == Y + E + v
    assert 2 <= z <= B and z**2 >= B and z**3 >= v

    candidatos = fator_candidato(z, (v - 1) // (z + 1))
    genuinos = []
    if candidatos:
        divisores = primos_ate(isqrt(candidatos[-1]))
        genuinos = [a for a in candidatos if all(a % q for q in divisores if q * q <= a)]
    direto = p <= 10**7

    def testar(x, ajuste):
        K = deficiencia(candidatos, x)
        V = deficiencia(genuinos, x)
        assert 0 <= V <= K < x and V % 2 == 0
        R = (V - E) % x
        if direto:
            assert (soma_segmentada(B, x, z) + D + ajuste) % x == R
        return R, K

    Rp, Kp = testar(p, 0)
    exclui_centro = Rp % 2 != 0 or Rp > Kp
    exclui_vizinhos = None
    if B < u:
        Ru, Ku = testar(u, -p)
        Rv, Kv = testar(v, 0)
        assert 0 <= Kv - Ku
        exclui_vizinhos = (
            Ru % 2 != 0 or Rv % 2 != 0 or Ru > Ku or Rv > Kv
            or not 0 <= Rv - Ru <= Kv - Ku
        )
    if B in (1877617, 19124668901030):
        print(f'B={B} p={p} z={z} K={Kp} R={Rp}')
    return exclui_centro, exclui_vizinhos, direto


def main():
    raiz = Path(__file__).resolve().parents[2] / 'conjectura-nov29'
    catalogo = raiz / 'niveis-do-deficit/catalogo/catalog.json'
    vizinhos = raiz / 'duas-fatoracoes-reais/transported_witnesses.json'
    linhas = json.loads(catalogo.read_text(encoding='utf-8'))['rows']
    registros = json.loads(vizinhos.read_text(encoding='utf-8'))['records']
    por_corte = {registro['B']: registro.get('neighbors', []) for registro in registros}

    centrais = externos = diretos = 0
    for linha in linhas:
        central, exterior, direto = conferir_linha(linha, por_corte[linha['B']])
        assert central == (linha['E'] != 0)
        centrais += central
        externos += exterior is True
        diretos += direto
    assert len(linhas) == 20 and centrais == externos == 19 and diretos == 11
    print(f'{centrais} exclusões centrais | {externos} pelos vizinhos | {diretos} crivos diretos')


if __name__ == '__main__':
    main()
