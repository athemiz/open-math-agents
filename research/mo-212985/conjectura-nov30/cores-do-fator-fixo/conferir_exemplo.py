#!/usr/bin/env python3
"""Verifica as contas locais da classe 241 × 5881."""

from math import gcd, isqrt


def primo(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def legendre(a, p):
    residuo = pow(a, (p - 1) // 2, p)
    return -1 if residuo == p - 1 else residuo


def conferir_carater(p, raiz_3, raiz_10, produto, sinal):
    assert raiz_3**2 % p == 3 and raiz_10**2 % p == 10
    assert (1 + raiz_3) * (3 + raiz_10) % p == produto
    assert legendre(produto, p) == sinal


def conferir_lambda(p, r):
    d = p * r
    assert 63**2 + d == 10 * 377**2
    assert 229**2 + 2 * d == 27 * 327**2
    tabela = (
        (7, (0, 1, 2, 1), (4, 4), 1),
        (p, (1, 0, 97, 168), (172, 65), 1),
        (r, (1, 0, 967, 4353), (4222, 15), -1),
    )
    for ell, (h, t, s, z), (tan_1, tan_2), sinal in tabela:
        assert (s**2 + d * t**2 - 10 * h**2) % ell == 0
        assert (z**2 + 2 * d * t**2 - 27 * h**2) % ell == 0
        assert s % ell and z % ell
        assert (63 * s - d * t - 3770 * h) % ell == tan_1
        assert (229 * z + 2 * d * t + 8829 * h) % ell == tan_2
        assert tan_1 and tan_2
        if ell == 7:
            assert d % 7 and sinal == 1
        else:
            assert d % ell == 0 and d % ell**2
            assert legendre(tan_1 * tan_2, ell) == sinal


def conferir_tangentes(p, r, n, outro, ponto, tabela):
    u, v, h0 = ponto
    assert gcd(u, v, h0) == 1
    assert u**2 - r * v**2 == n * h0**2

    for ell, (z, y, x), (tan_1, tan_2) in tabela:
        assert (y**2 - r * (z**2 - n)) % ell == 0
        assert (x**2 - (z**2 - outro)) % ell == 0
        if ell == r:
            assert y == 0 and z % ell and x % ell
            assert (z**2 - n) % ell == 0
        else:
            assert z == 1 and x % ell and y % ell

        assert (u * z - v * y - n * h0) % ell == tan_1
        assert (z - x) % ell == tan_2
        assert tan_1 and tan_2
        if ell == 7:
            assert p * r % 7
        else:
            assert (p * r) % ell == 0 and (p * r) % ell**2
            assert legendre(tan_1 * tan_2, ell) == 1


def main():
    p, r = 241, 5881
    assert primo(p) and primo(r) and p * r == 1417321
    for q in (p, r):
        assert q % 8 == 1
        assert legendre(3, q) == legendre(5, q) == 1
    assert legendre(r, p) == legendre(p, r) == 1
    assert legendre(7, p) == -1 and legendre(7, r) == 1
    conferir_carater(p, 56, 97, 157, -1)
    conferir_carater(r, 1451, 967, 2881, 1)
    conferir_lambda(p, r)

    conferir_tangentes(p, r, 20 * p, 27 * p, (-3554, 4, 51), (
        (7, (1, 5, 2), (2, 6)),
        (p, (1, 45, 240), (122, 2)),
        (r, (185, 0, 1760), (2364, 4306)),
    ))
    conferir_tangentes(p, r, 27 * p, 20 * p, (-1311, -3, -16), (
        (7, (1, 2, 2), (5, 6)),
        (p, (1, 45, 240), (29, 2)),
        (r, (2491, 0, 2369), (2389, 122)),
    ))
    u, v = 4538507421, 307373911969992
    assert v and v**2 == u * (u + 7 * p * r) * (u + 27 * p * r)
    print(f'd={p * r} | (F,U)=-1 | (tau_C,U)=+1 | (tau_H,U)=+1')


if __name__ == '__main__':
    main()
