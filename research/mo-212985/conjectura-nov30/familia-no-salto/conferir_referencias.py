"""Find two distinct lifts per residue among genuine prime prefix sums."""

import json
from math import isqrt
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
ELL = 103_307


def primes_up_to(limit):
    yield 2
    odd = bytearray(b"\x01") * ((limit + 1) // 2)
    for p in range(3, isqrt(limit) + 1, 2):
        if odd[p // 2]:
            start = p*p // 2
            odd[start::p] = bytes((len(odd)-1-start)//p+1)
    for j in range(1, len(odd)):
        if odd[j]:
            yield 2*j+1


def covering_references(ell, limit):
    assert ell > 2 and all(ell % d for d in range(2, isqrt(ell)+1))
    first = [None] * ell
    second = [None] * ell
    missing = ell
    total = 0
    for i, v in enumerate(primes_up_to(limit), 1):
        total += v
        a = total % ell
        if first[a] is None:
            first[a] = (v, total)
        elif second[a] is None and (total-first[a][1]) % (ell*ell):
            second[a] = (v, total)
            missing -= 1
            if missing == 0:
                return list(zip(first, second)), (i, v, a, total)
    raise ValueError(f"{missing} residues still need a second lift after {limit}")


def witness(refs, ell, s):
    pair = refs[s % ell]
    assert pair[0][1] % ell == s % ell == pair[1][1] % ell
    assert (pair[0][1]-pair[1][1]) % (ell*ell)
    return next((v, w) for v, w in pair if (s-w) % (ell*ell))


def jacobi(a, n):
    assert n > 0 and n % 2
    a %= n
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def earlier_jacobi(s, shift, p):
    w = 0
    for v in primes_up_to(min(10_000, p-1)):
        w += v
        m = s-w
        odd = m // (m & -m)
        for center in (8*s+1, 8*(s+shift)+1):
            base = center-8*m
            if jacobi(center, base) == -1:
                assert jacobi(center, odd) == -1
                return v
    raise ValueError(f"No early Jacobi witness for S={s}")


def main():
    refs, last = covering_references(ELL, 50_000_000)
    assert len(refs) == ELL
    for residue, (first, second) in enumerate(refs):
        assert first[1] % ELL == second[1] % ELL == residue
        assert (second[1]-first[1]) % (ELL*ELL)
    assert last == (1_466_774, 23_313_793, 29_017, 16_520_566_416_031)
    print(f"All residues have two distinct lifts: final (index, prime, residue, sum) = {last}")
    rows = json.loads((ROOT / "auditoria_normas_a154587.json").read_bytes())["rows"]
    assert len(rows) == 13
    for row in rows:
        B, S = row["B"], row["Y"]
        X, V = 8*S+1, (2*B+1)**2
        if S == 28:
            assert X == 15**2 and V == 19**2
            continue
        assert pow(X, (ELL-1)//2, ELL) == ELL-1
        v, w = witness(refs, ELL, S)
        m = S-w
        assert m % ELL == 0 and m % (ELL*ELL)
        assert (X-8*m) % ELL == X % ELL
        j = earlier_jacobi(S, row["U"], row["p"])
        print(f"B={B}, p={row['p']}, reference={v}, earlier={v < row['p']}, Jacobi={j}")
    lower = json.loads((ROOT / "conjectura-nov29/niveis-do-deficit/catalogo/catalog.json").read_bytes())["rows"]
    assert len(lower) == 20
    choices = [earlier_jacobi(int(r["P_p"]), r["t"]+1, r["p"]) for r in lower if r["B"] != 9]
    print(f"Earlier adjacent-center Jacobi witnesses for the 19 positive excesses: {choices}")


if __name__ == "__main__":
    main()
