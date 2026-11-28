"""Check the crossed-product obstruction with exact prime-prefix data."""

import argparse
from fractions import Fraction
import json
from math import factorial, gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def prime_flags(n):
    flags = bytearray(b"\x01") * (n + 1)
    flags[:2] = b"\x00\x00"
    for d in range(2, isqrt(n) + 1):
        if flags[d]:
            flags[d*d::d] = bytes((n-d*d)//d + 1)
    return flags


def triangle(n):
    return n * (n + 1) // 2


def crossed_products(p, y, u):
    w, v = y - p, y - u
    a, d = y * (v - p), w * v
    assert d - a == p * u
    if min(a, d) <= 0:
        return dict(p=p, Y=y, U=u, W=w, V=v, A=a, D=d, positive=False)
    common = gcd(a, d)
    x, z = isqrt(a // common), isqrt(d // common)
    equal = x*x == a // common and z*z == d // common
    dy, dw, q = gcd(u, y), gcd(u, w), gcd(v, p)
    coprime = gcd(p, y*u) == 1
    data = dict(p=p, Y=y, U=u, W=w, V=v, A=a, D=d, positive=True,
                same_class=equal, GCD=common, D0=dy, G0=dw, q=q, p_coprime_to_UY=coprime)
    if coprime:
        assert gcd(dy, dw) == 1 and u % (dy*dw) == 0
        assert common == dy*dw*q
        data["R0"] = u // (dy*dw)
    if u:
        data["rho_between_one_and_two_by_integer_bounds"] = p*p*u < 4*a and 4*d < 2*p*p*u
    if coprime and equal and u:
        assert gcd(x, z) == 1 and z > x > 0
        bottom, top = z-x, z+x
        if q == 1 and bottom < p:
            assert top % p == 0
            top //= p
        if q == p or bottom < p:
            assert top * bottom == data["R0"] and 2 % gcd(top, bottom) == 0
            data.update(root_x=x, root_y=z, factor_a=top, factor_b=bottom,
                        a_over_b=str(Fraction(top, bottom)))
    return data


def scan_small(limit):
    flags = prime_flags(2 * (limit + 1))
    selected = {11, 19, 97, 181, 1187, 3257}
    y, u, b = 0, 0, 1
    count, positive, eligible, multiples, equal = 0, 0, 0, 0, []
    rows = []
    for p in range(2, limit + 1):
        if not flags[p]:
            continue
        count += 1
        y += p
        while triangle(b) - u < y:
            b += 1
            if flags[b]:
                u += b
        c = triangle(b) - u
        assert not flags[b] and c - b < y <= c
        controls = crossed_products(p, y, u)
        if controls["positive"]:
            positive += 1
            if controls["p_coprime_to_UY"]:
                eligible += 1
                multiples += controls["q"] == p
            if controls["same_class"]:
                equal.append(p)
        if p in selected:
            t = (isqrt(8*y - 1) + 1) // 2
            assert triangle(t-1) < y <= triangle(t)
            rows.append(dict(**controls, B=b, t=t, C_B=c, T_t=triangle(t), source="exact Eratosthenes"))
    return dict(limit=limit, primes=count, positive=positive, p_coprime_to_UY=eligible,
                p_divides_block_among_coprime=multiples, equal_positive_classes=equal, selected=rows)


def verified_frontier(path):
    source = json.loads(path.read_bytes())
    assert source["complete"]
    rows = []
    for r in source["witnesses"]:
        p, b, y, u = r["p"], r["C"]["upper_index"], int(r["Y"]), int(r["P_B"])
        assert set(map(int, r["P_at_p_by_algorithm"].values())) == {y}
        assert set(map(int, r["P_at_B_by_algorithm"].values())) == {u}
        d = crossed_products(p, y, u)
        assert d["positive"] and d["p_coprime_to_UY"] and not d["same_class"]
        assert d["rho_between_one_and_two_by_integer_bounds"]
        assert 16*d["A"] > 7*p*p*u
        rows.append(dict(**d, B=b, source=path.name))
    return rows


def algebraic_controls():
    a = crossed_products(61, 453, 90)
    b = crossed_products(23, 98, 29)
    assert a["same_class"] and (a["q"], a["R0"], a["factor_a"], a["factor_b"]) == (1, 15, 5, 3)
    assert Fraction(1, 2-Fraction(a["factor_a"], a["factor_b"])) == a["R0"] // 5
    assert b["same_class"] and (b["q"], b["R0"], b["factor_a"], b["factor_b"]) == (23, 29, 29, 1)
    assert a["rho_between_one_and_two_by_integer_bounds"] and b["rho_between_one_and_two_by_integer_bounds"]
    return [a, b]


def explicit_constants():
    f = Fraction
    assert 31**5 > 5040**2
    assert sum(f(7, 2)**k / factorial(k) for k in range(11)) > 31
    assert sum(f(5)**k / factorial(k) for k in range(6)) > 90
    assert 2*(31-f(253, 100)) > f(7, 4)*(31+f(7, 4)-f(45, 100))
    assert f(19, 20)/(1+f(13, 310))*f(47, 50)**2 > f(4, 5)
    assert f(30, 31)*f(49, 50)**3 > f(9, 10)
    assert f(3**4, 2) < 118 and (f(3**6, 2)+3)/4 == f(735, 8) > 90


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=2_500_000)
    parser.add_argument("--frontier", type=Path, default=HERE / "margem_inteira_da_fronteira_verificado.json")
    parser.add_argument("--output", type=Path, default=HERE / "produtos_cruzados_do_salto_controles.json")
    args = parser.parse_args()
    assert args.limit >= 3257
    explicit_constants()
    small = scan_small(args.limit)
    p11, p19, p97, p181, p1187, p3257 = small["selected"]
    assert p11["A"] == 0 and p11["Y"] == p11["C_B"] == p11["T_t"] == 28
    assert p19["q"] == p181["q"] == p1187["q"] == 1 and p97["q"] == 97 and p3257["q"] == 3257
    assert p1187["U"] == 22039 and prime_flags(22039)[22039]
    assert all(not row["same_class"] for row in (p19, p97, p181, p1187, p3257))
    assert all(row["rho_between_one_and_two_by_integer_bounds"] for row in (p181, p1187, p3257))
    result = dict(small=small, frontier=verified_frontier(args.frontier), synthetic=algebraic_controls())
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"Checked {small['primes']} primes, three large witnesses and both synthetic branches")
