"""Certify the simultaneous cubic residue obstruction on both sides of B=564."""

import argparse
import json
from math import gcd, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "formas-dos-dois-saltos"))
from mixed_forms import roots


def primes_up_to(limit):
    bits = bytearray([1]) * (limit + 1)
    bits[:2] = bytes(2)
    for s in range(2, isqrt(limit) + 1):
        if bits[s]:
            bits[s*s::s] = bytes((limit-s*s)//s + 1)
    return [s for s in range(2, limit+1) if bits[s]]


def load_groups():
    data = json.loads((HERE / "generators.json").read_bytes())
    groups = {}
    for row in data:
        d, l = row["d"], row["support"]
        u, v = int(row["trace"]), int(row["coefficient"])
        norm, remainder = divmod(u*u - d*v*v, 4)
        assert not remainder and (u-v) % 2 == 0
        if l == 1:
            assert norm == 1
        else:
            assert abs(norm) == l**4 and gcd(gcd((u-v)//2, v), l) == 1
        groups.setdefault(d, {})[l] = (u, v)
    assert {d: sorted(row) for d, row in groups.items()} == {
        1262873: [1,2], 1284377: [1,2,1361]}
    return groups


def values_mod(group, root, ell):
    values = {}
    for support,(u,v) in group.items():
        a, b = (u + v*root) % ell, (u - v*root) % ell
        if support == 1:
            values[support] = a * pow(2, -1, ell) % ell
        else:
            values[support] = a * pow(b, -1, ell) % ell
    return values


def independent_units(groups):
    witnesses = {}
    for d, group in groups.items():
        for ell in primes_up_to(2000):
            if ell % 3 != 1:
                continue
            possible = roots(d, ell)
            if len(possible) == 2:
                u, v = group[1]
                val = (u+v*possible[0])*pow(2,-1,ell) % ell
                char = pow(val, (ell-1)//3, ell)
                if char != 1:
                    witnesses[d] = [ell, possible[0], char]
                    break
    assert witnesses.keys() == groups.keys()
    return witnesses


def inspect(ell, C, groups):
    if ell % 3 != 1 or (6*1327*1361*C*1262873*1284377) % ell == 0:
        return None
    roots_c = roots(C, ell)
    if len(roots_c) != 2:
        return None
    c = roots_c[0]
    report = {}
    for d, group in groups.items():
        roots_d = roots(d, ell)
        if len(roots_d) != 2:
            return None
        a = roots_d[0]
        base = values_mod(group, a, ell)
        if any(pow(v,(ell-1)//3,ell) != 1 for v in base.values()):
            return None
        ratio = (c+a)*pow(c-a,-1,ell) % ell
        symbol = pow(ratio, (ell-1)//3, ell)
        if symbol == 1:
            return None
        report[d] = dict(radical_root=a, generator_residues=base,
                         target_ratio=ratio, target_cubic_symbol=symbol)
    return dict(ell=ell, trace_root=c, fields=report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", type=int)
    args = parser.parse_args()
    actual = primes_up_to(1361)
    Y, U = sum(actual[:-1]), sum(s for s in actual if s <= 564)
    assert actual[-2:] == [1327,1361] and Y == 516*517//2 == 133386 and U == 25800
    assert 563*564//2-U < Y < 564*565//2-U
    C = 8*(Y+U)+1
    assert C == 1273489 and (C-8*1327, C+8*1361) == (1262873,1284377)
    assert 1262873 == 19*66467 and 1284377 == 97*13241 and C == 7*181927
    assert all(all(k % j for j in range(2,isqrt(k)+1))
               for k in (7,19,97,13241,66467,181927))
    assert pow(1262873, (1327-1)//2, 1327) == 1326
    assert pow(1284377, (1361-1)//2, 1361) == 1
    groups = load_groups()
    noncubes = independent_units(groups)
    for center, z in ((8*28+1,15),(8*(28+17)+1,19)):
        assert z*z == center
        for radicand, norm in ((center-8*11,22), (center+8*13,-26)):
            assert (z*z-radicand)//4 == norm
    witness = 146983
    assert all(witness % d for d in range(2,isqrt(witness)+1))
    candidates = primes_up_to(args.search) if args.search is not None else [witness]
    for ell in candidates:
        result = inspect(ell, C, groups)
        if result:
            print(json.dumps(dict(unit_noncubes=noncubes, witness=result), indent=2))
            return
    raise ValueError("no witness in the requested range")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
