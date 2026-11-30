"""Check the four-field collision criterion using genuine lower-pair data."""

import json
from math import gcd, isqrt
from pathlib import Path


def square(n):
    return isqrt(n) ** 2 == n


def four_fields(centers, p, q):
    assert len(centers) == 2 and 2 < p < q
    assert all(c % 8 == 1 and gcd(c, p*q) == 1 and not square(c)
               for c in centers)
    collisions = []
    for shift in (-8*p, 8*q):
        a, b = (c + shift for c in centers)
        assert min(a, b) > 0 and not any(map(square, (a, b)))
        for c in centers:
            if square(c*a*b):
                collisions.append((c, shift))
    return collisions


def main():
    archive = Path(__file__).resolve().parents[2] / "conjectura-nov29"
    catalog = json.loads((archive / "niveis-do-deficit/catalogo/catalog.json").read_bytes())
    nearby = json.loads((archive / "duas-fatoracoes-reais/transported_witnesses.json").read_bytes())
    refs = {r["B"]: r for r in nearby["records"] if "neighbors" in r}
    both, exceptions = [], []
    for row in catalog["rows"]:
        B, t, p, U, S = (int(row[k]) for k in ("B", "t", "p", "P_B", "P_p"))
        assert t*(t+1)//2 == B*(B+1)//2-U
        lo, hi = refs[B]["neighbors"]
        q = int(hi["q"])
        assert (lo["lag"], hi["lag"]) == (-1, 1)
        assert int(lo["prime_mass"]) == S-p and int(hi["prime_mass"]) == S+q
        centers = (8*S+1, 8*(S+U)+1)
        if any(square(c) or gcd(c, p*q) != 1 or square(c-8*p) or square(c+8*q)
               for c in centers):
            exceptions.append(B)
            continue
        assert four_fields(centers, p, q) == []
        both.append(B)
    assert exceptions == [9] and len(both) == 19 and 34 in both and 160 in both
    # Algebraic control in which the target ratio at the first predecessor
    # already belongs to the second predecessor's norm-one S-unit group.
    assert four_fields((89, 2993), 7, 11) == [(89, -56)]
    print("Unobstructed four-field Kummer construction:", both)
    print("Outside the stated hypotheses:", exceptions)
    print("Checked a prescribed collision with primes 7 and 11.")


if __name__ == "__main__":
    main()
