"""Check all signed representatives in [-15,15] at archived lower coincidences."""

import json
from fractions import Fraction
from math import factorial
from math import gcd
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def data(filename):
    return json.loads((ROOT / filename).read_bytes())


def main():
    old = data("coverage_to_36200b.json")
    rows = data("cobertura_36t.json")["all_triangular_nonprime_pairs"]
    assert old["continuous_lower_cut"] == 36_200_000_000_000
    assert len(rows) == old["lower_pairs"] == 21
    observations = []
    for row in rows:
        b, t, y = row["Endpoint"], row["Index"], int(row["Sum"])
        assert y == t * (t + 1) // 2
        u = b * (b + 1) // 2 - y
        h, j = b-t, b+t+1
        assert h*j == 2*u and (h+j) % 2 == 1
        if u == 0:
            assert (b, t) == (1, 1)
            continue
        for r in range(-15, 16):
            k, residual = divmod(y-r, u)
            if residual == 0:
                observations.append((b,t,y,u,k,r))
                if 2*abs(r) <= k:
                    assert 8*r+1 == gcd(h,j)**2
    assert observations == [(9,7,28,17,2,-6), (9,7,28,17,1,11)]
    actual = next(row for row in data("auditoria_normas_a154587.json")["rows"] if row["Y"] == 5)
    assert (actual["B"], actual["p"], actual["U"]) == (4,3,5)
    n = 4*(actual["Y"] // actual["U"]) + 2
    f1, f2, f3 = 1, n, n*n-1
    assert ((f1+f2-1)//2, (f2+f3-1)//2) == (3,20)
    final_cut = 45_500_000_000_000
    assert sum(Fraction(63,2)**k/factorial(k) for k in range(71)) > final_cut
    assert final_cut > 4*89*Fraction(63,2)*4_000_000_000
    print(f"Checked {len(rows)} lower hits; signed classes {observations}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
