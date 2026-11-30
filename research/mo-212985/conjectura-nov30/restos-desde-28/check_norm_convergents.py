"""Certify each modular root of a primitive positive norm by one convergent."""

import json
from math import gcd, isqrt
from pathlib import Path


def root_certificate(n, m, r):
    """Return (small multiplier, a, b) with norm(a + b*alpha) = multiplier*m."""
    assert n >= 3 and m > 0 and 0 <= r < m and (r*r-n*r+1) % m == 0
    disc = n*n-4
    floor_sqrt = isqrt(disc)
    offset, divisor = 2*r-n, 2*m
    prev_x, x = 0, 1
    prev_y, y = 1, 0
    index = 0
    while True:
        quotient = (offset + floor_sqrt + int(divisor < 0)) // divisor
        prev_x, x = x, quotient*x+prev_x
        prev_y, y = y, quotient*y+prev_y
        if index % 2 == 1 and y*y > m:
            break
        offset = quotient*divisor-offset
        new_divisor, rem = divmod(disc-offset*offset, divisor)
        assert rem == 0 and new_divisor != 0
        divisor = new_divisor
        index += 1
    a, b = m*x-r*y, y
    multiplier, rem = divmod(a*a+n*a*b+b*b, m)
    assert rem == 0 and 1 <= multiplier <= n and gcd(x,y) == 1
    return multiplier, a, b


def has_coordinate_sum(n, a, b, target):
    """Check |a_j - b_j| = target in the orbit under the norm-one unit."""
    assert target > 0 and a*a+n*a*b+b*b > 0
    if 2*a+n*b < 0:
        a, b = -a, -b
    for step in (-1, 1):
        u, v = a, b
        while True:
            difference = u-v
            if abs(difference) == target:
                return True
            if step*difference < -target:
                break
            if step == 1:
                u, v = -v, u+n*v
            else:
                u, v = n*u+v, -u
    return False


def small_norms(n, limit):
    # Positive primitive norms reduce to one pair of like signs (including zero).
    norms = set()
    for a in range(isqrt(limit//(n+2))+1):
        for b in range(a, isqrt(limit)+1):
            m = a*a+n*a*b+b*b
            if m > limit:
                break
            if gcd(a,b) == 1:
                norms.add(m)
    return norms


def check():
    checked = 0
    for n in range(3, 24):
        limit = 450
        norms = small_norms(n, limit)
        for m in range(1, limit+1):
            represented = False
            for r in range(m):
                if (r*r-n*r+1) % m:
                    continue
                c, a, b = root_certificate(n,m,r)
                checked += 1
                if c == 1:
                    represented = True
                    assert gcd(a,b) == 1
                    u, v = a, b
                    for _ in range(4):
                        u, v = -v, u+n*v
                        if u != v:
                            assert has_coordinate_sum(n,a,b,abs(u-v))
            assert represented == (m in norms)
    E = 727163149
    root_disc = 29879893
    roots = sorted({((43+s)*pow(2,-1,E)) % E for s in (root_disc,-root_disc)})
    assert len(roots) == 2
    multipliers = [root_certificate(43,E,r)[0] for r in roots]
    assert all(c != 1 for c in multipliers)
    archive = (Path(__file__).resolve().parents[2]
               / "conjectura-nov29/intersecoes-distantes/certificate.json")
    rows = json.loads(archive.read_bytes())["baseline"]["hits"]
    row = next(row for row in rows if row["p"] == 59735051)
    B, Y = row["b"], row["y"]
    X, H, n = 8*Y+1, 2*B+1, 61
    U = B*(B+1)//2-Y
    m = X-2*(n-2)*U
    left, right = 349, 38412934033
    assert all(all(q%v for v in range(2,isqrt(q)+1)) for q in (left,right))
    assert (B, U, gcd(X,U), m, H) == (14793444,6841094339054,1,left*right,29586889)
    rs = [5560786861983,8114217653826,5291896323752,7845327115595]
    assert len({(r%left,r%right) for r in rs}) == 4
    assert len({r%left for r in rs}) == len({r%right for r in rs}) == 2
    pairs = [(-165971809,-2638115,5046794,310492549),
             (-310492549,-5046794,2638115,165971809)]
    for r, expected in zip(rs,[7,1,1,7]):
        c,a,b = root_certificate(n,m,r)
        assert c == expected
        if c == 1:
            assert not has_coordinate_sum(n,a,b,H)
            values = []
            for target in (-H,H):
                u,v = a,b
                if 2*u+n*v < 0:
                    u,v = -u,-v
                while u-v < target:
                    u,v = n*u+v,-u
                while -v-(u+n*v) > target:
                    u,v = -v,u+n*v
                values.extend((-v-(u+n*v),u-v))
            assert tuple(values) == pairs.pop(0)
    assert not pairs
    # P(3)=C(4)=5: norm 1 is available at n=6, but the required sum 9 is absent.
    c,a,b = root_certificate(6,1,0)
    assert c == 1 and not has_coordinate_sum(6,a,b,9)
    # The known triple also satisfies a positive-norm choice: k=6, n=8.
    # X=225, U=17, m=225-2*6*17=21.
    assert any(has_coordinate_sum(8,a,b,19) for r in range(21)
               if (r*r-8*r+1)%21 == 0
               for c,a,b in [root_certificate(8,21,r)] if c == 1)
    print(f"{checked} modular-root certificates checked. Large real example: "
          f"roots {roots}, positive multipliers {multipliers}.")


if __name__ == "__main__":
    check()
