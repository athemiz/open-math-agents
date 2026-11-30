"""Primitive mixed forms made from the two actual neighboring prime prefixes."""

import json
from math import gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
HISTORY = HERE.parents[1] / "conjectura-nov29"


def roots(a, p):
    """Square roots modulo an odd prime, in increasing order."""
    a %= p
    if a == 0:
        return (0,)
    if pow(a, (p - 1) // 2, p) != 1:
        return ()
    odd = p - 1
    s = 0
    while odd % 2 == 0:
        odd //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) == 1:
        z += 1
    c = pow(z, odd, p)
    t = pow(a, odd, p)
    r = pow(a, (odd + 1) // 2, p)
    while t != 1:
        i = 1
        w = t * t % p
        while w != 1:
            w = w * w % p
            i += 1
        assert i < s
        b = pow(c, 1 << (s - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        s = i
    assert r * r % p == a
    return tuple(sorted({r, p - r}))


def representations(N, p, q):
    xs = roots(N * pow(q, -1, p), p)
    ys = roots(N * pow(p, -1, q), q)
    x_bound, y_bound = isqrt(N // q), isqrt(N // p)
    pairs = []
    for residue in xs:
        for x in range(residue, x_bound + 1, p):
            y2, rem = divmod(N - q * x * x, p)
            y = isqrt(y2)
            if rem == 0 and y * y == y2 and gcd(x, y) == 1:
                pairs.append([x, y])
    return dict(roots_p=xs, roots_q=ys, bound_x=x_bound, bound_y=y_bound,
                primitive=sorted(pairs))


def inputs():
    rows = json.loads((HISTORY / "niveis-do-deficit/catalogo/catalog.json").read_bytes())["rows"]
    nbrs = json.loads((HISTORY / "duas-fatoracoes-reais/transported_witnesses.json").read_bytes())
    nexts = {k["B"]: k["neighbors"][1] for k in nbrs["records"] if "neighbors" in k}
    return [(r, nexts[r["B"]]) for r in rows]


def evaluate(r, neighbor):
    B, t, p = (int(r[key]) for key in ("B", "t", "p"))
    U, Y, W = (int(r[key]) for key in ("P_B", "target", "preceding_prime_sum"))
    q, Z = int(neighbor["q"]), int(neighbor["prime_mass"])
    assert neighbor["lag"] == 1 and Z - W == p + q
    assert 2 * Y == t * (t + 1) == B * (B + 1) - 2 * U
    x, y = 2 * t + 1, 2 * B + 1
    g = gcd(x, y)
    H, J = (B - t) // g, (B + t + 1) // g
    E = W + p - Y
    assert 0 <= E < p and gcd(H, J) == 1 and (H - J) % 2 == 1
    a1, a2 = 8 * W + 1, 8 * (W + U) + 1
    b1, b2 = 8 * Z + 1, 8 * (Z + U) + 1
    Ns = q * a1 + p * b2, q * a2 + p * b1
    M, d = p + q, q - p
    assert Ns == (q * x*x + p * y*y + 8*M*E, q * y*y + p * x*x + 8*M*E)
    A, D = M * (H*H + J*J), 2 * d * H * J
    baseline = gcd(A, D)
    expected = baseline * (2 if (A // baseline) % 2 == (D // baseline) % 2 else 1)
    assert expected == gcd(A-D, A+D)
    odd_prediction = gcd(M, H*J) * gcd(d, H*H + J*J)
    assert expected // (expected & -expected) == odd_prediction // (odd_prediction & -odd_prediction)
    gcd_ok = gcd(*Ns) == g*g*expected
    reports = []
    for N in Ns:
        if N % (g*g):
            reports.append(None)
        else:
            reports.append(representations(N // (g*g), p, q))
    return dict(B=B, t=t, p=p, q=q, g=g, E=E, mixed=Ns, actual_gcd=gcd(*Ns),
                true_hit_gcd=g*g*expected, gcd_ok=gcd_ok, forms=reports)


def main():
    rows = [evaluate(r, n) for r, n in inputs()]
    survivors = [row["B"] for row in rows if all(f and f["primitive"] for f in row["forms"])]
    assert survivors == [9]
    assert rows[0]["forms"][0]["primitive"] and [15,19] in rows[0]["forms"][0]["primitive"]
    assert [19,15] in rows[0]["forms"][1]["primitive"]
    for p in (3, 5, 7, 11, 13, 17, 29, 41, 193, 257):
        for a in range(p):
            assert roots(a,p) == tuple(i for i in range(p) if (i*i-a) % p == 0)
    for p,q in ((3,5),(7,11),(11,13)):
        for N in range(1,1024):
            brute = [[x,y] for x in range(isqrt(N//q)+1) for y in range(isqrt(N//p)+1)
                     if q*x*x+p*y*y==N and gcd(x,y)==1]
            assert representations(N,p,q)["primitive"] == brute
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
