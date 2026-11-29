"""Locate rank-ratio crossings analytically, then certify them in exact integers."""

import argparse
from functools import lru_cache
import json
import math
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "ranks-proporcionais"))
import anchor
import bracket


def li(x):
    u = math.log(x)
    term = 1.0
    terms = [0.5772156649015329, math.log(u)]
    for k in range(1, 250):
        term *= u / k
        terms.append(term / k)
    return math.fsum(terms)


def smooth(p):
    def count(x):
        return li(x) - li(2)

    def mass(x):
        return li(x*x) - li(4)

    target = mass(p)
    z = p / math.sqrt(math.log(p))
    for _ in range(8):
        diff = z*(z+1)/2 - mass(z) - target
        z -= diff / (z+0.5-z/math.log(z))
    i = count(p)
    return (z-count(z))/i, i, z


def initial(a, b):
    r = a/b
    left, right = r*r, r*r+5.0
    assert smooth(math.exp(left))[0] < r < smooth(math.exp(right))[0]
    for _ in range(45):
        mid = (left+right)/2
        if smooth(math.exp(mid))[0] < r:
            left = mid
        else:
            right = mid
    _, i, z = smooth(math.exp((left+right)/2))
    return round(i/b), round(z)


def exact(a, b, count, mass, out):
    if not __debug__:
        raise RuntimeError("Exact replay requires Python assertions.")
    g, lower = initial(a, b)
    upper_oracle = lru_cache(maxsize=16)(lambda x: anchor.tool(mass, x, "-d"))
    for _ in range(8):
        i, j = b*g, a*g
        p = anchor.tool(count, i, "-n")
        B = anchor.nonprime(lower, j, count)
        P = upper_oracle(p)
        C = B*(B+1)//2 - upper_oracle(B)
        step = -(P-C) // (b*p-a*B)
        print(a, b, g, "estimated rank steps", step, flush=True)
        if abs(step) < 250:
            point = dict(a=a, b=b, **bracket.row(a, b, g, p, B, P, C))
            rows = bracket.local(point, 1000)
            bracket.certify(a, b, rows, count, mass, "-d")
            out.write_text(json.dumps(dict(a=a, b=b, rows=rows), indent=2)+"\n",
                           encoding="utf-8")
            return
        g += step
        lower = B + round(a * step / (1-1/math.log(B)))
    raise ArithmeticError("Exact anchors did not converge.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--primecount", type=Path, required=True)
    parser.add_argument("--primesum", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    options = parser.parse_args()
    exact(options.a, options.b, options.primecount, options.primesum, options.out)
