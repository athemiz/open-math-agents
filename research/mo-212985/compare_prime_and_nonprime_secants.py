"""Compare chords in the two true prefix sequences using integer arithmetic."""

from argparse import ArgumentParser
from collections import Counter
from itertools import accumulate, combinations
from json import dumps, loads
from math import gcd, isqrt
from pathlib import Path
from bisect import bisect_left


HERE = Path(__file__).resolve().parent


def sign(n):
    return (n > 0) - (n < 0)


def chord_side(r0, r1, r2, x, z):
    """Sign of the chord minus the middle ordinate for sqrt(radicand)."""
    a = (x+z)**2*r1 - z*z*r0 - x*x*r2
    if a <= 0:
        return 1
    return sign(4*x*x*z*z*r0*r2-a*a)


def rational_bracket(r, bits=96):
    scaled = r << (2*bits)
    lo = isqrt(scaled)
    return lo, lo + (lo*lo != scaled)


def control_overlaps(points):
    signs, joint = Counter(), Counter()
    smallest = None
    for s, m, e in combinations(points, 3):
        j0,j1,j2 = (v["B"]-v["pi_B"] for v in (s,m,e))
        k0,k1,k2 = (v["pi_p"] for v in (s,m,e))
        x,z = j1-j0,j2-j1
        u,v = k1-k0,k2-k1
        determinant = u*z-v*x
        j = x + z
        p = s["p"]
        assert determinant % gcd(j, u+v) == 0
        assert -j*j*(e["B"]-s["B"]) < 4*p*determinant
        assert 4*p*e["p"]*determinant < j*j*e["B"]*(e["p"]-p)
        rad = [8*a["Y"]+1 for a in (s,m,e)]
        low = chord_side(*rad,x,z)
        high = chord_side(*rad,u,v)
        for left,right,actual in ((x,z,low),(u,v,high)):
            (l0,h0),(l1,h1),(l2,h2) = map(rational_bracket,rad)
            lower = right*l0 + left*l2 - (left+right)*h1
            upper = right*h0 + left*h2 - (left+right)*l1
            if actual > 0:
                assert lower > 0
            elif actual < 0:
                assert upper < 0
            else:
                assert lower <= 0 <= upper
        if low < high:
            assert determinant > 0
        if low > high:
            assert determinant < 0
        joint[f"{low},{high}"] += 1
        signs[sign(determinant)] += 1
        item = (abs(determinant), [item["B"] for item in (s,m,e)], determinant)
        if smallest is None or item < smallest:
            smallest = item
    return {"points":len(points), "rank_determinant_signs":dict(sorted(signs.items())),
            "chord_signs_lower_upper":dict(sorted(joint.items())),
            "least_absolute_rank_determinant":smallest}


def control_upper_cuts():
    limit = 2_100_000
    flags = bytearray([1])*(limit+1)
    flags[:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    primes = [n for n in range(2,limit+1) if flags[n]]
    sums = list(accumulate(primes))
    rows = []
    for width in (100,1000,10000,100000,500000,1000000):
        signs = Counter()
        uniform = 0
        for start in range(1_000_000,1_080_001,10000):
            left,right = (bisect_left(primes,b) for b in (start,start+width))
            outcomes = [chord_side(8*sums[left]+1,8*sums[i]+1,8*sums[right]+1,
                                   i-left,right-i) for i in range(left+1,right)]
            uniform += min(outcomes) == 1
            signs.update(outcomes)
        rows.append({"nominal_span":width, "windows":9, "strictly_below_everywhere":uniform,
                     "interior_signs":dict(sorted(signs.items()))})
    return rows


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("--data",type=Path,default=HERE/"prime_nonprime_overlap_levels.json")
    args.add_argument("--upper",type=Path,default=HERE/"alturas_lineares_dos_prefixos.json")
    args.add_argument("--output",type=Path,default=HERE/"prime_and_nonprime_secants.json")
    cfg = args.parse_args()
    known = loads(cfg.data.read_bytes())["known"]["points"]
    recorded = loads(cfg.upper.read_bytes())["rows"]["prime"]
    exact = Counter()
    for s,m,e in combinations(recorded,3):
        k0,k1,k2 = (r["prime_counts"][0] for r in (s,m,e))
        h = (k1-k0)*(e["t"]-s["t"])-(k2-k0)*(m["t"]-s["t"])
        assert chord_side(*(8*r["value"]+1 for r in (s,m,e)),k1-k0,k2-k1) == sign(h)
        exact[sign(h)] += 1
    results = {"exact_overlaps":control_overlaps(known), "triangular_prime_prefixes":len(recorded),
               "upper_integral_triple_signs":dict(sorted(exact.items())),
               "ordinary_upper_windows":control_upper_cuts()}
    cfg.output.write_text(dumps(results,indent=2)+"\n",encoding="utf8")
    print(dumps(results))


if __name__ == "__main__":
    main()
