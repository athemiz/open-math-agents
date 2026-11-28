"""Verify the public certificates using standard Python; optionally recompute the prime sums."""
import argparse
import json
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from random import Random
from subprocess import check_output

from square_translate_sieve import obstruction


def check_data(path, primesum):
    rows = json.loads(path.read_text(encoding="utf8"))
    for row in rows:
        p, b, y, u = (row[k] for k in ("p","B","prime_sum","P_B"))
        assert p >= 2 and all(p % k for k in range(2,isqrt(p)+1))
        assert 1 < b and any(b % k == 0 for k in range(2,isqrt(b)+1))
        assert row["C_B"] == b*(b+1)//2-u and row["C_B"]-b < y <= row["C_B"]
        if primesum:
            for n, expected in ((p,y),(b,u),(b-1,u)):
                for method in ("--lmo","--deleglise_rivat"):
                    assert int(check_output([primesum,str(n),method,"-t1"])) == expected
        offsets = sorted((0,8*y,8*(y+u),4*p*(p+1)))
        assert offsets == row["offsets"]
        edge = 0, offsets.index(4*p*(p+1))
        for name, anchor, strong in (("translations", None, False), ("prime_anchor",(edge,-p),False),
                                     ("integer_centers",(edge,-p),True)):
            variables, system = obstruction(offsets,anchor,strong)
            cert = row[name]
            assert (len(variables),len(system.rows)) == (cert["variable_count"],cert["equation_count"])
            assert system.contradiction == cert["inconsistent_rows"]
            if cert.get("witness"):
                mask = rhs = 0
                for index, entry in zip(system.contradiction,cert["witness"],strict=True):
                    a, bbit, origin = system.rows[index]
                    assert (hex(a),bbit,list(origin)) == (entry["mask"],entry["bit"],entry["equation"])
                    mask, rhs = mask ^ a, rhs ^ bbit
                assert (mask,rhs) == (0,1)
        if p in (5,11,1327,8539,1207429,767241479):
            assert isqrt(8*y+1)**2 == 8*y+1
            assert (row["prime_anchor"]["inconsistent_rows"] is None) == (p==11)
        if p == 832747:
            assert row["integer_centers"]["inconsistent_rows"] is None
            assert all(pow((1+v)%p,(p-1)//2,p) in (0,1) for v in offsets)
            assert row["C_B"]-y == 28064
        for case in row.get("individually_solvable_triples",[]):
            shifts = [v for k,v in enumerate(offsets) if k!=case["omitted"]]
            roots = list(map(Fraction,case["roots"]))
            assert len(roots) == 3 and all(x.numerator%2 and x.denominator%2 for x in roots)
            assert all(r*r-roots[0]**2==v-shifts[0] for r,v in zip(roots,shifts))
    example = next(r for r in rows if r["p"] == 967)
    assert {c["omitted"] for c in example["individually_solvable_triples"]} == set(range(4))
    assert len(example["translations"]["witness"]) == 8
    print(f"{len(rows)} endpoint certificates and all four separate triples at 967 verified")


def check_constructed_points():
    rng = Random(212985)
    for _ in range(80):
        den = rng.choice((1,3,5,7,9,15,21))
        first = rng.choice((1,11,13,17,19,23))
        assert gcd(first,den)==1
        ns = [2*den*den*m + rng.choice((-1,1))*first for m in sorted(rng.sample(range(1,14),4))]
        ns.sort(key=abs)
        offsets = [(n*n-ns[0]**2)//den**2 for n in ns]
        signed = [n if n%4==den%4 else -n for n in ns]
        variables, system = obstruction(offsets)
        vector = 0
        for k,(i,j,f) in enumerate(variables):
            value = (signed[i]+signed[j])//2
            odd = value < 0 if f == -1 else False
            if f > 0:
                while not value % f:
                    value //= f
                    odd = not odd
            if odd:
                vector |= 1 << k
        assert all((a & vector).bit_count()%2 == b for a,b,_ in system.rows)
    print("80 actual rational translates satisfy all equations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", help="path to primesum 1.8")
    args = parser.parse_args()
    check_data(Path(__file__).with_name("square_translate_certificates.json"),args.primesum)
    check_constructed_points()
