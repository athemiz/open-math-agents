"""Check the signed interpolation formula on every recorded triple of integral cutoffs."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from json import dumps, loads
from math import gcd
from pathlib import Path


HERE = Path(__file__).resolve().parent


def triangle(t):
    return t*(t+1)//2


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--points", type=Path, default=HERE/"alturas_lineares_dos_prefixos.json")
    parser.add_argument("--coverage", type=Path, default=HERE/"cobertura_36t.json")
    parser.add_argument("--output", type=Path, default=HERE/"triangular_cut_determinants.json")
    args = parser.parse_args()
    table = loads(args.points.read_bytes())["rows"]["nonprime"]
    anchors = loads(args.coverage.read_bytes())["all_triangular_nonprime_pairs"]
    assert [(r["n"], r["t"], r["value"]) for r in table] == [
        (r["Endpoint"], r["Index"], int(r["Sum"])) for r in anchors]
    for r in table:
        assert r["prime_counts"] == [r["n"]-r["j"]]*2 and r["value"] == triangle(r["t"])
    signs = Counter()
    closest = None
    tested = 0
    positive_first = 0
    finite_tests = 0
    for left, right in combinations(table, 2):
        j = right["j"]-left["j"]
        dt = right["t"]-left["t"]
        q = right["n"]-left["n"]-j
        d = gcd(j, dt)
        D = dt*dt-j*j
        if left["n"] >= 4:
            F = 2*max(q-2, 0)**2
            bound = max(abs(F-D), abs(2*j*q-F-D))
            finite_tests += int(j*bound < 4*d*(2*left["t"]+1))
        for mid in table:
            if not left["n"] < mid["n"] < right["n"]:
                continue
            x = mid["j"]-left["j"]
            z = j-x
            q1 = mid["n"]-left["n"]-x
            q2 = q-q1
            p0, p1, p2 = (triangle(r["n"])-r["value"] for r in (left, mid, right))
            L1 = p1-p0-q1*left["n"]
            R2 = q2*right["n"]-p2+p1
            # Mnum = x*z*M. This scaling avoids all rational divisions.
            Mnum = j*z*(2*L1-q1*(q1+1)) + j*x*(2*R2-q2*(q2-1))
            h = x*dt-j*(mid["t"]-left["t"])
            star_num = z*left["t"]+x*right["t"]
            assert h % d == 0 and h == star_num-j*mid["t"]
            assert h*(star_num+j*(mid["t"]+1)) == Mnum-x*z*D
            assert 4*(2*left["t"]+1)*abs(h)*x*z <= j*abs(Mnum-x*z*D)
            if left["n"] >= 4:
                assert x*z*F <= Mnum <= x*z*(2*j*q-F)
                assert 4*d*(2*left["t"]+1) <= j*bound or h == 0
                positive_first += 1
            signs[(h>0)-(h<0)] += 1
            if h:
                item = (abs(h)//d, left["n"], mid["n"], right["n"], h, d)
                if closest is None or item < closest:
                    closest = item
            tested += 1
    data = {"points": len(table), "triples": tested, "triples_with_first_cut_at_least_4": positive_first,
            "determinant_signs": {str(s): signs[s] for s in (-1,0,1)},
            "smallest_nonzero_ratio": dict(zip(("abs_h_over_d","B0","B1","B2","h","d"),closest)),
            "outer_pairs_with_first_cut_at_least_4_satisfying_finite_collinearity_test": finite_tests}
    args.output.write_text(dumps(data, indent=2)+"\n", encoding="utf8")
    print(dumps(data))


if __name__ == "__main__":
    main()
