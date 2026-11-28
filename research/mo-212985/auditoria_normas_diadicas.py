"""Normalize independently generated PARI norm representatives and check Axler's window."""

import argparse
from ast import literal_eval
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from math import prod
from pathlib import Path


HERE = Path(__file__).resolve().parent
SCALE = 10**12


def normalize(u, z, norm):
    assert u*u - 2*z*z == norm and norm > 0
    if u < 0:
        u, z = -u, -z
    while z < 0:
        u, z = 3*u+4*z, 2*u+3*z
    while 3*z >= 2*u:
        u, z = 3*u-4*z, 3*z-2*u
    assert u*u - 2*z*z == norm and u > 0 and 0 <= 3*z < 2*u
    return u, z


def atanh_bounds(z, terms):
    assert 0 <= z <= Fraction(1, 3)
    power, step = z, z*z
    partial = Fraction(0)
    for k in range(terms):
        partial += power / (2*k+1)
        power *= step
    return 2*partial, 2*(partial + power / ((2*terms+1)*(1-step)))


@cache
def log_two(terms):
    return atanh_bounds(Fraction(1, 3), terms)


def log_integer(n, terms):
    exponent = n.bit_length()-1
    power = 1 << exponent
    lo, hi = log_two(terms)
    tail_lo, tail_hi = atanh_bounds(Fraction(n-power, n+power), terms)
    return exponent*lo+tail_lo, exponent*hi+tail_hi


def window(B, t):
    double_total = B*(B+1)
    ratio = Fraction(double_total, double_total-t*(t+1))
    left, right = ratio+Fraction(1, 2), ratio+Fraction(13, 25)
    for terms in (16, 32, 64, 128):
        lo, hi = log_integer(B, terms)
        if hi <= left:
            return "rejected", left-hi, "below"
        if lo >= right:
            return "rejected", lo-right, "above"
        if left < lo and hi < right:
            return "candidate", min(lo-left, right-hi), "inside"
    raise ArithmeticError(f"could not separate Axler's strict bounds at B={B}, t={t}")


def process(path, start, stop):
    raw = path.read_bytes()
    listed = [literal_eval(line) for line in raw.decode("utf-8-sig").splitlines() if line.strip()]
    assert [line[0] for line in listed] == list(range(start, stop+1, 4))
    totals = dict(representatives=0, with_0_lt_3z_lt_u=0, within_gap_bound=0, candidates=0)
    entries = []
    closest = None
    assert 45*log_two(4)[0] > 31
    for e, norm, factors, reps in listed:
        assert norm == (1 << (e+3)) + 1
        assert norm == prod(p**a for p, a in factors)
        assert len({p for p, _ in factors}) == len(factors) and all(p%8 == 1 and a > 0 for p, a in factors)
        expected = prod(a+1 for _, a in factors)
        normalized = sorted({normalize(u, z, norm) for u, z in reps})
        assert len(reps) == len(normalized) == expected
        small_coordinates = sum(0 < 3*z < u for u, z in normalized)
        candidates, count = [], 0
        for u, z in normalized:
            assert u%2 == 1 and z > 0 and z%2 == 0
            B, t = (u+2*z-1)//2, (u+z-1)//2
            assert B >= 2**45 and 0 < t < B
            assert t*(t+1) - B*(B+1)//2 == 1 << e
            if 8*(B-t) > B:
                continue
            count += 1
            status, gap, sign = window(B, t)
            record = dict(u=u, z=z, B=B, t=t, log_gap_floor_1e12=(gap*SCALE).__floor__(), side=sign)
            if status == "candidate":
                candidates.append(record)
            elif closest is None or closest[0] > gap:
                closest = gap, dict(e=e, **record)
        entries.append(dict(e=e, norm=norm, factors=factors, reduced_classes=expected,
                            positive_small_coordinates=small_coordinates,
                            within_gap_bound=count, candidates=candidates))
        totals["representatives"] += expected
        totals["with_0_lt_3z_lt_u"] += small_coordinates
        totals["within_gap_bound"] += count
        totals["candidates"] += len(candidates)
    return dict(start=start, stop=stop, increment=4, complete=True, raw_pari_sha256=sha256(raw).hexdigest(),
                totals=totals, closest_rejected=closest[1] if closest else None, by_exponent=entries)


def compare_crt(report, path):
    raw = path.read_bytes()
    reference = {row["exponent"]: row for row in json.loads(raw)}
    for row in report["by_exponent"]:
        previous = reference[row["e"]]
        assert previous["classes"] == row["reduced_classes"]
        assert previous["positive_small_coordinates"] == row["positive_small_coordinates"]
        assert sorted(previous["candidates"]) == sorted([r["B"], r["t"]] for r in row["candidates"])
    return dict(file=path.name, sha256=sha256(raw).hexdigest(), exponents=len(report["by_exponent"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pari-output", type=Path, default=HERE / "auditoria_normas_diadicas_pari.txt")
    parser.add_argument("--output", type=Path, default=HERE / "auditoria_normas_diadicas.json")
    parser.add_argument("--start", type=int, default=89)
    parser.add_argument("--stop", type=int, default=253)
    parser.add_argument("--compare-crt", type=Path, help="cross-check a CRT norm report with the same exponent range")
    args = parser.parse_args()
    assert 89 <= args.start <= args.stop and args.start%4 == args.stop%4 == 1
    result = process(args.pari_output, args.start, args.stop)
    if args.compare_crt is not None:
        result["comparison"] = compare_crt(result, args.compare_crt)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result["totals"]))
