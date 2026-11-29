"""Rational sign certificates and exact small-cutoff controls at T(t)=C(b)."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
from subprocess import check_output

from check_defects import LOW_SUM, HIGH_SUM
from check_normalized import add, mul, positive, scale
from primos_no_intervalo_triangular import check as certify_index, compose, minus


def analytic():
    # Section 121 certifies these bounds for s=1/log(t) in z=1/log(b).
    certify_index()
    low_s = [0, 1, 0, Q(1, 2), Q(12, 25)]
    high_s = [0, 1, 0, Q(1, 2), Q(3, 4)]
    # 1/t < (10/9) z^6 since t > 9b/10. D(x)=P(x)/T(x).
    low_t = mul(compose(LOW_SUM, low_s), [1, 0, 0, 0, 0, 0, -Q(10, 9)])
    high_t = compose(HIGH_SUM, high_s)
    low_b = mul(LOW_SUM, [1, 0, 0, 0, 0, 0, -1])
    high_b = HIGH_SUM
    for polynomial in (
        minus(minus(low_t, high_b), [0, 0, 0, Q(2, 5)]),
        minus([0, 0, 0, Q(3, 5)], minus(high_t, low_b)),
        minus(low_b, [0, 1]),
        minus([0, Q(21, 20)], high_t),
    ):
        positive(polynomial, 30)


def root_if_exact(n, exponent):
    lo, hi = 1, 1 << ((n.bit_length() + exponent - 1) // exponent)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid**exponent < n:
            lo = mid + 1
        else:
            hi = mid
    return lo if lo**exponent == n else None


def primitive_ratio(q):
    # Two nonunit positive rationals are dependent iff their primitive
    # bases (oriented above 1) are identical, by integer prime valuations.
    q = max(q, 1 / q)
    if q == 1:
        return None
    for exponent in range(q.numerator.bit_length() - 1, 0, -1):
        a = root_if_exact(q.numerator, exponent)
        if a is not None:
            b = root_if_exact(q.denominator, exponent)
            if b is not None:
                return Q(a, b)
    raise AssertionError("Exponent one must work")


def check_rows(data, prime_sum):
    rows = json.loads(data.read_bytes())["all_triangular_nonprime_pairs"]
    result = []
    for row in rows:
        b, t = row["Endpoint"], row["Index"]
        y = t * (t + 1) // 2
        tb = b * (b + 1) // 2
        assert y == int(row["Sum"])
        def checked_sum(x):
            values = [int(check_output([str(prime_sum), str(x), "-t1", method]))
                      for method in ("--deleglise_rivat", "--lmo")]
            assert values[0] == values[1]
            return values[0]
        pt, pb = checked_sum(t), checked_sum(b)
        assert tb - pb == y
        if pt == 0:
            assert t == b == 1
            continue
        f, a, g = Q(pb, pt), Q(tb, y), Q(y, y - pt)
        ratios = {"F": f, "A": a, "G": g, "R": a / f, "S": g / a}
        bases = {name: primitive_ratio(value) for name, value in ratios.items()}
        pairs = list(combinations(ratios, 2))
        dependent = [i + j for i, j in pairs if
                     bases[i] is None or bases[j] is None or bases[i] == bases[j]]
        result.append({"b": b, "t": t, "P(t)": pt, "P(b)": pb,
                       "F<A<G": f < a < g, "R>S>1": a / f > g / a > 1,
                       "dependent_pairs": dependent})
    assert len(result) == 20
    for row in result:
        assert row["F<A<G"] and row["R>S>1"]
        expected = ["FA", "FG", "FR", "FS", "AR"] if row["b"] == 9 else []
        assert row["dependent_pairs"] == expected
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=Path)
    parser.add_argument("--primesum")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    analytic()
    if args.pairs and args.primesum and args.output:
        args.output.write_text(json.dumps(check_rows(args.pairs, args.primesum), indent=2)
                               + "\n", encoding="utf8")
    print("Certified the rational inequalities for all log(b) >= 30.")
