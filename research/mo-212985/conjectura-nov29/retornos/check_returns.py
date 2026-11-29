"""Check the period, rectangle cardinalities and certified bilateral returns."""

import argparse
import importlib.util
from itertools import accumulate
import json
from math import gcd, isqrt, log
from pathlib import Path
from random import Random


def residues_in_rectangle(g, d):
    q, r = divmod(d, g)
    h = (g - 1) // 2
    floor_sum = g * q * (q - 1) + q * h + 2 * q * (r + 1) + max(0, r - h)
    return d + 1 + 2 * floor_sum


def guaranteed_pairs(a, b, r, d):
    g = gcd(a, b)
    period = a * b // g
    return ((r + 1) * residues_in_rectangle(g, d) - 1) // period


def lower_shifts(a, b, p, r):
    return (4 * p * r + a) // (2 * a), (2 * p * r + b) // (2 * b)


def linear_returns(a, b, p, radius, d):
    result = []
    for r in range(1, radius + 1):
        u, v = lower_shifts(a, b, p, r)
        if abs(2 * p * r - a * u) <= 2 * d and abs(p * r - b * v) <= d:
            result.append((r, u, v))
    return result


def cross(left, right):
    x, y, z = left
    a, b, c = right
    return y * c - z * b, z * a - x * c, x * b - y * a


def test_arithmetic():
    rng = Random(212985)
    exact_plane_controls = 0
    for _ in range(2000):
        a, b = rng.randrange(3, 68, 2), rng.randrange(2, 71)
        p = rng.choice([p for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 71) if gcd(p, a * b) == 1])
        g = gcd(a, b)
        period = a * b // g
        d = rng.randrange(min((a - 1) // 2, b - 1) + 1)
        r = rng.choice((rng.randrange(2 * period + 1), rng.randrange(20)))
        residues = {(2 * p * q % a, p * q % b) for q in range(period)}
        assert len(residues) == period
        assert all((x - 2 * y) % g == 0 for x, y in residues)
        projected = {(b * x - a * y) % (a * b) for x, y in residues}
        assert len(projected) == period // gcd((2 * b - a) // g, g)
        formula = residues_in_rectangle(g, d)
        assert sum(x <= 2 * d and y <= d for x, y in residues) == formula
        assert d + 1 + 2 * sum(2 * j // g for j in range(d + 1)) == formula
        returns = linear_returns(a, b, p, r, d)
        assert len(returns) >= guaranteed_pairs(a, b, r, d)
        if 4 * d < g:
            assert all(a * u == 2 * b * v for _, u, v in returns)
        if 8 * r * d * d < a * b and len(returns) > 1:
            normal = next((n for row in returns[1:] if any(n := cross(returns[0], row))), None)
            if normal is not None:
                assert all(sum(l * k for l, k in zip(normal, row, strict=True)) == 0 for row in returns)
                exact_plane_controls += 1
    return {"rectangle_controls": 2000, "noncollinear_plane_controls": exact_plane_controls}


def mask_helpers(research_root):
    spec = importlib.util.spec_from_file_location("preceding_controls", research_root / "check_symmetric_prefix_returns.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def least_linear_tolerance(a, b, radius, target):
    lo, hi = 0, min((a - 1) // 2, b - 1)
    if guaranteed_pairs(a, b, radius, hi) < target:
        return None
    while lo < hi:
        middle = (lo + hi) // 2
        if guaranteed_pairs(a, b, radius, middle) >= target:
            hi = middle
        else:
            lo = middle + 1
    return lo


def control(row, helpers, base):
    t, b, p = (row[key] for key in ("Index", "Endpoint", "UpperPrime"))
    if b < 9:
        return {"B": b, "reason": "The lower control begins at 9."}
    a = 2 * t + 1
    g = gcd(a, b)
    if gcd(p, a * b) != 1:
        return {"B": b, "p": p, "t": t, "gcd": g, "reason": "The coprimality hypothesis fails."}
    rho = int(row["Above"])
    y = int(row["Sum"])
    assert helpers.tri(t) == y and rho + int(row["Below"]) == p
    assert (8 * (helpers.tri(b) - y) - 4 * b - 1) % (g * g) == 0

    upper_radius = min(2 * p, int(12_288 * (log(p) + 3)))
    primes, ip = helpers.terms_near(p, upper_radius, base, True)
    target = 1 if b < 100 else 4
    options = []
    for radius in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096):
        if min(ip, len(primes) - 1 - ip) < radius:
            continue
        d = least_linear_tolerance(a, b, radius, target)
        if d is None:
            continue
        u_max, v_max = (2 * p * radius + 2 * d) // a, (p * radius + d) // b
        if t < u_max or b - 2 * v_max < 4:
            continue
        w = max(primes[ip + radius] - p, p - primes[ip - radius])
        bound = d + max(radius * w, u_max**2 // 2, v_max * (v_max + 1))
        options.append((bound, radius, d, v_max, w))
    if not options:
        return {"B": b, "p": p, "t": t, "gcd": g, "reason": "No selected window fits the hypotheses."}

    bound, radius, d, v_max, w = min(options)
    lower, ib = helpers.terms_near(b, 2 * v_max + 2, base, False)
    assert min(ib, len(lower) - 1 - ib) >= v_max and lower[ib - v_max] >= 4
    prime_sums, lower_sums = list(accumulate(primes)), list(accumulate(lower))
    signed_pairs = []
    returns = linear_returns(a, b, p, radius, d)
    for r, u, v in returns:
        errors = []
        for sign in (-1, 1):
            prime_increment = prime_sums[ip + sign * r] - prime_sums[ip]
            triangular_increment = helpers.tri(t + sign * u) - y
            lower_increment = lower_sums[ib + sign * v] - lower_sums[ib]
            upper_remainder = prime_increment - sign * r * p
            lower_remainder = lower_increment - sign * v * b
            assert 0 <= upper_remainder <= r * w
            assert helpers.tri(sign * v) <= lower_remainder <= 2 * helpers.tri(sign * v)
            assert (2 * (triangular_increment - lower_increment) - u * u + 2 * lower_remainder) % g == 0
            error = [triangular_increment - prime_increment, lower_increment - prime_increment]
            assert all(abs(e) <= bound for e in error)
            errors.append(error)
        signed_pairs.append({"r": r, "u": u, "v": v, "centered_errors": errors})
    guaranteed = guaranteed_pairs(a, b, radius, d)
    assert len(signed_pairs) >= guaranteed >= target
    return {"B": b, "p": p, "t": t, "gcd": g, "period": a * b // g,
            "R": radius, "linear_tolerance": d, "W": w, "sum_tolerance": bound, "forced_pairs": guaranteed,
            "central_p_minus_Y": rho, "observed_linear_pairs": signed_pairs}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--research-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    arithmetic = test_arithmetic()
    helpers = mask_helpers(args.research_root)
    rows = json.loads((args.research_root / "cobertura_36t.json").read_text())["all_triangular_nonprime_pairs"]
    base = helpers.primes_through(isqrt(2 * max(row["UpperPrime"] for row in rows)) + 1000)
    actual = [control(row, helpers, base) for row in rows]
    assert sum(row.get("central_p_minus_Y") == 0 for row in actual) == 1
    document = {"arithmetic": arithmetic, "catalog_controls": actual}
    args.output.write_text(json.dumps(document, indent=2) + "\n", encoding="utf8")
    print(json.dumps({**arithmetic, "checked_centers": sum("sum_tolerance" in row for row in actual),
                      "confirmed_bilateral_pairs": sum(len(row.get("observed_linear_pairs", [])) for row in actual)}, indent=2))


if __name__ == "__main__":
    main()
