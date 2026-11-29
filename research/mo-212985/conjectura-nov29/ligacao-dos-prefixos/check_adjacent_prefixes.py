import argparse
from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import combinations
import json
from math import factorial, gcd, isqrt
from pathlib import Path


def triangle(n):
    return n * (n + 1) // 2


def nearest_triangle(value):
    n = (isqrt(8 * value + 1) - 1) // 2
    return n + (2 * (value - triangle(n)) > n + 1)


def prime_flags(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes((limit - p * p) // p + 1)
    return flags


def check_numeric_constants():
    frontier = 46_000_250_000_000
    log_lo = Fraction(31)
    log_hi = Fraction(63, 2)

    def exp_interval(x):
        total = sum(x**i / factorial(i) for i in range(81))
        tail = x**81 / factorial(81) / (1 - x / 82)
        return total, total + tail

    assert exp_interval(log_lo)[1] < frontier < exp_interval(log_hi)[0]
    assert Fraction(11, 2) ** 2 < log_lo
    assert 2 * log_hi < Fraction(frontier, 1000)
    assert Fraction(1, 10) * log_lo > Fraction(152, 100)
    assert Fraction(9, 10) * Fraction(11, 2) > Fraction(21, 10)
    assert Fraction(2 * 1001, 999) + Fraction(21, 55) < Fraction(12, 5)
    assert Fraction(5, 12) * frontier / log_hi**2 > 138_983**2


def check_single_factor_period(row, target, lower_sum, sums, flags):
    b, t = row["b"], row["t"]
    h, j = b - t, b + t + 1
    if gcd(h, j) != 1:
        return None
    factors = {int(prime): power for prime, power in row["v_factors"].items()}
    if len(factors) == 1:
        ell, exponent = next(iter(factors.items()))
    elif len(factors) == 2 and factors.get(2) == 1:
        ell = next(prime for prime in factors if prime != 2)
        exponent = factors[ell]
    else:
        return None
    q = ell**exponent
    assert flags[ell] and j in (q, 2 * q) and h < q
    modulus = q // 2 if ell == 2 else q
    roots = [r for r in range(q) if (triangle(r) - target) % modulus == 0]
    assert roots == sorted([t % q, b % q])
    triangles = {
        triangle(r) for r in range(t + q)
        if triangle(r) >= lower_sum and (triangle(r) - target) % modulus == 0
    }
    assert triangles == {target, triangle(b)}
    earlier_prime_prefixes = []
    first = lower_sum + (target - lower_sum) % modulus
    for value in range(first, target, modulus):
        index = bisect_left(sums, value)
        if value > lower_sum and sums[index] == value:
            earlier_prime_prefixes.append(value)
    return {"period": q, "modulus": modulus, "roots": roots,
            "earlier_prime_prefixes": earlier_prime_prefixes}


def check_genuine_prefixes(catalog):
    flags = prime_flags(12_000_000)
    locations = [k for k, prime in enumerate(flags) if prime]
    sums = [0]
    for q in locations:
        sums.append(sums[-1] + q)

    controls = []
    for row in json.loads(catalog.read_text(encoding="utf-8"))["rows"]:
        b, t = (row[key] for key in ("b", "t"))
        if b > 2_432_340:
            break
        assert not flags[b]
        lower_rank = bisect_right(locations, b)
        q = locations[lower_rank - 1]
        u, v = sums[lower_rank], sums[lower_rank - 1]
        target = triangle(t)
        assert triangle(b) - u == target
        upper_rank = bisect_left(sums, target)
        p = locations[upper_rank - 1]
        y, w = sums[upper_rank], sums[upper_rank - 1]
        assert p == y - w and q == u - v and w < target <= y

        ratios = [Fraction(w, u), Fraction(y, u), Fraction(w, v), Fraction(y, v)]
        assert ratios == sorted(set(ratios))
        width = Fraction(y * q, u * v) + Fraction(p, u)
        assert ratios[-1] - ratios[0] == width
        for lhs, rhs in combinations(ratios, 2):
            assert 1 <= (rhs - lhs) * lhs.denominator * rhs.denominator
        for prefix in (u, v):
            assert prefix <= Fraction(w, prefix).denominator * Fraction(y, prefix).denominator
        for prefix in (w, y):
            assert u * v <= prefix * Fraction(prefix, u).denominator * Fraction(prefix, v).denominator
        assert gcd(u, v) == gcd(y, w) == 1

        earlier_residue_prefixes = []
        for earlier in range(target - u, u, -u):
            k = bisect_left(sums, earlier)
            if sums[k] == earlier:
                earlier_residue_prefixes.append(locations[k - 1])

        nearest = nearest_triangle(y)
        nearest_shifted = nearest_triangle(y + u)
        period_check = check_single_factor_period(row, target, u, sums, flags)
        controls.append({
            "b": b, "t": t, "q": q, "p": p, "U": u, "V": v,
            "target": target, "Y": y, "W": w,
            "denominators": [ratio.denominator for ratio in ratios],
            "earlier_residue_prefixes": earlier_residue_prefixes,
            "nearest_indices_share_class": (triangle(nearest_shifted) - triangle(nearest)) % u == 0,
            "single_factor_period": period_check,
        })

    assert len(controls) == 11
    assert [row["target"] for row in controls if row["target"] == row["Y"]] == [28]
    assert controls[1]["b"] == 34 and controls[1]["nearest_indices_share_class"]
    assert not any(row["earlier_residue_prefixes"] for row in controls)
    assert [row["b"] for row in controls if row["single_factor_period"]] == [9, 34, 989]
    return controls


def check_semiprime_controls():
    flags = prime_flags(1270)
    cases = checks = 0
    for a in range(5, 43):
        if not flags[a]:
            continue
        for q in range(30 * a + 1, len(flags)):
            if not flags[q]:
                continue
            u = a * q
            pairs = [(1, 2 * u), (2, u), (a, 2 * q), (2 * a, q)]
            expected = {((j - h - 1) // 2, (j + h - 1) // 2) for h, j in pairs}
            actual = set()
            for h in range(1, isqrt(2 * u) + 1):
                j, rem = divmod(2 * u, h)
                if rem == 0 and (h + j) % 2 == 1:
                    actual.add(((j - h - 1) // 2, (j + h - 1) // 2))
            assert actual == expected

            for h, j in pairs[-2:]:
                cases += 1
                t, b = (j - h - 1) // 2, (j + h - 1) // 2
                target = triangle(t)
                lo, hi = (target + 1) // 2, 2 * target
                # Nearest-index choices change only at these integer thresholds.
                probes = {lo, hi}
                for n in range(nearest_triangle(hi + u) + 1):
                    change = triangle(n) + (n + 1) // 2 + 1
                    for offset in (0, u):
                        w = change - offset
                        if lo <= w <= hi:
                            probes.add(w)
                for w in probes:
                    r, s = nearest_triangle(w), nearest_triangle(w + u)
                    shares_class = (triangle(s) - triangle(r)) % u == 0
                    assert shares_class == ((r, s) == (t, b))
                    checks += 1
    return {"pairs": cases, "nearest_index_regions": checks}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--catalog", type=Path, default=Path(__file__).resolve().parents[1] / "resto-minimo" / "roots.json")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    check_numeric_constants()
    results = {
        "genuine_prefixes": check_genuine_prefixes(args.catalog),
        "semiprime_controls": check_semiprime_controls(),
    }
    encoded = json.dumps(results, indent=2) + "\n"
    if args.out:
        args.out.write_text(encoded, encoding="utf-8")
    print(f"{len(results['genuine_prefixes'])} genuine four-prefix rectangles")
    print(results["semiprime_controls"])


if __name__ == "__main__":
    main()
