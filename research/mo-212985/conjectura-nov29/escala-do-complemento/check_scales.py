"""Certify simultaneous constraints on a common factor of the two upper factors."""

import argparse
import json
import sys
from fractions import Fraction as F
from math import factorial, gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "excesso-zero-nov29" / "sinal-exato"))
from check_prime_power import SCALE, log_bounds

GRID = 10**13


def logarithm(value):
    lo, hi = log_bounds(value.numerator, value.denominator)
    return F(lo, SCALE), F(hi, SCALE)


def small_exp(w):
    # Remove powers of two, then use the positive Taylor terms for exp.
    power = min(120, w//F(693148, 10**6))
    residual = w - power*F(693148, 10**6)
    return 1/(2**power*(1 + residual + residual**2/2 + residual**3/6))


def polynomial(w):
    value = F(1)
    for k in range(11, 0, -1):
        value = 1 + k * value / (2*w)
    return value / w


def error(w, upper=None):
    """Uniform error on [w,upper], or from w onwards if upper is absent."""
    assert w >= 31
    inverse = small_exp(w)
    theta = max(F(39, 10)*small_exp(w/2), F(8, 10**8))/w
    if upper is not None and upper < 43:
        theta = min(theta, F(39,10)*small_exp(w/2)/w)
    if upper is not None and upper <= 59:
        theta = min(theta, F(5,36)*w*small_exp(w/2) + 2*10**8*inverse**2)
    for start, relative in ((45,F(112,10**10)),(50,F(114,10**11)),
                            (60,F(124,10**13)),(70,F(28,10**13))):
        if w >= start:
            theta = min(theta, 4*max(F(2,10**8)*small_exp(w-start),relative)/w)
    # Table 14 with start 2^87, whose log lies in (60,61).
    if w >= 80:
        theta = min(theta, F(5,10**11)/w + 8*small_exp(w-61)**2)
    li = F(2*factorial(12), 2**12)/w**13
    sharp = theta + 2*10**7*inverse**2 + li + 8*inverse
    return min(sharp, 2/w**4 + 3*inverse)


def boundary(low, high, is_right):
    """Return adjacent gridpoints bracketing the first true test."""
    left, right = (low*GRID).__floor__(), (high*GRID).__ceil__()
    assert not is_right(F(left, GRID)) and is_right(F(right, GRID))
    while right - left > 1:
        middle = (right + left)//2
        if is_right(F(middle, GRID)):
            right = middle
        else:
            left = middle
    return F(left, GRID), F(right, GRID)


def enclose(x, y):
    d, s = y-x, x+y
    R = F(s**2, d**2)
    lmin, lmax = R+F(49, 100), R+F(521, 1000)
    ep = error(lmin,lmax)
    llo = boundary(lmin-1, lmax+1, lambda w: polynomial(w)-ep < 1/R)[0]
    lhi = boundary(lmin-1, lmax+1, lambda w: polynomial(w)+ep < 1/R)[1]
    # log B = log p + log((d+2u)/s) + eta, -1/B < eta < 0.
    wmin = max(F(31), llo + logarithm(F(d,s))[0] - F(1, 10**13))
    eb = error(wmin,lhi)

    def is_right(u, upper):
        logs = logarithm(F(d+2*u, s))
        target = 1 - d**2/(d+2*u)**2
        if upper:
            w = llo + logs[0] - F(1, 10**13)
            return target > polynomial(w) + eb
        w = lhi + logs[1]
        return target > polynomial(w) - eb

    lo = boundary(F(0), F(d, 10), lambda u: is_right(u, False))[0]
    hi = boundary(F(0), F(d, 10), lambda u: is_right(u, True))[1]
    return lo, hi


def minimum_denominator(lo, hi):
    midpoint = (lo+hi)/2

    def contains(limit):
        return lo <= midpoint.limit_denominator(limit) <= hi

    left, right = 0, 1
    while not contains(right):
        left, right = right, 2*right
    while left+1 < right:
        middle = (left+right)//2
        if contains(middle):
            right = middle
        else:
            left = middle
    fraction = midpoint.limit_denominator(right)
    assert fraction.denominator == right
    return fraction


def find_first(lo, hi, start, stop, predicate):
    for den in range(start | 1, stop+1, 2):
        lower = -((-lo.numerator*den)//lo.denominator)
        upper = (hi.numerator*den)//hi.denominator
        if lower <= upper and predicate(den):
            for num in range(lower, upper+1):
                if gcd(num, den) == 1:
                    return num, den
    return None


def prime_power(n):
    for q in range(3, isqrt(n)+1, 2):
        if n % q == 0:
            while n % q == 0:
                n //= q
            return n == 1
    return n > 1


def run():
    assert logarithm(F(2))[1] < F(693148,10**6)
    assert 60 < logarithm(F(2**87))[0] < logarithm(F(2**87))[1] < 61
    assert logarithm(F(265393791432226))[0] > F(3284,100)
    rows = []
    for x in range(1, isqrt(2000)+1):
        for y in range(x+1, 2000//x+1):
            if (x+y) % 2 == 0 or 2*y >= 3*x:
                continue
            if F((x+y)**2, (y-x)**2) + F(521,1000) <= F(3284,100):
                continue
            lo, hi = enclose(x, y)
            simplest = minimum_denominator(lo, hi)
            odd = find_first(lo, hi, simplest.denominator, 100_000, lambda n: True)
            power = find_first(lo, hi, simplest.denominator, 100_000, prime_power)
            rows.append(dict(x=x,y=y,lo=int(lo*GRID),hi=int(hi*GRID),
                             simplest=[simplest.numerator, simplest.denominator],
                             odd=odd,prime_power=power))
    assert len(rows) == 177
    return dict(grid=GRID, scan_limit=100000, rows=rows)


def previously_scanned_ratios(root):
    result = set()
    for name in ("janelas_da_razao_terminal.json", "janelas_da_razao_terminal_segunda.json"):
        for row in json.loads((root/name).read_bytes()):
            lo, hi = row["windows"]["b_window"]
            scan = row["scan"]
            assert scan["start_exclusive"] == lo-1 and scan["end_inclusive"] == hi
            assert scan["hits"] == []
            result.add(F(row["ratio"]))
    assert len(result) == 13
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--research-root", type=Path, default=HERE.parents[1])
    args = parser.parse_args()
    data = run()
    excluded = previously_scanned_ratios(args.research_root)
    remaining = [row for row in data["rows"] if
                 F(row["x"]+row["y"],row["y"]-row["x"]) not in excluded]
    assert len(remaining) == 164
    def denominator(row):
        return row["odd"][1] if row["odd"] else data["scan_limit"]+1
    data["after_archived_windows"] = dict(
        remaining=len(remaining), min_odd=min(map(denominator,remaining)),
        primitive_mass_lower=min(r["x"]*r["y"]//2 * denominator(r)**2 for r in remaining))
    encoded = json.dumps(data, indent=1) + "\n"
    output = HERE / "scales.json"
    if args.build:
        output.write_text(encoded, encoding="utf8")
    else:
        assert output.read_text(encoding="utf8") == encoded
    for key in ("simplest", "odd", "prime_power"):
        present = [(r[key][1],r["x"],r["y"],r[key][0]) for r in data["rows"] if r[key]]
        print(key, "minimum", min(present), "within recorded cutoff", len(present))
    print(data["after_archived_windows"])
