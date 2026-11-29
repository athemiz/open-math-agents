"""Verify every exponent in the separate conditional count."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import sys


source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2] / 'check_density.py'
exception_bound = run_path(str(source))['exception_bound']

target = F(149, 228)
b = F(1, 76)
width = F(1, 3) + b
short_gap = F(1, 3) - b / 2
mesh_margin = F(1, 12500)
precision = F(1, 8)
mesh_limit = F(8, 25)


def cover_small_gaps():
    bound = target - mesh_margin
    # The first scale has no irregular cells. All other rows use the
    # published unconditional exception estimate without changing its strips.
    pointwise = F(17, 30) + F(1, 100000)
    regions = [(F(0), bound - pointwise, pointwise, None)]
    for i in range(3200, 5667):
        theta = F(i, 10000)
        mu = exception_bound(theta)
        lo = max(F(0), mu - bound)
        hi = min(mesh_limit, theta, bound - theta, bound / 2)
        if lo < hi:
            regions.append((lo, hi, theta, mu))

    covered = F(0)
    result = []
    while covered < mesh_limit:
        new = max((row for row in regions if row[0] <= covered), key=lambda row: row[1])
        lo, hi, theta, mu = new
        assert lo <= covered < hi <= theta
        assert theta + hi <= bound and 2 * hi <= bound
        if mu is not None:
            assert mu - covered <= bound
        result.append((covered, hi, theta, mu))
        covered = hi
    return result


for start, end, theta, mu in cover_small_gaps():
    print(f'{float(start):.8f}..{float(end):.8f} mesh {float(theta):.8f} mu {mu}')

assert 2 * short_gap == target == 1 - width
assert mesh_limit < short_gap < width
assert 5 * width - 2 < 0
assert 5 * b < precision
assert width - 1 < -precision
assert F(58401, 100000) + 3 * b / 2 + F(1, 100000) < target
assert 9 * b < precision
assert 4 * b < precision / 2
assert 9 * b < target
print(f'certified target {target}')
