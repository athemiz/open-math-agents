"""Exact arithmetic for the short-interval exponents used to count coincidences."""
from fractions import Fraction as F


# Each row majorizes A(sigma) by numerator / (constant + linear*sigma).
# The rows through 7/8 are from Table 1 of Gafni and Tao. After 7/8
# adjacent rows are bounded by the indicated simpler majorants.
ROWS = [
    (F(1,2), F(7,10), 30, 13, 0),
    (F(7,10), F(19,25), 15, 3, 5),
    (F(19,25), F(127,167), 9, -2, 8),
    (F(127,167), F(13,17), 15, -3, 13),
    (F(13,17), F(17,22), 6, -1, 5),
    (F(17,22), F(41,53), 2, -6, 9),
    (F(41,53), F(7,9), 9, -1, 7),
    (F(7,9), F(1867,2347), 9, -8, 16),
    (F(1867,2347), F(7,8), 3, 0, 2),
    (F(7,8), F(91,100), 3, -7, 10),
    (F(91,100), F(1), 10, 7, 0),
]

SCALES = [
    (F(27,50),F(1,10),F(19,150)),
    (F(1,2),F(19,150),F(1,6)),
    (F(9,20),F(1,6),F(13,60)),
    (F(2,5),F(13,60),F(4,15)),
    (F(1,3),F(4,15),F(1,3)),
]


def exception_bound(theta):
    threshold = 1/(1-theta)-F(1,100000)
    best = 1-theta
    for lo,hi,n,b,c in ROWS:
        if F(n)/(b+c*lo) < threshold:
            continue
        if c:
            hi = min(hi, (n/threshold-b)/c)
        # (1-theta)*n*(1-s)/(b+c*s)+2*s-1 is convex on this segment.
        assert c >= 0 and b+c > 0 and b+c*lo > 0 and hi >= lo
        for s in [lo,hi]:
            best = max(best, (1-theta)*n*(1-s)/(b+c*s) + 2*s-1)
    return best


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    assert ROWS[0][0] == F(1,2) and ROWS[-1][1] == 1
    assert all(a[1] == b[0] for a,b in zip(ROWS,ROWS[1:]))
    assert all(a[2] == b[1] for a,b in zip(SCALES,SCALES[1:]))
    for theta,a,b in SCALES:
        mu = exception_bound(theta)
        print(theta, a, b, mu, float(mu))
        assert b <= theta and theta+b <= F(2,3) and mu-a <= F(2,3)
