"""Check the two signed prefix returns at actual triangular/nonprime intersections."""

import argparse
import json
from bisect import bisect_left
from itertools import accumulate
from math import isqrt, log
from pathlib import Path


def tri(n):
    return n * (n + 1) // 2


def primes_through(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(1 + (limit - p*p) // p)
    return [p for p, yes in enumerate(flags) if yes]


def terms_near(center, radius, primes, want_primes):
    lo, hi = max(1, center - radius), center + radius
    if isqrt(hi) >= primes[-1]:
        raise ValueError("insufficient trial prime coverage")
    flags = bytearray(b"\x01") * (hi - lo + 1)
    if lo == 1:
        flags[0] = 0
    for p in primes:
        if p * p > hi:
            break
        start = max(p * p, ((lo + p - 1) // p) * p)
        if start <= hi:
            flags[start-lo::p] = bytes(1 + (hi - start) // p)
    terms = [lo + i for i, yes in enumerate(flags) if bool(yes) == want_primes]
    pos = bisect_left(terms, center)
    assert terms[pos] == center
    return terms, pos


def approximants(p, t, b, q):
    # Order the normalized errors by their common numerator over the denominator t*b.
    candidates = []
    for k in range(1, q*q+1):
        m = (2*k*p+t) // (2*t)
        n = (2*k*p+b) // (2*b)
        error = max(abs(k*p-m*t)*b, abs(k*p-n*b)*t)
        candidates.append((error, k, m, n))
    error, k, m, n = min(candidates)
    assert error*q <= t*b
    return k, m, n


def check(row, base):
    b, t, p = (row[key] for key in ("Endpoint", "Index", "UpperPrime"))
    y, rho = int(row["Sum"]), int(row["Above"])
    assert y == tri(t) and 0 <= rho < p and rho + int(row["Below"]) == p
    q = max(1, int(p**(19/120) / log(p)**(1/6)))
    k, m, n = approximants(p, t, b, q)
    multiples = min(q, 8, (b-4)//(2*n), (t-1)//m)
    assert multiples >= 1
    radius = max(30, int((multiples*k+12)*(log(p)+5)*1.25))
    while True:
        upper, ip = terms_near(p, radius, base, True)
        if min(ip, len(upper)-1-ip) >= multiples*k:
            break
        if p-radius <= 2 and ip < multiples*k:
            multiples = ip//k
            assert multiples >= 1
        else:
            radius *= 2
    lower, ib = terms_near(b, 2*(multiples*n+12)+2, base, False)
    assert min(ib, len(lower)-1-ib) >= multiples*n and lower[ib-multiples*n] >= 4
    upper_sum, lower_sum = list(accumulate(upper)), list(accumulate(lower))
    w = max(upper[ip+multiples*k]-p, p-upper[ip-multiples*k])
    results = []
    for j in range(-multiples, multiples+1):
        r, u, v = j*k, j*m, j*n
        dp = upper_sum[ip+r]-upper_sum[ip]
        dc = lower_sum[ib+v]-lower_sum[ib]
        dt = tri(t+u)-y
        ep, ec = dp-r*p, dc-v*b
        assert 0 <= ep <= abs(r)*w
        assert tri(v) <= ec <= 2*tri(v)
        assert dt == u*t+tri(u)
        err_t, err_c = dp-dt, dp-dc
        bound_t = abs(j)*abs(k*p-m*t) + max(abs(r)*w, tri(u))
        bound_c = abs(j)*abs(k*p-n*b) + max(abs(r)*w, 2*tri(v))
        assert abs(err_t) <= bound_t and abs(err_c) <= bound_c
        target = y+dp
        tf = (isqrt(8*target+1)-1)//2
        nearest_t = min((tf, tf+1), key=lambda x: abs(tri(x)-target))
        pointer = bisect_left(lower_sum, lower_sum[ib]+dp)
        assert 0 < pointer < len(lower)
        nearest_b = min((pointer-1, pointer), key=lambda z: abs(lower_sum[z]-lower_sum[ib]-dp))
        et = abs(tri(nearest_t)-target)
        ec_near = abs(lower_sum[nearest_b]-lower_sum[ib]-dp)
        assert lower[nearest_b] >= 4
        phase = (r*p*(b-t)) % (t*b)
        phase_distance = min(phase, t*b-phase)
        rounding = b*tri(nearest_t-t)+2*t*tri(nearest_b-ib)
        assert phase_distance <= b*et+t*ec_near+rounding+ep*(b-t)
        results.append({"j": j, "prime": upper[ip+r], "nonprime": lower[ib+v],
                        "upper_minus_triangular": str(rho+err_t),
                        "upper_minus_nonprime": str(rho+err_c),
                        "max_centered_error": max(abs(err_t), abs(err_c)),
                        "max_bound": max(bound_t, bound_c),
                        "nearest_distances_at_shifted_target": [et, ec_near]})
    det = k*p*(b-t)-(m-n)*t*b
    assert abs(det)*q <= 2*t*b
    return {"p": p, "B": b, "t": t, "Y": str(y), "central_surplus": str(rho),
            "Q": q, "k": k, "m": m, "n": n, "M": multiples, "W": w, "returns": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rows = json.loads(args.coverage.read_bytes())["all_triangular_nonprime_pairs"]
    base = primes_through(isqrt(2 * max(row["UpperPrime"] for row in rows)) + 1000)
    results = [check(row, base) for row in rows if row["Endpoint"] >= 9]
    assert sum(int(row["central_surplus"]) == 0 for row in results) == 1
    args.output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf8")
    print(f"{len(results)} centers, {sum(2*r['M'] for r in results)} signed companion points")


if __name__ == "__main__":
    main()
