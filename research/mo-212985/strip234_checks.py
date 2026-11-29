"""Exact controls for the two-prime triangular-index strip."""

import argparse
import json
from math import gcd, isqrt
from pathlib import Path


def triangle(n):
    return n * (n + 1) // 2


def triangular_ceiling(n):
    t = (isqrt(8 * n + 1) - 1) // 2
    return t + (triangle(t) < n)


def sieve(limit):
    marks = bytearray(b"\x01") * (limit + 1)
    marks[:2] = b"\x00\x00"
    for q in range(2, isqrt(limit) + 1):
        if marks[q]:
            marks[q * q::q] = bytes((limit - q * q) // q + 1)
    return marks, [q for q, prime in enumerate(marks) if prime]


def square_root_mod_prime(a, p):
    a %= p
    if not a:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    u, k = p - 1, 0
    while u % 2 == 0:
        u //= 2
        k += 1
    if k == 1:
        return pow(a, (p + 1) // 4, p)
    z = 2
    while pow(z, (p - 1) // 2, p) == 1:
        z += 1
    c, t, x = pow(z, u, p), pow(a, u, p), pow(a, (u + 1) // 2, p)
    while t != 1:
        i, v = 0, t
        while v != 1:
            i += 1
            v = (v * v) % p
        assert i < k
        z = pow(c, 1 << (k - i - 1), p)
        c = z * z % p
        t, x, k = t * c % p, x * z % p, i
    return x


def least_index(y, q):
    x = square_root_mod_prime(8 * y + 1, q)
    if x is None:
        return None
    t = ((x - 1) * ((q + 1) // 2)) % q
    t = min(t, q - 1 - t)
    assert (triangle(t) - y) % q == 0
    return t


def upper_radius(A, q, s):
    alpha, gap = q - A, s - q
    M = 0
    while True:
        next_M = M + 1
        if (2 * next_M * (alpha + gap) + next_M * (next_M + 1) >= q
                or 2 * gap * (next_M + 1) >= 2 * alpha - 2 * next_M - 1):
            return M
        M = next_M


def coupled_radius(alpha, kappa, delta, s):
    M = 0
    while True:
        next_M = M + 1
        lower_bound = next_M * kappa + triangle(next_M)
        upper_bound = next_M * alpha + triangle(next_M)
        if (lower_bound + upper_bound + abs(delta) >= s
                or 2 * (lower_bound + abs(delta)) >= 2 * alpha - next_M - 1):
            return M
        M = next_M


def make_row(p, Y, U, B, q, s):
    A = triangular_ceiling(Y)
    Z = Y + U
    eT, eC = triangle(A) - Y, triangle(B) - Z
    a, b = [least_index(Y, r) for r in (q, s)], [least_index(Z, r) for r in (q, s)]
    upper_offsets = [r - 1 - g - A if g is not None else None
                     for r, g in zip((q, s), a)]
    lower_anchors = (B - q, s - 1 - B)
    lower_offsets = [x - y if x is not None else None for x, y in zip(b, lower_anchors)]
    alpha, gap = q - A, s - q
    M = upper_radius(A, q, s) if alpha > 0 else 0
    high_upper = 2 * A >= s - 1 and A < q
    upper_strip = M > 0 and all(j is not None and abs(j) <= M for j in upper_offsets)
    if upper_strip:
        assert eT == 0
    if M > 0 and high_upper and eT == 0:
        assert upper_offsets == [0, 0]
    lower_corrections = [triangle(anchor) - triangle(g) if g is not None else None
                         for anchor, g in zip(lower_anchors, b)]
    lower_small = (q < B < s and 2 * B <= 3 * q
                   and all(j is not None and 2 * abs(j) < q for j in lower_corrections))
    lower_total = (sum(lower_offsets) if None not in lower_offsets else None)
    if lower_small and abs(lower_total) <= 2:
        assert lower_total == 0 and eC == 0
    if lower_small and eC:
        k = abs(lower_total)
        assert k >= 3 and k % 4 != 2
        if k == 3:
            assert gap % 3 == 0
        ell = lower_anchors[0]
        if lower_total < 0:
            u, v = [-j for j in lower_offsets]
            assert u > 0 and v > 0 and 2 * v * gap == k * (2 * ell - u + v + 1)
        else:
            u, v = lower_offsets
            assert u >= 0 and v >= 2 and 2 * (v - 1) * gap == k * (2 * ell - v + u + 1)
    if eC == 0 and max(lower_anchors) <= (q - 1) // 2:
        assert lower_offsets == [0, 0]
    delta = eC - eT
    R = coupled_radius(s - A, s - 1 - B, delta, s)
    coupled = R > 0 and all(j is not None and abs(j) <= R
                            for j in (upper_offsets[1], lower_offsets[1]))
    if coupled:
        assert upper_offsets[1] == eT == 0 and eC == delta >= 0
    return dict(p=p, Y=Y, U=U, A=A, B=B, q=q, s=s, upper_excess=eT, lower_excess=eC,
                upper_least=a, lower_least=b, upper_offsets=upper_offsets,
                lower_offsets=lower_offsets, upper_radius=M, upper_strip=upper_strip,
                upper_canonical_mirror_band=high_upper, lower_corrections=lower_corrections,
                lower_corrections_small=lower_small, lower_total=lower_total,
                coupled_radius=R, coupled_passes=coupled, excess_difference=delta,
                coprime_two_prefixes=(gcd(q * s, Y * U) == 1),
                discriminant_residues=[[(8 * z + 1) % r for r in (q, s)] for z in (Y, Z)])


def controls(limit):
    marks, primes = sieve(limit + 64)
    Y, U, B, lower_i = 0, 0, 0, 0
    chosen = {}
    counts = dict(four_nonzero_squares_coprime=0, upper_strip=0,
                  upper_geometry=0, lower_small=0, coupled=0)
    for p in primes:
        if p > limit:
            break
        Y += p
        while triangle(B) - U < Y:
            B += 1
            if marks[B]:
                U += B
                lower_i += 1
        if lower_i < 2:
            continue
        q, s = primes[lower_i - 1:lower_i + 1]
        row = make_row(p, Y, U, B, q, s)
        if p == 11:
            chosen["positive_small_28"] = row
        if p in (1327, 8539):
            chosen[f"known_upper_triangle_{p}"] = row
        if row["upper_radius"] and row["upper_canonical_mirror_band"]:
            counts["upper_geometry"] += 1
        if row["upper_strip"]:
            counts["upper_strip"] += 1
            if row["lower_excess"]:
                chosen.setdefault("upper_strip_passes_lower_misses", row)
        if row["lower_corrections_small"]:
            counts["lower_small"] += 1
            if row["lower_total"] in (-3, 3):
                chosen.setdefault(f"lower_at_distance_{row['lower_total']}", row)
            if row["lower_excess"] == q:
                chosen.setdefault("lower_single_wrap", row)
        if row["coupled_passes"]:
            counts["coupled"] += 1
            chosen.setdefault("coupled_passes", row)
        if row["coupled_radius"] and row["excess_difference"] < 0:
            uj, lj = row["upper_offsets"][1], row["lower_offsets"][1]
            if uj is not None and abs(uj) <= row["coupled_radius"]:
                chosen.setdefault("coupled_negative_upper_close", row)
            if lj is not None and abs(lj) <= row["coupled_radius"]:
                chosen.setdefault("coupled_negative_lower_close", row)
        if (row["coprime_two_prefixes"] and row["upper_radius"] > 0
                and row["upper_canonical_mirror_band"]
                and None not in row["upper_least"] + row["lower_least"]
                and all(x for residues in row["discriminant_residues"] for x in residues)):
            counts["four_nonzero_squares_coprime"] += 1
            if row["upper_excess"]:
                chosen.setdefault("four_squares_coprime_but_not_triangular", row)
                if any(abs(j) <= row["upper_radius"] for j in row["upper_offsets"]):
                    chosen.setdefault("four_squares_one_upper_index_close", row)
        if (row["coprime_two_prefixes"] and row["upper_canonical_mirror_band"]
                and 0 in row["discriminant_residues"][0]):
            chosen.setdefault("zero_discriminant_at_a_real_lower_prime", row)

    for row in chosen.values():
        for w, key in ((row["Y"], "upper_least"), (row["Y"] + row["U"], "lower_least")):
            for r, L in zip((row["q"], row["s"]), row[key]):
                direct = next((t for t in range((r + 1) // 2) if (triangle(t) - w) % r == 0), None)
                assert L == direct
    return counts, chosen


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limit", type=int, default=300_000)
    cli.add_argument("--output", type=Path, default=Path(__file__).with_name("strip234_checks.json"))
    args = cli.parse_args()
    counts, choices = controls(args.limit)
    # Actual adjacent lower primes and actual U, with deliberately chosen Y
    # inside the lower cut. None of these constructed Y is a prime-prefix sum.
    sharp_lower = [make_row(None, triangle(B) - 100 - eC, 100, B, 23, 29)
                   for B, eC in ((26, 3), (25, 20), (28, 23), (24, 18))]
    assert [row["lower_total"] for row in sharp_lower] == [-3, 3, 3, 4]
    assert all(row["lower_corrections_small"] for row in sharp_lower)
    out = args.output
    out.write_text(json.dumps(dict(limit=args.limit, counts=counts, controls=choices,
                                   constructed_upper_sums=sharp_lower), indent=2) + "\n",
                   encoding="utf-8")
    print(counts)
    print({name: row["p"] for name, row in choices.items()})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the arithmetic checks.")
    main()
