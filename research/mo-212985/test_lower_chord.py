"""Check the lower-cutoff chord and its polynomial identity on a real prime interval."""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from json import dumps, loads
from math import isqrt
from pathlib import Path
from random import Random


HERE = Path(__file__).resolve().parent
MR_BASES = (2, 3, 5, 7, 11, 13, 17)
# Jaeschke, On strong pseudoprimes to several bases, DOI 10.2307/2153262.
MR_LIMIT = 341_550_071_728_321
WIDTHS = (*range(2, 129), 144, 160, 192, 224, 256, 384, 512, 768, 1024, 2048, 4096)
NEGATIVE_SAMPLES_PER_WIDTH_AND_STRATUM = 3


@dataclass(frozen=True)
class Cut:
    b: int
    p_sum: int
    c_sum: int
    pi: int
    j: int
    radicand: int
    lo: int
    hi: int


def triangle(n):
    return n * (n+1) // 2


def segmented_flags(first, last):
    root = isqrt(last)
    base = bytearray(b"\x01") * (root+1)
    base[:2] = bytes(2)
    for p in range(2, isqrt(root)+1):
        if base[p]:
            base[p*p::p] = bytes((root-p*p)//p+1)
    flags = bytearray(b"\x01") * (last-first+1)
    for p in range(2, root+1):
        if base[p]:
            start = max(p*p, ((first+p-1)//p)*p)
            if start <= last:
                flags[start-first::p] = bytes((last-start)//p+1)
    return flags


def miller_rabin(n):
    """Deterministic on 0 <= n < MR_LIMIT by Jaeschke's seven-base result."""
    assert 0 <= n < MR_LIMIT
    if n < 2:
        return False
    for p in MR_BASES:
        if n % p == 0:
            return n == p
    m = n-1
    s = (m & -m).bit_length()-1
    d = m >> s
    for a in MR_BASES:
        x = pow(a, d, n)
        if x in (1, n-1):
            continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return False
    return True


def rho_bounds(radicand, bits):
    scale = 1 << bits
    scaled_rad = radicand << (2*bits)
    lo = (isqrt(scaled_rad)-scale)//2
    square_below = (2*lo+scale)**2
    hi = lo if square_below == scaled_rad else lo+1
    assert square_below <= scaled_rad <= (2*hi+scale)**2
    return lo, hi


def make_cuts(anchor, width, bits):
    base = anchor["end_inclusive"]
    p_sum = int(anchor["prime_sum_at_end"])
    pi = anchor["prime_count_at_end"]
    assert triangle(base)-p_sum == int(anchor["nonprime_sum_at_end"])
    assert base == 36*10**12 and base+width < MR_LIMIT
    flags = segmented_flags(base, base+width)
    assert not flags[0]
    cuts, positions, primes = [], [], []
    for offset, flag in enumerate(flags):
        b = base+offset
        assert bool(flag) == miller_rabin(b), f"sieve disagreement at {b}"
        if flag:
            p_sum += b
            pi += 1
            primes.append(b)
            positions.append(-1)
        else:
            c = triangle(b)-p_sum
            r = 8*c+1
            lo, hi = rho_bounds(r, bits)
            positions.append(len(cuts))
            cuts.append(Cut(b, p_sum, c, pi, b-pi, r, lo, hi))
    assert all(b.j == a.j+1 for a, b in zip(cuts, cuts[1:]))
    return cuts, positions, primes, p_sum, pi


def criterion_sign_by_squaring(left, right, bound):
    # The sign of (rho(right)-rho(left))^2-bound is the sign of
    # rad(right)+rad(left)-4*bound-2*sqrt(rad(left)*rad(right)).
    cross = left.radicand + right.radicand - 4*bound
    if cross <= 0:
        return -1
    square = cross*cross
    product = 4*left.radicand*right.radicand
    return (square > product) - (square < product)


def chord_sign_by_squaring(left, middle, right, x1, x2):
    # Compare x2*sqrt(R0)+x1*sqrt(R2) with (x1+x2)*sqrt(R1).
    remainder = (x1+x2)**2*middle.radicand - x2*x2*left.radicand - x1*x1*right.radicand
    if remainder <= 0:
        return 1
    square_cross = 4*x1*x1*x2*x2*left.radicand*right.radicand
    square_remainder = remainder*remainder
    return (square_cross > square_remainder) - (square_cross < square_remainder)


def gaps(left, middle, right):
    x1, x2 = middle.j-left.j, right.j-middle.j
    q1, q2 = middle.pi-left.pi, right.pi-middle.pi
    l1 = middle.p_sum-left.p_sum-q1*left.b
    r2 = q2*right.b-(right.p_sum-middle.p_sum)
    assert left.b+x1+q1 == middle.b and middle.b+x2+q2 == right.b
    return x1, x2, q1, q2, l1, r2


def complementary_bounds(left, middle, right, offsets):
    x1, x2, q1, q2, l1, r2 = offsets
    j, q = x1+x2, q1+q2
    r1 = q1*middle.b-(middle.p_sum-left.p_sum)
    l2 = right.p_sum-middle.p_sum-q2*middle.b
    original_left = 2*l1-q1*(q1+1)
    original_right = 2*r2-q2*(q2-1)
    complement_left = 2*r1-q1*(q1-1)
    complement_right = 2*l2-q2*(q2+1)
    assert min(original_left, complement_left) >= 2*max(q1-1, 0)**2
    assert min(original_right, complement_right) >= 2*max(q2-1, 0)**2
    denominator = x1*x2
    m_num = j*(x2*original_left+x1*original_right)
    m_prime_num = j*(x2*complement_left+x1*complement_right)
    f = 2*max(q-2, 0)**2
    assert m_num+m_prime_num == 2*j*q*denominator
    assert min(m_num, m_prime_num) >= f*denominator
    return r1, l2, m_num, m_prime_num, denominator


def identity(left, middle, right, t0, t2):
    """Evaluate both sides of lower_edges_interpolation independently in Q."""
    x1, x2, q1, q2, l1, r2 = gaps(left, middle, right)
    j = x1+x2
    e0 = triangle(t0)-left.c_sum
    e2 = triangle(t2)-right.c_sum
    t_star = Fraction(x2*t0+x1*t2, j)
    e1 = t_star*(t_star+1)/2-middle.c_sum
    lhs = 2*j*j*e1-2*j*(x2*e0+x1*e2)
    rhs = (j*x2*(2*l1-q1*(q1+1)) + j*x1*(2*r2-q2*(q2-1))
           - x1*x2*((t2-t0)**2-j*j))
    assert lhs == rhs
    return {"t0": str(t0), "t2": str(t2), "t_star": str(t_star),
            "e0": str(e0), "e1": str(e1), "e2": str(e2),
            "left_hand_side": str(lhs), "right_hand_side": str(rhs)}


def case_name(q1, q2):
    if not q1:
        return "q1=q2=0" if not q2 else "q1=0"
    return "q2=0" if not q2 else "q1>0,q2>0"


def witness(left, middle, right, scale):
    offsets = gaps(left, middle, right)
    x1, x2, q1, q2, l1, r2 = offsets
    r1, l2, m_num, m_prime_num, denominator = complementary_bounds(left, middle, right, offsets)
    j, q = x1+x2, q1+q2
    low_delta, high_delta = right.lo-left.hi, right.hi-left.lo
    assert 0 < low_delta <= high_delta
    return {
        "cuts": [c.b for c in (left, middle, right)],
        "prime_sums": [str(c.p_sum) for c in (left, middle, right)],
        "nonprime_sums": [str(c.c_sum) for c in (left, middle, right)],
        "nonprime_indices": [c.j for c in (left, middle, right)],
        "rho_dyadic_numerators": [[str(c.lo), str(c.hi)] for c in (left, middle, right)],
        "x1": x1, "x2": x2, "J": j, "q1": q1, "q2": q2, "Q": q,
        "L1": l1, "R1": r1, "L2": l2, "R2": r2,
        "M": str(Fraction(m_num, denominator)),
        "M_prime": str(Fraction(m_prime_num, denominator)), "M_plus_M_prime": 2*j*q,
        "criterion_rhs": 2*max(q-2, 0)**2,
        "negative_criterion_rhs": 2*j*q-2*max(q-2, 0)**2,
        "D_numerators_over_scale_squared": [str(low_delta**2-(j*scale)**2),
                                             str(high_delta**2-(j*scale)**2)],
        "J_times_chord_gap_numerators_over_scale": [
            str(x2*left.lo+x1*right.lo-j*middle.hi),
            str(x2*left.hi+x1*right.hi-j*middle.lo),
        ],
        "exact_chord_sign": chord_sign_by_squaring(left, middle, right, x1, x2),
        "polynomial_identity": identity(left, middle, right, -123_456_789, 987_654_321),
    }


def audit(cuts, positions, span, bits):
    scale = 1 << bits
    square_scale = scale*scale
    details, examples, certified_windows, stats = {}, {}, [], {}
    cases = Counter()
    negative_cases, negative_window_counts = Counter(), Counter()
    negative_examples, negative_samples = {}, []
    rng = Random(212985)
    identity_tests = 0
    negative_identity_tests = 0
    least_margin = None
    for width in WIDTHS:
        if width > span:
            continue
        eligible = passed = interior_tests = negative_checks = 0
        negative_counts, sampled_per_stratum = Counter(), Counter()
        for offset in range(span-width+1):
            i, k = positions[offset], positions[offset+width]
            if i < 0 or k < 0 or k-i < 2:
                continue
            left, right = cuts[i], cuts[k]
            j, q = right.j-left.j, right.pi-left.pi
            assert j == k-i and j+q == width
            eligible += 1
            delta_lo, delta_hi = right.lo-left.hi, right.hi-left.lo
            assert delta_lo > 0
            threshold = 2*max(q-2, 0)**2
            delta_lo_square, delta_hi_square = delta_lo*delta_lo, delta_hi*delta_hi
            negative_bound = j*j + 2*j*q-threshold
            exact_negative = criterion_sign_by_squaring(left, right, negative_bound) > 0
            if delta_lo_square > negative_bound*square_scale:
                assert exact_negative
                stratum = "Q=0" if q == 0 else "Q>0"
                negative_counts[stratum] += 1
                if sampled_per_stratum[stratum] < NEGATIVE_SAMPLES_PER_WIDTH_AND_STRATUM:
                    sampled_per_stratum[stratum] += 1
                    greatest_upper_gap = None
                    for m in range(i+1, k):
                        middle = cuts[m]
                        offsets = gaps(left, middle, right)
                        x1, x2, q1, q2, _, _ = offsets
                        complementary_bounds(left, middle, right, offsets)
                        upper_margin = x2*left.hi+x1*right.hi-j*middle.lo
                        assert upper_margin < 0, (left.b, middle.b, right.b)
                        assert chord_sign_by_squaring(left, middle, right, x1, x2) == -1
                        if greatest_upper_gap is None or upper_margin > greatest_upper_gap:
                            greatest_upper_gap = upper_margin
                        if stratum not in negative_examples:
                            negative_examples[stratum] = witness(left, middle, right, scale)
                        negative_cases[case_name(q1, q2)] += 1
                        negative_checks += 1
                        t0, t2 = (rng.randrange(-2*left.b, 2*right.b) for _ in range(2))
                        identity(left, middle, right, t0, t2)
                        negative_identity_tests += 1
                    negative_samples.append([left.b, right.b, j, q, str(greatest_upper_gap)])
            else:
                assert delta_hi_square <= negative_bound*square_scale and not exact_negative, (left.b, right.b)

            scaled_bound = (j*j+threshold)*square_scale
            exact = criterion_sign_by_squaring(left, right, j*j+threshold) < 0
            if delta_hi_square >= scaled_bound:
                assert delta_lo_square >= scaled_bound and not exact, (left.b, right.b)
                continue
            assert exact
            passed += 1
            key = str(width)
            if key not in details:
                details[key] = {"B0": left.b, "B2": right.b, "Q": q, "J": j}
            window_min = None
            for m in range(i+1, k):
                middle = cuts[m]
                offsets = gaps(left, middle, right)
                x1, x2, q1, q2, _, _ = offsets
                complementary_bounds(left, middle, right, offsets)
                lower_margin = x2*left.lo+x1*right.lo-j*middle.hi
                assert lower_margin > 0, (left.b, middle.b, right.b)
                assert chord_sign_by_squaring(left, middle, right, x1, x2) == 1
                scaled_margin = Fraction(lower_margin, j*scale)
                if least_margin is None or scaled_margin < least_margin:
                    least_margin = scaled_margin
                    minimum_example = (left, middle, right)
                if window_min is None or lower_margin < window_min:
                    window_min = lower_margin
                name = case_name(q1, q2)
                if name not in examples:
                    examples[name] = witness(left, middle, right, scale)
                cases[name] += 1
                interior_tests += 1
                t0, t2 = (rng.randrange(-2*left.b, 2*right.b) for _ in range(2))
                identity(left, middle, right, t0, t2)
                identity_tests += 1
            certified_windows.append([left.b, right.b, j, q, str(window_min)])
        stats[str(width)] = {"eligible": eligible, "certified": passed,
                             "interior_checks": interior_tests,
                             "negative_certified": dict(negative_counts),
                             "negative_sampled": dict(sampled_per_stratum),
                             "negative_interior_checks": negative_checks}
        negative_window_counts.update(negative_counts)

    assert least_margin is not None and cases["q1=0"] and cases["q2=0"] and cases["q1>0,q2>0"]
    # A prime-free negative control also tests the zero-count polynomial case.
    negative = next((a, b, c) for a, b, c in zip(cuts, cuts[1:], cuts[2:]) if a.pi == c.pi)
    a, b, c = negative
    negative_record = witness(a, b, c, scale)
    assert criterion_sign_by_squaring(a, c, (c.j-a.j)**2) == 1
    assert negative_record["exact_chord_sign"] == -1
    assert int(negative_record["J_times_chord_gap_numerators_over_scale"][1]) < 0
    # Additional non-vacuous controls with equal, reversed and near-endpoint t's.
    identity_controls = [identity(a, b, c, t0, t2) for (t0, t2) in
                         [(0, 0), (42, -73), (a.lo//scale-5, c.hi//scale+7)]]
    assert "Q=0" in negative_examples and "Q>0" in negative_examples
    return {
        "widths": stats,
        "eligible_interval_count": sum(row["eligible"] for row in stats.values()),
        "certified_interval_count": sum(row["certified"] for row in stats.values()),
        "interior_chord_checks": sum(cases.values()),
        "counts_by_prime_case": dict(cases),
        "identity_tests_at_certified_interiors": identity_tests,
        "identity_tests_at_negative_control": identity_controls,
        "first_certified_by_width": details,
        "first_examples_by_prime_case": examples,
        "negative_prime_free_control": negative_record,
        "smallest_certified_chord_gap_lower_bound": str(least_margin),
        "smallest_gap_example": witness(*minimum_example, scale),
        "certified_windows_fields": ["B0", "B2", "J", "Q",
                                     "minimum_J_times_chord_gap_lower_numerator_over_scale"],
        "certified_windows": certified_windows,
        "negative_certified_window_counts": dict(negative_window_counts),
        "negative_sample_rule": ("first "
                                 f"{NEGATIVE_SAMPLES_PER_WIDTH_AND_STRATUM} per width "
                                 "and stratum Q=0 or Q>0, in increasing start index"),
        "negative_sampled_window_count": len(negative_samples),
        "negative_interior_chord_checks": sum(negative_cases.values()),
        "negative_interior_counts_by_prime_case": dict(negative_cases),
        "identity_tests_at_negative_sampled_interiors": negative_identity_tests,
        "negative_sample_witnesses": negative_examples,
        "negative_samples_fields": ["B0", "B2", "J", "Q",
                                    "maximum_J_times_chord_gap_upper_numerator_over_scale"],
        "negative_samples": negative_samples,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    anchor_path = HERE / "cobertura_36t.json"
    if not anchor_path.is_file():
        anchor_path = HERE.parent / "outputs" / anchor_path.name
    parser.add_argument("--anchor", type=Path, default=anchor_path)
    parser.add_argument("--output", type=Path, default=HERE/"test_lower_chord.json")
    parser.add_argument("--positions", type=int, default=50_000)
    parser.add_argument("--bits", type=int, default=96)
    args = parser.parse_args()
    if not __debug__ or not 4096 <= args.positions <= 100_000 or not 64 <= args.bits <= 256:
        raise SystemExit("Enable assertions and use 4096–100000 positions and 64–256 dyadic bits.")
    source = args.anchor.read_bytes()
    anchor = loads(source)
    cuts, positions, primes, final_sum, final_count = make_cuts(anchor, args.positions, args.bits)
    result = {
        "anchor_sha256": sha256(source).hexdigest(),
        "anchor_index": anchor["end_inclusive"],
        "anchor_prime_sum": str(anchor["prime_sum_at_end"]),
        "anchor_prime_count": anchor["prime_count_at_end"],
        "checked_positions_after_anchor": args.positions,
        "end_inclusive": anchor["end_inclusive"]+args.positions,
        "prime_offsets_after_anchor": [q-anchor["end_inclusive"] for q in primes],
        "prime_count_in_interval": len(primes),
        "prime_sum_at_end": str(final_sum),
        "prime_count_at_end": final_count,
        "nonprime_cuts_including_anchor": len(cuts),
        "dyadic_denominator": str(1 << args.bits),
        "independent_primality": {"bases": MR_BASES, "strict_limit": MR_LIMIT},
    }
    result.update(audit(cuts, positions, args.positions, args.bits))
    args.output.write_text(dumps(result, indent=2)+"\n", encoding="utf-8")
    print(f"{len(primes)} primes, {result['eligible_interval_count']} eligible windows, "
          f"{result['certified_interval_count']} certified windows, "
          f"{result['interior_chord_checks']} strict interior chords")
    print(result["counts_by_prime_case"])
    print(f"{sum(result['negative_certified_window_counts'].values())} opposite-criterion windows, "
          f"{result['negative_sampled_window_count']} sampled, "
          f"{result['negative_interior_chord_checks']} strict reverse chords")


if __name__ == "__main__":
    main()
