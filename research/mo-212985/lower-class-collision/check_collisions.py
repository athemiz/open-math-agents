"""Check two-coordinate squareclass collisions in the archived prime jumps."""

import argparse
from decimal import Decimal, localcontext
import json
from math import isqrt
from pathlib import Path


def triangular(n):
    return n * (n + 1) // 2


def is_square(n):
    return n >= 0 and isqrt(n) ** 2 == n


def squarefree_part(n):
    """Trial division for independent checks of the three smallest jumps."""
    part = 1
    divisor = 2
    while divisor * divisor <= n:
        while n % (divisor * divisor) == 0:
            n //= divisor * divisor
        if n % divisor == 0:
            part *= divisor
            n //= divisor
        divisor += 1
    return part * n


def check_jump(row):
    b, t = row["b"], row["t"]
    p, r = row["terminal"], row["previous"]
    y_lower = row["target"]
    u = triangular(b) - y_lower
    preceding_sum = row["preceding_sum"]
    p_r = preceding_sum + r
    assert row["actual"] == [8 * preceding_sum + 1, 8 * p_r + 1]
    assert y_lower == triangular(t) and 2 * u == (b - t) * (b + t + 1)
    lo, hi = p_r + 1, p_r + p
    assert lo <= y_lower <= hi and 0 < u

    # A^2 k < 32 U E^2, with A >= 8 lo + 1 and 1 <= E <= hi - lo.
    max_defect = (32 * u * (hi - lo) ** 2 - 1) // (8 * lo + 1) ** 2
    candidates = []
    collisions = []
    for k in range(1, max_defect + 1):
        coefficient = 8 * u + 2 * k
        constant = k * (k - 1)
        # 2 lo + 1 <= x + y <= 2 hi - 1.
        first = (4 * k * (2 * lo + 1) - constant + coefficient - 1) // coefficient
        last = (4 * k * (2 * hi - 1) - constant) // coefficient
        for n in range(max(1, first), last + 1):
            numerator_sum = coefficient * n + constant
            numerator_gap = (8 * u + k) * n * (n + k)
            candidate = {"k": k, "n": n}
            if k == 1 and n % 16 != 0:
                candidate["result"] = "16 does not divide n"
            elif numerator_sum % (4 * k) or numerator_gap % (4 * k):
                candidate["result"] = "nonintegral sum or squared gap"
            elif not is_square(numerator_gap // (4 * k)):
                candidate["result"] = "nonsquare gap"
            else:
                total = numerator_sum // (4 * k)
                gap = isqrt(numerator_gap // (4 * k))
                if (total - gap) % 2 or not (2 * lo <= total - gap < total + gap <= 2 * hi):
                    candidate["result"] = "nonintegral endpoints or outside jump"
                else:
                    x, y = (total - gap) // 2, (total + gap) // 2
                    assert is_square((8 * x + 1) * (8 * y + 1))
                    assert is_square((8 * (x + u) + 1) * (8 * (y + u) + 1))
                    candidate["result"] = "collision"
                    candidate["points"] = [x, y]
                    collisions.append([x, y])
            candidates.append(candidate)

    if p <= 347:
        seen = {}
        brute = []
        for x in range(lo, hi + 1):
            key = (squarefree_part(8 * x + 1), squarefree_part(8 * (x + u) + 1))
            previous = seen.setdefault(key, [])
            brute.extend([prior, x] for prior in previous)
            previous.append(x)
        assert sorted(brute) == sorted(collisions)
    return {
        "b": b, "t": t, "terminal_prime": p, "previous_prime": r, "target": y_lower,
        "shift": u, "jump": [lo, hi], "max_defect": max_defect,
        "candidates": candidates, "collision_count": len(collisions),
    }


def geometric_centres(n):
    """Illustrate the centre condition with an artificial lower-prime sum."""
    assert n >= 32 and n % 16 == 0
    with localcontext() as context:
        context.prec = n + 40
        alpha = 2 * n + 1 + 2 * Decimal(n * (n + 1)).sqrt()
        approximate_cut = (Decimal(n) + Decimal("1.5")).exp()
        h = int(2 * approximate_cut / (alpha + 1) + Decimal("0.5"))
    j_floor = (2 * n + 1) * h + isqrt(4 * n * (n + 1) * h * h + 2 * n + 1)
    j_lower = j_floor - (j_floor + h - 1) % 4
    rows = []
    for j in (j_lower, j_lower + 4):
        b, t = (j + h - 1) // 2, (j - h - 1) // 2
        u = h * j // 2
        y, centre = triangular(t), n * u + n // 4
        assert b % 2 == 0 and t + h == b and triangular(b) == y + u
        rows.append({"b": b, "t": t, "h": h, "J": j, "artificial_U": u,
                     "target": y, "centre": centre, "centre_minus_target": centre - y})
    a, b = rows
    assert a["target"] <= a["centre"] < b["centre"] <= b["target"]
    assert b["target"] - a["target"] < 2 * b["b"]
    # At these B, Axler gives P(2 B) < (2 B)^2 (1 + 1/32)/(2*32).
    assert b["b"] >= 2**60 and 2048 * a["target"] > 132 * b["b"] ** 2
    return {"n": n, "cuts": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path,
                        default=Path(__file__).resolve().parent.parent / "history-crossing" / "controls.json")
    parser.add_argument("--output", type=Path)
    arguments = parser.parse_args()
    data = json.loads(arguments.data.read_text(encoding="utf-8"))
    checks = [check_jump(row) for row in data["controls"]]
    result = {
        "genuine_jump_count": len(checks),
        "genuine_collision_count": sum(row["collision_count"] for row in checks),
        "genuine_jumps": checks,
        "artificial_lower_sums": [geometric_centres(n) for n in (48, 64)],
    }
    output = json.dumps(result, indent=2) + "\n"
    if arguments.output is None:
        print(output, end="")
    else:
        arguments.output.write_text(output, encoding="utf-8")


if __name__ == "__main__":
    main()
