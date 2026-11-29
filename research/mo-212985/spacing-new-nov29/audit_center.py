import json
from decimal import Decimal, localcontext
from math import gcd
from pathlib import Path


def audit_finite_exclusion():
    upper = 10**30 + 1
    minimum_clearance = None
    minimum_ratio = None
    tested = 0
    with localcontext() as context:
        context.prec = 190
        arithmetic_margin = Decimal("1e-150")
        left_endpoint = Decimal(7).ln()
        right_endpoint = Decimal(upper).ln()
        assert left_endpoint - Decimal("0.05") > Decimal("1.5") + arithmetic_margin
        assert right_endpoint + Decimal("0.05") < 70 - arithmetic_margin
        for level2 in range(3, 141):
            target = Decimal(level2) / 2
            root = target.exp()
            root_floor = int(root)
            for z in range(root_floor - 1, root_floor + 3):
                if z < 7 or z > upper or z % 2 == 0:
                    continue
                # A putative hit has |log(z)-target| < 0.3/z < 0.05.
                # Hence |z-exp(target)| < 0.3 exp(0.05) < 0.5.
                # Decimal.exp is correctly rounded. The four-point range has
                # room for any uncertainty of its floor at this precision.
                Z = Decimal(z)
                log_z = Z.ln()
                error_allowance = 10 * log_z / (Z**4)
                distance = abs(log_z - Decimal(7) / (16 * Z * Z) - target)
                clearance = distance - error_allowance
                assert clearance > arithmetic_margin, (level2, z, clearance)
                ratio = distance / error_allowance
                if minimum_clearance is None or clearance < minimum_clearance[0]:
                    minimum_clearance = (clearance, level2, z)
                if minimum_ratio is None or ratio < minimum_ratio[0]:
                    minimum_ratio = (ratio, level2, z)
                tested += 1
    print(f"Independent exponential search checked {tested} odd candidates across half-integer levels")
    print("Smallest clearance:", format(minimum_clearance[0], ".8E"), *minimum_clearance[1:])
    print("Smallest distance/tolerance ratio:", format(minimum_ratio[0], ".8E"), *minimum_ratio[1:])


def audit_small_lower_coincidences():
    root = Path(__file__).resolve().parents[1]
    source = root / "lower-pair-spacing" / "upper_triangles.json"
    rows = json.loads(source.read_text(encoding="utf-8"))
    audited = []
    for row in rows:
        b, t, p = (row[name] for name in ("cutoff", "index", "terminal_prime"))
        if Decimal(b).ln() >= 29:
            continue
        a, c, w = (2 * value + 1 for value in (t, b, p))
        k = (b - t) // gcd(a, c)
        y = a // gcd(a, w)
        assert (k, y) != (1, 1)
        assert 0 <= row["upper_sum"] - row["target"] < p
        audited.append((b, k, y))
    print(f"All {len(audited)} archived lower cutoffs B>=4 with log B<29 miss the k=y=1 family")
    print("Smallest-cutoff parameters:", audited[0])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the checker with assertions enabled.")
    audit_finite_exclusion()
    audit_small_lower_coincidences()
