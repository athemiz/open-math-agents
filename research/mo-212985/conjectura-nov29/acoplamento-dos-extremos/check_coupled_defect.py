"""Verify the rounded product defect on genuine cutoffs and on integer controls."""

import argparse
import json
from math import isqrt
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]


def triangle(index):
    return index * (index + 1) // 2


def couple(lower_cutoff, mass):
    total = triangle(lower_cutoff)
    product = 16 * total * mass
    center = isqrt(product - 1) + 1
    defect = 2 * (total + mass) - center
    return center, defect


def independent_center(lower_cutoff, mass):
    """Locate the ceiling by binary comparisons with the opposite factor."""
    total = triangle(lower_cutoff)
    product = 16 * total * mass
    minimum, maximum = 0, 2 * (total + mass)
    while minimum + 1 < maximum:
        candidate = (minimum + maximum) // 2
        opposite_factor = (product + candidate - 1) // candidate
        if candidate >= opposite_factor:
            maximum = candidate
        else:
            minimum = candidate
    return maximum


def check_screen(lower_cutoff, mass, cross_check=False):
    total = triangle(lower_cutoff)
    center, defect = couple(lower_cutoff, mass)
    if cross_check:
        assert center == independent_center(lower_cutoff, mass)
    assert (center - 1) ** 2 < 16 * total * mass <= center ** 2
    index = (isqrt(8 * mass + 1) - 1) // 2
    triangular = triangle(index) == mass
    assert ((center - lower_cutoff) % (2 * lower_cutoff + 1) == 0) == triangular
    candidate_gap = isqrt(defect)
    if candidate_gap == 0 or candidate_gap ** 2 != defect:
        assert not triangular
        return {"B": lower_cutoff, "Y": mass, "A": center, "D": defect, "square": False}

    candidate = lower_cutoff - candidate_gap
    deficit = triangle(candidate) - mass
    modulus = max(2, (candidate + 2 * candidate_gap) // (2 * candidate_gap))
    assert lower_cutoff // 2 <= candidate < lower_cutoff
    assert 0 <= 2 * candidate_gap * deficit < candidate + 1
    assert (deficit % modulus == 0) == triangular
    assert center == (2 * lower_cutoff + 1) * candidate + lower_cutoff - 2 * deficit
    return {
        "B": lower_cutoff, "Y": mass, "A": center, "D": defect, "square": True,
        "candidate": candidate, "deficit": deficit, "modulus": modulus,
    }


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8-sig"))


def direct_prefix(executable, cutoff, method):
    return int(subprocess.check_output([executable, str(cutoff), method, "-t2"], text=True).strip())


def catalog_controls(path, executable):
    result = []
    for record in read_json(path)["rows"]:
        lower_cutoff, mass, lower_mass, upper_prime = (
            int(record[key]) for key in ("B", "Y", "U", "p")
        )
        assert triangle(lower_cutoff) == lower_mass + mass
        if executable:
            for method in ("--deleglise_rivat", "--lmo"):
                assert direct_prefix(executable, lower_cutoff, method) == lower_mass
                assert direct_prefix(executable, upper_prime, method) == mass
        checked = check_screen(lower_cutoff, mass, cross_check=True)
        checked["p"] = upper_prime
        result.append(checked)
    assert [row["Y"] for row in result if row["square"]] == [5, 28]
    assert [row["Y"] for row in result if row.get("deficit") == 0] == [28]
    return result


def lower_crossings(path):
    result = []
    for record in read_json(path)["witnesses"]:
        lower_cutoff, index, upper_prime = (int(record[key]) for key in ("B", "t", "p"))
        target = triangle(index)
        sign = 1 if record["lag"] > 0 else -1
        upper_mass = int(record["P_q_DR"]) - sign * int(record["interval_sum"])
        assert upper_mass - upper_prime < target < upper_mass <= triangle(lower_cutoff)
        center, defect = couple(lower_cutoff, upper_mass)
        assert center == independent_center(lower_cutoff, upper_mass)
        target_gap = (lower_cutoff - index) ** 2
        assert couple(lower_cutoff, target)[1] == target_gap
        assert defect < target_gap
        result.append({
            "B": lower_cutoff, "t": index, "p": upper_prime,
            "overshoot": upper_mass - target, "h_squared_minus_D": target_gap - defect,
        })
    return result


def integer_controls():
    screen_count = 0
    one_sided_count = 0
    for lower_cutoff in range(4, 125):
        total = triangle(lower_cutoff)
        for mass in range(triangle(lower_cutoff // 2), total):
            check_screen(lower_cutoff, mass)
            screen_count += 1

    for lower_cutoff in range(4, 36):
        total = triangle(lower_cutoff)
        for index in range(lower_cutoff // 2, lower_cutoff):
            target = triangle(index)
            gap_squared = (lower_cutoff - index) ** 2
            for mass in range(target, total + 1):
                defect = couple(lower_cutoff, mass)[1]
                assert defect <= gap_squared
                assert (defect == gap_squared) == (mass == target)
                one_sided_count += 1

    large_cutoff = 10 ** 90 + 2
    for gap in (1, 2, 177, large_cutoff // 2):
        index = large_cutoff - gap
        target = triangle(index)
        for offset in (-1, 0, 1):
            mass = target + offset
            if mass >= triangle(large_cutoff // 2):
                check_screen(large_cutoff, mass, cross_check=True)
        assert couple(large_cutoff, target + 1)[1] < gap ** 2
        assert couple(large_cutoff, triangle(large_cutoff))[1] == 0

    # Passing the square defect is possible on the other side of the total.
    lower_cutoff, index = 9, 7
    above_total = next(
        mass for mass in range(triangle(lower_cutoff) + 1, 2 * triangle(lower_cutoff))
        if couple(lower_cutoff, mass)[1] == (lower_cutoff - index) ** 2
    )
    assert above_total != triangle(index)
    return {
        "screen_count": screen_count,
        "one_sided_count": one_sided_count,
        "above_total_counterexample": {"B": lower_cutoff, "t": index, "Y": above_total},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, default=WORK / "auditoria_normas_a154587.json")
    parser.add_argument("--witnesses", type=Path,
                        default=HERE.parent / "testemunhas-de-um-prefixo" / "certificate.json")
    parser.add_argument("--primesum", help="Recalculate both cutoff masses for all 13 overlaps")
    args = parser.parse_args()
    report = {
        "controls": integer_controls(),
        "overlaps_recalculated": bool(args.primesum),
        "overlaps": catalog_controls(args.catalog, args.primesum),
        "lower_crossings": lower_crossings(args.witnesses),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This verifier requires Python assertions.")
    main()
