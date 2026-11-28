"""Generate or check the Lean table of integral Selberg weights."""

from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path


BEGIN = "-- BEGIN GENERATED SELBERG WEIGHTS\n"
END = "-- END GENERATED SELBERG WEIGHTS\n"


def weights(wheel=210, cutoff=1000, scale=5):
    totient = list(range(cutoff + 1))
    mobius = [1] * (cutoff + 1)
    for p in range(2, cutoff + 1):
        if totient[p] != p:
            continue
        for d in range(p, cutoff + 1, p):
            totient[d] = totient[d] // p * (p - 1)
            mobius[d] = -mobius[d]
        for d in range(p * p, cutoff + 1, p * p):
            mobius[d] = 0
    divisors = [d for d in range(1, cutoff + 1) if mobius[d] and gcd(d, wheel) == 1]
    reciprocal = {d: Fraction(1, totient[d]) for d in divisors}
    normalizer = sum(reciprocal.values())
    table = []
    for d in divisors:
        subtotal = sum(reciprocal[r] for r in divisors if d * r <= cutoff and gcd(d, r) == 1)
        weight = round(scale * mobius[d] * d * subtotal / (totient[d] * normalizer))
        if weight:
            table.append((d, weight))
    return table


def lean_declaration(table):
    entries = [f"({divisor}, {weight})" for divisor, weight in table]
    lines = [", ".join(entries[i:i+8]) for i in range(0, len(entries), 8)]
    return "private def table : List (ℕ × ℤ) :=\n  [" + ",\n   ".join(lines) + "]\n"


def report(table):
    norm = sum(abs(a) for _, a in table)
    upper = sum((100_000_000 * a * b + lcm(d, e) - 1) // lcm(d, e)
                for d, a in table for e, b in table)
    print(f"{len(table)} weights, norm {norm}, scaled upper bound {upper}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="check the adjacent Lean table")
    mode.add_argument("--write", action="store_true", help="regenerate the adjacent Lean table")
    args = parser.parse_args()
    table = weights()
    block = lean_declaration(table)
    if args.write or args.check:
        path = Path(__file__).with_name("PesosDeSelberg.lean")
        before, rest = path.read_text(encoding="utf-8").split(BEGIN)
        current, after = rest.split(END)
        if args.write:
            path.write_text(before + BEGIN + block + END + after, encoding="utf-8")
        elif current != block:
            parser.exit(1, "The Lean table differs from the generated weights.\n")
        report(table)
    else:
        print(block, end="")
