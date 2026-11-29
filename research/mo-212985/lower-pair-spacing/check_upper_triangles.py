"""Check the two actual endpoint discriminants at the archived lower coincidences."""

import argparse
import json
from math import isqrt
from pathlib import Path


def small_primes(n):
    return [q for q in range(3, n + 1, 2) if all(q % d for d in range(2, isqrt(q) + 1))]


def quadratic_record(value, primes):
    root = isqrt(value)
    first = next((q for q in primes if pow(value, (q - 1) // 2, q) == q - 1), None)
    assert (first is None) == (root * root == value)
    return dict(discriminant=value, floor_root=root, square=(root * root == value),
                first_nonresidue_prime=first, residue=value % first if first else None)


def check(history, inventory):
    primes = small_primes(257)
    indexed = {x["Endpoint"]: x for x in inventory["all_triangular_nonprime_pairs"]}
    rows = []
    for item in history["controls"]:
        b, t, p = item["b"], item["t"], item["terminal"]
        y = t * (t + 1) // 2
        u = b * (b + 1) // 2 - y
        s = item["preceding_sum"] + item["previous"] + p
        anchor = indexed[b]
        assert y == int(anchor["Sum"]) == item["target"]
        assert s - p < y <= s and s - y == int(anchor["Above"]) and u > 0
        first = quadratic_record(8 * s + 1, primes)
        second = quadratic_record(8 * (s + u) + 1, primes)
        assert (first["square"] and second["square"]) == (y == s) == (y == 28)
        rows.append(dict(cutoff=b, index=t, terminal_prime=p, target=y, upper_sum=s,
                         lower_prime_sum=u, first=first, second=second))
    assert set(indexed) == {1}.union(x["cutoff"] for x in rows)
    return rows


def main():
    directory = Path(__file__).resolve().parent
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--history", type=Path, default=directory.parent / "history-crossing" / "controls.json")
    cli.add_argument("--inventory", type=Path, default=directory.parent / "cobertura_36t.json")
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    rows = check(json.loads(args.history.read_bytes()), json.loads(args.inventory.read_bytes()))
    if args.output:
        args.output.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    for name in ("first", "second"):
        passing = [row["target"] for row in rows if row[name]["square"]]
        largest = max(row[name]["first_nonresidue_prime"] or 0 for row in rows)
        print(f"{name}: {len(rows)} checks; square at {passing}; largest first witness {largest}")


if __name__ == "__main__":
    main()
