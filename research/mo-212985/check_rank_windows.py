"""Find the first feasible displacement of a triangular nonprime prefix."""
from pathlib import Path
import json


def triangular(n):
    return n * (n + 1) // 2


def possible(b, t, s, forward):
    if not (0 < s <= t and s * (s + 1) < b):
        raise ValueError("Displacement outside the unique-rank range")
    if forward:
        mass = triangular(t + s) - triangular(t)
        k, residue = divmod(mass, b)
        valid = triangular(k) <= residue <= k * (k + 1)
    else:
        mass = triangular(t) - triangular(t - s)
        k = -(-mass // b)
        residue = k * b - mass
        valid = triangular(k - 1) <= residue <= k * (k - 1)
    return k if valid else None


def first(b, t, forward):
    s = 1
    while s * (s + 1) < b:
        k = possible(b, t, s, forward)
        if k is not None:
            return s, k
        s += 1
    raise ValueError("No admissible rank before the uniqueness guarantee ends")


def main():
    rows = json.loads(Path(__file__).with_name("cobertura_36t.json").read_bytes())
    for row in rows["all_triangular_nonprime_pairs"][-4:]:
        b, t = row["Endpoint"], row["Index"]
        down, down_rank = first(b, t, False)
        up, up_rank = first(b, t, True)
        print(f"b={b}, t={t}: down {(down, down_rank)}, up {(up, up_rank)}")
        print(f"closed value window {triangular(t-down)+1} to {triangular(t+up)-1}")


if __name__ == "__main__":
    main()
