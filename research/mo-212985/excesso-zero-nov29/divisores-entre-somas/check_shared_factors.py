"""Check the gcd identities on the archived genuine lower coincidences."""

import json
from math import gcd, prod
from pathlib import Path


def triangular(index):
    return index * (index + 1) // 2


def main():
    archive = Path(__file__).resolve().parents[2] / "cobertura_36t.json"
    records = json.loads(archive.read_text(encoding="utf-8"))
    lower_pairs = records["all_triangular_nonprime_pairs"]
    triples = []
    for row in lower_pairs:
        cutoff = row["Endpoint"]
        index = row["Index"]
        value = int(row["Sum"])
        assert triangular(index) == value
        if row["Above"] == 0:
            triples.append((cutoff, index, row["UpperPrime"], value))

        lower_sum = triangular(cutoff) - value
        h = cutoff - index
        companion = cutoff + index + 1
        shared = gcd(lower_sum, value)
        g = gcd(h, companion)
        pieces = [
            gcd(lower_endpoint, upper_endpoint)
            for lower_endpoint in (cutoff, cutoff + 1)
            for upper_endpoint in (index, index + 1)
        ]

        assert h * companion == 2 * lower_sum
        assert 2 * shared == prod(pieces)
        assert all(gcd(left, right) == 1 for i, left in enumerate(pieces) for right in pieces[:i])
        assert lower_sum % (g * g) == 0
        assert gcd(g, shared) == 1
        if lower_sum:
            assert h >= 2
            assert h * (h - 1) * (h + 1) % (2 * shared) == 0
            assert all(piece <= h + 1 for piece in pieces)

    assert triples == [(9, 7, 11, 28)]
    print(f"Checked {len(lower_pairs)} archived lower coincidences and the unique triple {triples[0]}")


if __name__ == "__main__":
    main()
