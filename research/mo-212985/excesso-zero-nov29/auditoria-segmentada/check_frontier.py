"""Compare the complete near-pair frontier to the separately computed prime masses."""

import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "cobertura"


def main():
    reference = json.loads((DATA / "near-report.json").read_bytes())
    rows = json.loads((HERE / "result.json").read_bytes())["rows"]
    assert len(rows) == len({row["b"] for row in rows}) == reference["near_pairs"]
    distances = []
    for row in rows:
        t, c = int(row["triangular"]), int(row["nonprime_sum"])
        lower, upper = int(row["prime_sum_p_minus_1"]), int(row["prime_sum_p"])
        assert lower < t < upper
        assert int(row["prime_sum_b_minus_1"]) == int(row["prime_sum_b"])
        assert upper - lower == row["p"]
        span = min(max(t,c,p) - min(t,c,p) for p in (lower, upper))
        distances.append(dict(b=row["b"], t=row["t"], p=row["p"], signed_lower_difference=t-c,
                              lower_distance=abs(t-c), prime_distance=min(t-lower, upper-t), min_span=span))
    assert reference["closest_lower"] == min(d["lower_distance"] for d in distances) == 66
    assert reference["least_span_within_radius"] == min(d["min_span"] for d in distances) == 5_667_866_237_899
    frontier = []
    for threshold in range(reference["radius"]+1):
        eligible = [d for d in distances if d["lower_distance"] <= threshold]
        if not eligible:
            continue
        best = min(d["prime_distance"] for d in eligible)
        if not frontier or best < frontier[-1]["prime_distance"]:
            frontier.append(dict(threshold=threshold, prime_distance=best,
                                 witnesses=[d for d in eligible if d["prime_distance"] == best]))
    assert frontier == reference["upper_distance_frontier"]
    assert not reference["triangle_hits"] and not reference["common_hits"]
    print(f"Verified {len(distances)} rows and {len(frontier)} changes in the minimum prime distance.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
